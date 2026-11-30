import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.IncomeDeductionsTransferEventsLaw
open Lean

inductive Code where
  | sec18031_5
  | sec18036
  | sec18039
  | sec18042
  | sec18171
  | sec18171_5
  | sec18178
  | secUS_1031
  | secUS_1032
  | secUS_1035
  | secUS_1036
  | secUS_1037
  | secUS_1052
  | sec17054
  | sec17054_1
  | sec17054_5
  | sec17054_7
  | sec17055
  | sec17061
  | sec17072
  | sec17073
  | sec17073_5
  | sec17077
  | sec17052
  | sec17052_1
  | sec17052_2
  | sec17039
  | sec17039_2
  | sec17052_10
  | sec17052_11
  | sec17053_5
  | sec17131_1
  | sec17131_2
  | sec17155
  | sec17147_7
  | secUS_139F
  | secUS_107
  | secUS_122
  | secUS_139B
  | secUS_139C
  | sec17156_2
  | sec17156
  | sec17131_4
  | sec17131_7
  | sec17131_12
  | sec17131_15
  | sec17131_21
  | sec17131_22
  | sec17132_3
  | sec17132_4
  | sec17132_5
  | sec17132_8
  | sec17132_9
  | sec17132_10
  | sec17132_11
  | sec17138
  | sec17141_5
  | secUS_1341
  | sec17049
  | sec17052_6
  | sec17052_25
  | sec17082
  | sec17085
  | sec17085_7
  | secUS_86
  | sec17087
  | sec17087_5
  | sec17088
  | sec17091
  | secUS_123
  | secUS_139
  | secUS_139M
  | sec17138_8
  | sec17139_2
  | sec17139_3
  | sec17140_5
  | sec17142_5
  | secUS_112
  | secUS_134
  | sec17144
  | sec17144_5
  | sec17144_8
  | sec17145
  | sec17149
  | sec17151
  | secUS_127
  | secUS_117
  | secUS_84
  | secUS_121
  | sec17152
  | sec17201_3
  | sec17203
  | sec17204
  | sec17206
  | sec17207_14
  | sec17208_1
  | sec17209
  | sec17215
  | sec17225
  | sec17260
  | sec17270
  | sec17271
  | sec17275
  | sec17276_21
  | sec17276_23
  | sec17276_24
  | sec17280
  | sec17301_3
  | sec17302
  | sec17307
  | sec17250
  | sec17250_5
  | sec17255
  | secUS_169
  | secUS_179
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .sec18031_5 => "18031.5"
  | .sec18036 => "18036"
  | .sec18039 => "18039"
  | .sec18042 => "18042"
  | .sec18171 => "18171"
  | .sec18171_5 => "18171.5"
  | .sec18178 => "18178"
  | .secUS_1031 => "US:1031"
  | .secUS_1032 => "US:1032"
  | .secUS_1035 => "US:1035"
  | .secUS_1036 => "US:1036"
  | .secUS_1037 => "US:1037"
  | .secUS_1052 => "US:1052"
  | .sec17054 => "17054"
  | .sec17054_1 => "17054.1"
  | .sec17054_5 => "17054.5"
  | .sec17054_7 => "17054.7"
  | .sec17055 => "17055"
  | .sec17061 => "17061"
  | .sec17072 => "17072"
  | .sec17073 => "17073"
  | .sec17073_5 => "17073.5"
  | .sec17077 => "17077"
  | .sec17052 => "17052"
  | .sec17052_1 => "17052.1"
  | .sec17052_2 => "17052.2"
  | .sec17039 => "17039"
  | .sec17039_2 => "17039.2"
  | .sec17052_10 => "17052.10"
  | .sec17052_11 => "17052.11"
  | .sec17053_5 => "17053.5"
  | .sec17131_1 => "17131.1"
  | .sec17131_2 => "17131.2"
  | .sec17155 => "17155"
  | .sec17147_7 => "17147.7"
  | .secUS_139F => "US:139F"
  | .secUS_107 => "US:107"
  | .secUS_122 => "US:122"
  | .secUS_139B => "US:139B"
  | .secUS_139C => "US:139C"
  | .sec17156_2 => "17156.2"
  | .sec17156 => "17156"
  | .sec17131_4 => "17131.4"
  | .sec17131_7 => "17131.7"
  | .sec17131_12 => "17131.12"
  | .sec17131_15 => "17131.15"
  | .sec17131_21 => "17131.21"
  | .sec17131_22 => "17131.22"
  | .sec17132_3 => "17132.3"
  | .sec17132_4 => "17132.4"
  | .sec17132_5 => "17132.5"
  | .sec17132_8 => "17132.8"
  | .sec17132_9 => "17132.9"
  | .sec17132_10 => "17132.10"
  | .sec17132_11 => "17132.11"
  | .sec17138 => "17138"
  | .sec17141_5 => "17141.5"
  | .secUS_1341 => "US:1341"
  | .sec17049 => "17049"
  | .sec17052_6 => "17052.6"
  | .sec17052_25 => "17052.25"
  | .sec17082 => "17082"
  | .sec17085 => "17085"
  | .sec17085_7 => "17085.7"
  | .secUS_86 => "US:86"
  | .sec17087 => "17087"
  | .sec17087_5 => "17087.5"
  | .sec17088 => "17088"
  | .sec17091 => "17091"
  | .secUS_123 => "US:123"
  | .secUS_139 => "US:139"
  | .secUS_139M => "US:139M"
  | .sec17138_8 => "17138.8"
  | .sec17139_2 => "17139.2"
  | .sec17139_3 => "17139.3"
  | .sec17140_5 => "17140.5"
  | .sec17142_5 => "17142.5"
  | .secUS_112 => "US:112"
  | .secUS_134 => "US:134"
  | .sec17144 => "17144"
  | .sec17144_5 => "17144.5"
  | .sec17144_8 => "17144.8"
  | .sec17145 => "17145"
  | .sec17149 => "17149"
  | .sec17151 => "17151"
  | .secUS_127 => "US:127"
  | .secUS_117 => "US:117"
  | .secUS_84 => "US:84"
  | .secUS_121 => "US:121"
  | .sec17152 => "17152"
  | .sec17201_3 => "17201.3"
  | .sec17203 => "17203"
  | .sec17204 => "17204"
  | .sec17206 => "17206"
  | .sec17207_14 => "17207.14"
  | .sec17208_1 => "17208.1"
  | .sec17209 => "17209"
  | .sec17215 => "17215"
  | .sec17225 => "17225"
  | .sec17260 => "17260"
  | .sec17270 => "17270"
  | .sec17271 => "17271"
  | .sec17275 => "17275"
  | .sec17276_21 => "17276.21"
  | .sec17276_23 => "17276.23"
  | .sec17276_24 => "17276.24"
  | .sec17280 => "17280"
  | .sec17301_3 => "17301.3"
  | .sec17302 => "17302"
  | .sec17307 => "17307"
  | .sec17250 => "17250"
  | .sec17250_5 => "17250.5"
  | .sec17255 => "17255"
  | .secUS_169 => "US:169"
  | .secUS_179 => "US:179"

def Code.words : Code → List String
  -- CA:18031.5@RTC18031.5.202523158
  | .sec18031_5 =>
    ["(a) The amendments made by Section 13303(a) and (b) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) to Section 1031 of the Internal Revenue Code, relating to exchange of real property held for productive use or investment, shall apply, except as otherwise provided in this section.",
    "(b) (1) (A) In the case of a taxpayer who is a head of household, a surviving spouse, or spouses filing a joint return, this section shall only apply to those taxpayers with adjusted gross income, as defined in Section 17072, of five hundred thousand dollars ($500,000) or more for the taxable year in which the exchange begins.",
    "(B) In the case of a taxpayer filing an individual return, this section shall only apply to those taxpayers with adjusted gross income, as defined in Section 17072, of two hundred fifty thousand dollars ($250,000) or more for the taxable year in which the exchange begins.",
    "(2) This subdivision shall not apply for taxable years beginning on or after January 1, 2025.",
    "(c) (1) This section shall apply to exchanges completed after January 10, 2019.",
    "(2) This section shall not apply to an exchange where the property to be disposed of by the taxpayer in the exchange is disposed of by that taxpayer on or before January 10, 2019, or where the property to be received by the taxpayer in the exchange is received by that taxpayer on or before January 10, 2019."]
  -- CA:18036@RTC18036.202523159
  | .sec18036 =>
    ["(a) In addition to the adjustments to basis provided by Section 1016(a) of the Internal Revenue Code, a proper adjustment shall also be made for amounts allowed as deductions as deferred expenses under subdivision (b) of former Section 17689 or former Section 17689.5 (relating to certain exploration expenditures) and resulting in a reduction of the taxpayer’s taxes under this part, but not less than the amounts allowable under those sections for the taxable year and prior years. A proper adjustment shall also be made for amounts deducted under Section 17252.5, 17265, or 17266.",
    "(b) Notwithstanding the provisions of Sections 164(a) and 1016(a) of the Internal Revenue Code, no adjustment to basis shall be made for any of the following:",
    "(1) Abandonment fees paid in respect of property on which the open-space easement is terminated under Section 51061 or 51093 of the Government Code.",
    "(2) Tax recoupment fees paid under Section 51142 of the Government Code.",
    "(3) Sales or use tax which is paid or incurred by the taxpayer in connection with the acquisition of property for which a tax credit is claimed pursuant to Section 17052.13.",
    "(c) The provisions of Section 1016(c) of the Internal Revenue Code, relating to increase in basis of property on which additional estate tax is imposed, shall be applicable.",
    "(d) The amendments made to Section 1016 of the Internal Revenue Code by Section 1913(a) of Public Law 102-486, relating to deduction for clean-fuel vehicles and certain refueling property, shall apply to property placed in service after June 30, 1993, without respect to taxable year.",
    "(e) The provisions of Section 1016(a)(38) of the Internal Revenue Code, relating to basis adjustments for capital gains invested in opportunity zones, shall not apply."]
  -- CA:18039@RTC18039.200318521
  | .sec18039 =>
    ["Section 1052 of the Internal Revenue Code, relating to basis established by prior revenue acts, is modified as follows:",
    "(a) Section 1052(c) of the Internal Revenue Code does not apply.",
    "(b) If the property was acquired, after February 28, 1913, in a transaction to which the Personal Income Tax Law of 1954 applied, and the basis thereof, for purposes of the Personal Income Tax Law of 1954, was prescribed by Section 17747, 17751, 17755, 17756, 17757, 17758, or 17788 of that law, then for purposes of this part the basis shall be the same as the basis therein prescribed in the Personal Income Tax Law of 1954."]
  -- CA:18042@RTC18042.202523160
  | .sec18042 =>
    ["(a) Section 1042 of the Internal Revenue Code, relating to sales of stock to employee stock ownership plans or certain cooperatives, shall apply to taxable years beginning on or after January 1, 1995.",
    "(b) For taxable years beginning on or after January 1, 1998, and before January 1, 2028, Section 1042 of the Internal Revenue Code, relating to sales of stock to employee stock ownership plans or certain cooperatives, is modified to provide that the term “domestic corporation” shall instead mean “domestic C corporation.”",
    "(c) For taxable years beginning on or after January 1, 2028, Section 1042(h) of the Internal Revenue Code, relating to application of section to sale of stock in S corporation, shall apply.",
    "(d) Section 1042(g) of the Internal Revenue Code, relating to application of section to sales of stock in agricultural refiners and processors to eligible farm cooperatives, shall not apply."]
  -- CA:18171@RTC18171.200318525
  | .sec18171 =>
    ["Section 1250(b) of the Internal Revenue Code, relating to additional depreciation, is modified as follows:",
    "(a) “Depreciation adjustments,” as defined in Section 1250(b)(3) of the Internal Revenue Code, do not include the following:",
    "(1) For taxable years beginning on or after January 1, 1983, amortization under Section 17251 or under Section 188 of the Internal Revenue Code.",
    "(2) For taxable years beginning prior to January 1, 1983, amortization under former Section 17226, relating to pollution control facilities, or former Section 17227, relating to trademarks.",
    "(b) “Additional depreciation,” as defined in Section 1250(b)(4) of the Internal Revenue Code, includes the following:",
    "(1) For taxable years beginning on or after January 1, 1983, amortization under Section 167(k) of the Internal Revenue Code.",
    "(2) For taxable years beginning before January 1, 1983, amortization under former Section 17211.7, relating to low-income rental housing, or former Section 17228.5, relating to certified historic structures."]
  -- CA:18171.5@RTC18171.5.200318526
  | .sec18171_5 =>
    ["Section 1250(a) of the Internal Revenue Code is modified as follows:",
    "(a) The date “December 31, 1970” is substituted for “July 24, 1969,” and “December 31, 1969.”",
    "(b) The date “January 1, 1971” is substituted for “January 1, 1970.”",
    "(c) The date “December 31, 1976” is substituted for “December 31, 1975.”",
    "(d) The date “January 1, 1977” is substituted for “January 1, 1976.”"]
  -- CA:18178@RTC18178.199832242
  | .sec18178 =>
    ["Section 1272 of the Internal Revenue Code shall be modified as follows:",
    "(a) For taxable years beginning on or after January 1, 1987, and before the taxable year in which the debt obligation matures or is sold, exchanged, or otherwise disposed, the amount included in gross income under this part shall be the same as the amount included in gross income on the federal tax return.",
    "(b) The difference between the amount included in gross income on the federal return and the amount included in gross income under this part, with respect to obligations issued after December 31, 1984, for taxable years beginning before January 1, 1987, shall be included in gross income in the taxable year in which the debt obligation matures or is sold, exchanged, or otherwise disposed.",
    "(c) Section 1004(b) of the Taxpayer Relief Act of 1997 (P.L. 105-34), relating to the effective date for determination of original issue discount where pooled debt obligations are subject to acceleration, is modified to provide that the changes to Section 1272(a)(6) of the Internal Revenue Code made by the act adding this subdivision shall apply to taxable years beginning on or after January 1, 1998, and the amount taken into account under Section 481 of the Internal Revenue Code shall be taken into account ratably over the four-taxable-year period beginning with the first taxable year beginning on or after January 1, 1998."]
  -- US:1031
  | .secUS_1031 =>
    ["No gain or loss shall be recognized on the exchange of real property held for productive use in a trade or business or for investment if such real property is exchanged solely for real property of like kind which is to be held either for productive use in a trade or business or for investment.",
    "This subsection shall not apply to any exchange of real property held primarily for sale.",
    "For purposes of this subsection, any property received by the taxpayer shall be treated as property which is not like-kind property if—",
    "such property is not identified as property to be received in the exchange on or before the day which is 45 days after the date on which the taxpayer transfers the property relinquished in the exchange, or",
    "such property is received after the earlier of—",
    "the day which is 180 days after the date on which the taxpayer transfers the property relinquished in the exchange, or",
    "the due date (determined with regard to extension) for the transferor’s return of the tax imposed by this chapter for the taxable year in which the transfer of the relinquished property occurs.",
    "If an exchange would be within the provisions of subsection (a), of section 1035(a), of section 1036(a), or of section 1037(a), if it were not for the fact that the property received in exchange consists not only of property permitted by such provisions to be received without the recognition of gain, but also of other property or money, then the gain, if any, to the recipient shall be recognized, but in an amount not in excess of the sum of such money and the fair market value of such other property.",
    "If an exchange would be within the provisions of subsection (a), of section 1035(a), of section 1036(a), or of section 1037(a), if it were not for the fact that the property received in exchange consists not only of property permitted by such provisions to be received without the recognition of gain or loss, but also of other property or money, then no loss from the exchange shall be recognized.",
    "If property was acquired on an exchange described in this section, section 1035(a), section 1036(a), or section 1037(a), then the basis shall be the same as that of the property exchanged, decreased in the amount of any money received by the taxpayer and increased in the amount of gain or decreased in the amount of loss to the taxpayer that was recognized on such exchange. If the property so acquired consisted in part of the type of property permitted by this section, section 1035(a), section 1036(a), or section 1037(a), to be received without the recognition of gain or loss, and in part of other property, the basis provided in this subsection shall be allocated between the properties (other than money) received, and for the purpose of the allocation there shall be assigned to such other property an amount equivalent to its fair market value at the date of the exchange. For purposes of this section, section 1035(a), and section 1036(a), where as part of the consideration to the taxpayer another party to the exchange assumed (as determined under section 357(d)) a liability of the taxpayer, such assumption shall be considered as money received by the taxpayer on the exchange.",
    "For purposes of this section, an interest in a partnership which has in effect a valid election under section 761(a) to be excluded from the application of all of subchapter K shall be treated as an interest in each of the assets of such partnership and not as an interest in a partnership.",
    "If—",
    "a taxpayer exchanges property with a related person,",
    "there is nonrecognition of gain or loss to the taxpayer under this section with respect to the exchange of such property (determined without regard to this subsection), and",
    "before the date 2 years after the date of the last transfer which was part of such exchange—",
    "the related person disposes of such property, or",
    "the taxpayer disposes of the property received in the exchange from the related person which was of like kind to the property transferred by the taxpayer,",
    "there shall be no nonrecognition of gain or loss under this section to the taxpayer with respect to such exchange; except that any gain or loss recognized by the taxpayer by reason of this subsection shall be taken into account as of the date on which the disposition referred to in subparagraph (C) occurs.",
    "For purposes of paragraph (1)(C), there shall not be taken into account any disposition—",
    "after the earlier of the death of the taxpayer or the death of the related person,",
    "in a compulsory or involuntary conversion (within the meaning of section 1033) if the exchange occurred before the threat or imminence of such conversion, or",
    "with respect to which it is established to the satisfaction of the Secretary that neither the exchange nor such disposition had as one of its principal purposes the avoidance of Federal income tax.",
    "For purposes of this subsection, the term “related person” means any person bearing a relationship to the taxpayer described in section 267(b) or 707(b)(1).",
    "This section shall not apply to any exchange which is part of a transaction (or series of transactions) structured to avoid the purposes of this subsection.",
    "If paragraph (2) applies to any property for any period, the running of the period set forth in subsection (f)(1)(C) with respect to such property shall be suspended during such period.",
    "This paragraph shall apply to any property for any period during which the holder’s risk of loss with respect to the property is substantially diminished by—",
    "the holding of a put with respect to such property,",
    "the holding by another person of a right to acquire such property, or",
    "a short sale or any other transaction.",
    "Real property located in the United States and real property located outside the United States are not property of a like kind."]
  -- US:1032
  | .secUS_1032 =>
    ["No gain or loss shall be recognized to a corporation on the receipt of money or other property in exchange for stock (including treasury stock) of such corporation. No gain or loss shall be recognized by a corporation with respect to any lapse or acquisition of an option, or with respect to a securities futures contract (as defined in section 1234B), to buy or sell its stock (including treasury stock).",
    "For basis of property acquired by a corporation in certain exchanges for its stock, see section 362."]
  -- US:1035
  | .secUS_1035 =>
    ["No gain or loss shall be recognized on the exchange of—",
    "a contract of life insurance for another contract of life insurance or for an endowment or annuity contract or for a qualified long-term care insurance contract;",
    "a contract of endowment insurance (A) for another contract of endowment insurance which provides for regular payments beginning at a date not later than the date payments would have begun under the contract exchanged, or (B) for an annuity contract, or (C) for a qualified long-term care insurance contract;",
    "an annuity contract for an annuity contract or for a qualified long-term care insurance contract; or",
    "a qualified long-term care insurance contract for a qualified long-term care insurance contract.",
    "For the purpose of this section—",
    "A contract of endowment insurance is a contract with an insurance company which depends in part on the life expectancy of the insured, but which may be payable in full in a single payment during his life.",
    "An annuity contract is a contract to which paragraph (1) applies but which may be payable during the life of the annuitant only in installments. For purposes of the preceding sentence, a contract shall not fail to be treated as an annuity contract solely because a qualified long-term care insurance contract is a part of or a rider on such contract.",
    "A contract of life insurance is a contract to which paragraph (1) applies but which is not ordinarily payable in full during the life of the insured. For purposes of the preceding sentence, a contract shall not fail to be treated as a life insurance contract solely because a qualified long-term care insurance contract is a part of or a rider on such contract.",
    "To the extent provided in regulations, subsection (a) shall not apply to any exchange having the effect of transferring property to any person other than a United States person.",
    "For rules relating to recognition of gain or loss where an exchange is not solely in kind, see subsections (b) and (c) of section 1031.",
    "For rules relating to the basis of property acquired in an exchange described in subsection (a), see subsection (d) of section 1031."]
  -- US:1036
  | .secUS_1036 =>
    ["No gain or loss shall be recognized if common stock in a corporation is exchanged solely for common stock in the same corporation, or if preferred stock in a corporation is exchanged solely for preferred stock in the same corporation.",
    "For purposes of this section, nonqualified preferred stock (as defined in section 351(g)(2)) shall be treated as property other than stock.",
    "For rules relating to recognition of gain or loss where an exchange is not solely in kind, see subsections (b) and (c) of section 1031.",
    "For rules relating to the basis of property acquired in an exchange described in subsection (a), see subsection (d) of section 1031."]
  -- US:1037
  | .secUS_1037 =>
    ["When so provided by regulations promulgated by the Secretary in connection with the issue of obligations of the United States, no gain or loss shall be recognized on the surrender to the United States of obligations of the United States issued under chapter 31 of title 31 in exchange solely for other obligations issued under such chapter.",
    "In any case in which gain has been realized but not recognized because of the provisions of subsection (a) (or so much of section 1031(b) as relates to subsection (a) of this section), to the extent such gain is later recognized by reason of a disposition or redemption of an obligation received in an exchange subject to such provisions, the first sentence of section 1271(c)(2) 1 1 See References in Text note below. shall apply to such gain as though the obligation disposed of or redeemed were the obligation surrendered to the Government in the exchange rather than the obligation actually disposed of or redeemed. For purposes of this paragraph and subpart A of part V of subchapter P, if the obligation surrendered in the exchange is a nontransferable obligation described in subsection (a) or (c) of section 454—",
    "the aggregate amount considered, with respect to the obligation surrendered, as ordinary income shall not exceed the difference between the issue price and the stated redemption price which applies at the time of the exchange, and",
    "the issue price of the obligation received in the exchange shall be considered to be the stated redemption price of the obligation surrendered in the exchange, increased by the amount of other consideration (if any) paid to the United States as a part of the exchange.",
    "In any case in which subsection (a) (or so much of section 1031(b) or (c) as relates to subsection (a) of this section) has applied to the exchange of a transferable obligation which was issued at not less than par for another transferable obligation, the issue price of the obligation received from the Government in the exchange shall be considered for purposes of applying subpart A of part V of subchapter P to be the same as the issue price of the obligation surrendered to the Government in the exchange, increased by the amount of other consideration (if any) paid to the United States as a part of the exchange.",
    "For rules relating to the recognition of gain or loss in a case where subsection (a) would apply except for the fact that the exchange was not made solely for other obligations of the United States, see subsections (b) and (c) of section 1031.",
    "For rules relating to the basis of obligations of the United States acquired in an exchange for other obligations described in subsection (a), see subsection (d) of section 1031."]
  -- US:1052
  | .secUS_1052 =>
    ["If the property was acquired, after February 28, 1913 , in any taxable year beginning before January 1, 1934 , and the basis thereof, for purposes of the Revenue Act of 1932 was prescribed by section 113(a)(6), (7), or (9) of such Act ( 47 Stat. 199 ), then for purposes of this subtitle the basis shall be the same as the basis therein prescribed in the Revenue Act of 1932.",
    "If the property was acquired, after February 28, 1913 , in any taxable year beginning before January 1, 1936 , and the basis thereof, for purposes of the Revenue Act of 1934, was prescribed by section 113(a)(6), (7), or (8) of such Act ( 48 Stat. 706 ), then for purposes of this subtitle the basis shall be the same as the basis therein prescribed in the Revenue Act of 1934.",
    "If the property was acquired, after February 28, 1913 , in a transaction to which the Internal Revenue Code of 1939 applied, and the basis thereof, for purposes of the Internal Revenue Code of 1939, was prescribed by section 113(a)(6), (7), (8), (13), (15), (18), (19), or (23) of such code, then for purposes of this subtitle the basis shall be the same as the basis therein prescribed in the Internal Revenue Code of 1939."]
  -- CA:17054@RTC17054.2020991
  | .sec17054 =>
    ["In the case of individuals, the following credits for personal exemption may be deducted from the tax imposed under Section 17041 or 17048, less any increases imposed under paragraph (1) of subdivision (d) or paragraph (1) of subdivision (e), or both, of Section 17560.",
    "(a) In the case of a single individual, a head of household, or a spouse making a separate return, a credit of fifty-two dollars ($52).",
    "(b) In the case of a surviving spouse (as defined in Section 17046), or spouses making a joint return, a credit of one hundred four dollars ($104). If one spouse was a resident for the entire taxable year and the other spouse was a nonresident for all or any portion of the taxable year, the personal exemption shall be divided equally.",
    "(c) In addition to any other credit provided in this section, in the case of an individual who is 65 years of age or over by the end of the taxable year, a credit of fifty-two dollars ($52).",
    "(d) (1) A credit of two hundred twenty-seven dollars ($227) for each dependent (as defined in Section 17056) for whom an exemption is allowable under Section 151(c) of the Internal Revenue Code, relating to additional exemption for dependents. The credit allowed under this subdivision for taxable years beginning on or after January 1, 1999, shall not be adjusted pursuant to subdivision (i) for any taxable year beginning before January 1, 2000.",
    "(2) (A) (i) For taxable years beginning on or after January 1, 2015, and before January 1, 2018, a credit shall not be allowed under paragraph (1) with respect to any individual unless the identification number, as defined in Section 6109 of the Internal Revenue Code, of that individual is included on the return claiming the credit.",
    "(ii) For taxable years beginning on or after January 1, 2018, a credit shall not be allowed under paragraph (1) with respect to any individual unless either of the following occurs:",
    "(I) The identifying number, as defined in Section 6109 of the Internal Revenue Code, of that individual is included on the return claiming the credit.",
    "(II) In the event an individual who is included on the return claiming the credit is ineligible for an identification number required in subclause (I), the taxpayer shall provide information to identify the individual in the form and the manner as prescribed by the Franchise Tax Board.",
    "(B) A disallowance of a credit due to the omission of a correct identification number required under this paragraph, may be assessed by the Franchise Tax Board in the same manner as is provided by Section 19051 in the case of a mathematical error appearing on the return. A claimant shall have the right to claim a credit or refund of adjusted amounts within the period provided in Section 19306, 19307, 19308, or 19311, whichever period expires later.",
    "(3) (A) For taxable years beginning on or after January 1, 2009, the credit allowed under paragraph (1) for each dependent shall be equal to the credit allowed under subdivision (a). This subparagraph shall cease to be operative for taxable years beginning on or after January 1, 2011, unless the Director of Finance makes the notification pursuant to Section 99040 of the Government Code, in which case this subparagraph shall cease to be operative for taxable years beginning on or after January 1, 2013.",
    "(B) For taxable years that subparagraph (A) ceases to be operative, the credit allowed under paragraph (1) for each dependent shall be equal to the amount that would be allowed if subparagraph (A) had never been operative.",
    "(e) A credit for personal exemption of fifty-two dollars ($52) for the taxpayer if the taxpayer is blind at the end of the taxpayer’s taxable year.",
    "(f) A credit for personal exemption of fifty-two dollars ($52) for the spouse of the taxpayer if a separate return is made by the taxpayer, and if the spouse is blind and, for the calendar year in which the taxable year of the taxpayer begins, has no gross income and is not the dependent of another taxpayer.",
    "(g) For the purposes of this section, an individual is blind only if either (1) the individual’s central visual acuity does not exceed 20/200 in the better eye with correcting lenses, or (2) the individual’s visual acuity is greater than 20/200 but is accompanied by a limitation in the fields of vision such that the widest diameter of the visual field subtends an angle no greater than 20 degrees.",
    "(h) In the case of an individual with respect to whom a credit under this section is allowable to another taxpayer for a taxable year beginning in the calendar year in which the individual’s taxable year begins, the credit amount applicable to that individual for that individual’s taxable year is zero.",
    "(i) For each taxable year beginning on or after January 1, 1989, the Franchise Tax Board shall compute the credits prescribed in this section. That computation shall be made as follows:",
    "(1) The Department of Industrial Relations shall transmit annually to the Franchise Tax Board the percentage change in the California Consumer Price Index for all items from June of the prior calendar year to June of the current calendar year, no later than August 1 of the current calendar year.",
    "(2) The Franchise Tax Board shall add 100 percent to the percentage change figure which is furnished to them pursuant to paragraph (1), and divide the result by 100.",
    "(3) The Franchise Tax Board shall multiply the immediately preceding taxable year credits by the inflation adjustment factor determined in paragraph (2), and round off the resulting products to the nearest one dollar ($1).",
    "(4) In computing the credits pursuant to this subdivision, the credit provided in subdivision (b) shall be twice the credit provided in subdivision (a)."]
  -- CA:17054.1@RTC17054.1.19914747
  | .sec17054_1 =>
    ["(a) (1) In the case of any taxpayer whose federal adjusted gross income for the taxable year exceeds the threshold amount, each credit to which this section applies shall be reduced by six dollars ($6) for each two thousand five hundred dollars ($2,500), or fraction thereof, by which the taxpayer’s federal adjusted gross income exceeds the threshold amount.",
    "(2) In the case of credit allowed by subdivision (b) of Section 17054 (relating to joint returns and surviving spouses), the “six dollars ($6)” referred to in paragraph (1) shall be applied by substituting “twelve dollars ($12).”",
    "(3) In the case of a married individual filing a separate return, the “two thousand five hundred dollars ($2,500)” referred to in paragraph (1) shall be applied by substituting “one thousand two hundred fifty dollars ($1,250).”",
    "(4) Under no circumstances shall any credit reduced by paragraph (1) be reduced below zero.",
    "(b) For purposes of this section, “threshold amount” means the following:",
    "(1) Two hundred thousand dollars ($200,000) in the case of a joint return or a surviving spouse, as defined by Section 17046.",
    "(2) One hundred fifty thousand dollars ($150,000) in the case of a head of a household, as defined by Section 17042.",
    "(3) One hundred thousand dollars ($100,000) in the case of an individual who is not married and who is not a surviving spouse or head of a household.",
    "(4) One hundred thousand dollars ($100,000) in the case of a married individual filing a separate return.",
    "(c) This section shall apply to the following credits:",
    "(1) Each of the credits allowed by Section 17054.",
    "(2) The credit allowed by Section 17054.6.",
    "(d) In the case of a taxpayer filing a nonresident or part-year resident return, the reduction of exemption credits, as provided by this section, shall be applicable prior to proration of those credits as provided by Section 17055.",
    "(e) For purposes of this section, marital status shall be determined under Section 17021.5.",
    "(f) For taxable years beginning on or after January 1, 1992, the threshold amounts specified in subdivision (b) shall be recomputed annually in the same manner as the recomputation of income tax brackets under subdivision (h) of Section 17041.",
    "(g) This section shall apply to taxable years beginning on or after January 1, 1991."]
  -- CA:17054.5@RTC17054.5.19999876.5
  | .sec17054_5 =>
    ["(a) (1) There shall be allowed as a credit against the “net tax” (as defined in Section 17039) of a qualified individual an amount equal to 30 percent of the net tax.",
    "(2) For taxable years beginning on or after January 1, 1987, and before January 1, 1988, a qualified individual means a qualified joint custody head of household as defined in subdivision (c).",
    "(3) For taxable years beginning on or after January 1, 1988, a qualified individual means either of the following:",
    "(A) A “qualified joint custody head of household” as defined in subdivision (c).",
    "(B) A “qualified taxpayer” as defined in subdivision (e).",
    "(4) The amount of the credit under this section shall not exceed two hundred dollars ($200) for any taxable year.",
    "(b) For each taxable year beginning on or after January 1, 1988, the Franchise Tax Board shall recompute the maximum credit prescribed in subdivision (a). That computation shall be made as follows:",
    "(1) The California Department of Industrial Relations shall transmit annually to the Franchise Tax Board the percentage change in the California Consumer Price Index as modified for rental equivalent homeownership for all items from June of the prior calendar year to June of the current calendar year, no later than August 1 of the current calendar year.",
    "(2) The Franchise Tax Board shall add 100 percent to the percentage change figure which is furnished to them pursuant to paragraph (1) and divide the result by 100.",
    "(3) The Franchise Tax Board shall multiply the immediately preceding taxable year credit by the inflation adjustment factor determined in paragraph (2), and round off the resulting product to the nearest one dollar ($1).",
    "(c) “Qualified joint custody head of household” means an individual who meets all of the following:",
    "(1) Is not married at the close of the taxable year, or files a separate return and does not have his or her spouse as a member of his or her household during the entire taxable year.",
    "(2) Maintains as his or her home a household which constitutes for the taxable year the principal place of abode for a qualifying child, as defined in subdivision (d), for no less than 146 days of the taxable year but no more than 219 days of the taxable year, under a decree of dissolution or separate maintenance, or under a written agreement between the parents prior to the issuance of a decree of dissolution or separate maintenance where the proceedings have been initiated.",
    "(3) Furnishes over one-half the cost of maintaining the household during the taxable year.",
    "(4) Does not qualify as a head of household under Section 17042 or as a surviving spouse under Section 17046.",
    "(d) For purposes of this section, a “qualifying child” means a son, stepson, daughter, or stepdaughter of the taxpayer or a descendant of a son or daughter of the taxpayer, but if that son, stepson, daughter, stepdaughter, or descendant is married at the close of the taxpayer’s taxable year, only if the taxpayer is entitled to a credit for the taxable year for that person under Section 17054.",
    "(e) “Qualified taxpayer” means an individual who meets all of the following:",
    "(1) Is married and files a separate return.",
    "(2) During the last six months of the taxable year the taxpayer’s spouse was not a member of the taxpayer’s household.",
    "(3) Maintains a household, whether or not the taxpayer’s home, which constitutes the principal place of abode of a dependent mother or father of the taxpayer for the taxable year.",
    "(4) Furnishes over one-half of the cost of maintaining the household during the taxable year.",
    "(5) Does not qualify as a head of household under Section 17042 or as a surviving spouse under Section 17046."]
  -- CA:17054.7@RTC17054.7.199387712
  | .sec17054_7 =>
    ["(a) There shall be allowed as a credit against the “net tax” (as defined in Section 17039) for a “qualified senior head of household” (as defined in subdivision (c)) an amount equal to 2 percent of the taxable income.",
    "(b) For each taxable year beginning on or after January 1, 1991, the Franchise Tax Board shall recompute the adjusted gross income specified in paragraph (3) of subdivision (c). Those computations shall be made as follows:",
    "(1) The California Department of Industrial Relations shall transmit annually to the Franchise Tax Board the percentage change in the California Consumer Price Index as modified for rental equivalent home ownership for all items from June of the prior calendar year to June of the current calendar year, no later than August 1 of the current calendar year.",
    "(2) The Franchise Tax Board shall add 100 percent to the percentage change figure which is furnished pursuant to paragraph (1) and divide the result by 100.",
    "(3) The Franchise Tax Board shall multiply the amount for the immediately preceding taxable year for the adjusted gross income limitation specified in paragraph (3) of subdivision (c) by the inflation adjustment factor determined in paragraph (2), and round off the resulting product to the nearest one dollar ($1).",
    "(c) “Qualified senior head of household” means an individual who meets all of the following:",
    "(1) Attained the age of 65 before the close of the taxable year.",
    "(2) Qualified as the head of household in accordance with Section 17042 for either of the two taxable years immediately preceding the taxable year by providing a household for a qualifying individual who died during either of the two taxable years immediately preceding the taxable year.",
    "(3) Whose adjusted gross income for the taxable year does not exceed thirty-seven thousand five hundred dollars ($37,500)."]
  -- CA:17055@RTC17055.20251711
  | .sec17055 =>
    ["(a) An individual who is a nonresident or a part-year resident shall be allowed all credits provided under this part against the “net tax,” as defined by Section 17039, except those described in subdivision (b) and in Section 17053.5, relating to the renter’s credit, and Section 18002, relating to taxes paid to another state, in the same proportion as the ratio that “taxable income of a nonresident or part-year resident” computed under paragraph (1) of subdivision (i) of Section 17041 bears to “total taxable income,” as defined in Section 17301.5.",
    "(b) Credits allowed under this part that are conditional upon a transaction occurring wholly within California and the credit allowed under Section 17052.10 or 17052.11 shall be allowed in their entirety."]
  -- CA:17061@RTC17061.19771252
  | .sec17061 =>
    ["(a) In the case of a person entitled to a refund pursuant to Section 1176 of the Unemployment Insurance Code, there shall be a credit against the tax imposed under this part in the amount of such refund. If the tax due after deduction of any other credit under this part is less than the credit allowable pursuant to this section, the difference shall be a tax refund.",
    "(b) If the Franchise Tax Board disallows the refund or credit provided for by this section, the Franchise Tax Board shall notify the claimant accordingly. The Franchise Tax Board’s action upon the credit or refund is final unless the claimant files a protest with the Director of Employment Development pursuant to Section 1176.5 of the Unemployment Insurance Code. None of the remedies provided by this part shall be available to such claimant."]
  -- CA:17072@RTC17072.2010149
  | .sec17072 =>
    ["(a) Section 62 of the Internal Revenue Code, relating to adjusted gross income defined, shall apply, except as otherwise provided.",
    "(b) Section 62(a)(2)(D) of the Internal Revenue Code, relating to certain expenses of elementary and secondary school teachers, shall not apply.",
    "(c) Section 62(a)(21) of the Internal Revenue Code, relating to attorneys fees relating to awards to whistleblowers, shall not apply."]
  -- CA:17073@RTC17073.2002664202
  | .sec17073 =>
    ["(a) Section 63 of the Internal Revenue Code, relating to taxable income defined, shall apply, except as otherwise provided.",
    "(b) The deduction allowed by Section 17208.1, relating to interest on loans or financed indebtedness obtained from a publicly owned utility for the purchase and installation of energy efficient products or equipment, may not be treated as a miscellaneous itemized deduction under Section 67(a) of the Internal Revenue Code, relating to the 2-percent floor on miscellaneous deductions.",
    "(c) For individuals who do not itemize deductions, the standard deduction computed in accordance with Section 17073.5 shall be allowed as a deduction in computing taxable income."]
  -- CA:17073.5@RTC17073.5.199832216
  | .sec17073_5 =>
    ["(a) A taxpayer may elect to take a standard deduction as follows:",
    "(1) In the case of a taxpayer, other than a head of a household or a surviving spouse (as defined in Section 17046) or a married couple filing a joint return, the standard deduction shall be one thousand eight hundred eighty dollars ($1,880).",
    "(2) In the case of a head of household or a surviving spouse (as defined in Section 17046) or a married couple filing a joint return, the standard deduction shall be three thousand seven hundred sixty dollars ($3,760).",
    "(b) The standard deduction provided for in subdivision (a) shall be in lieu of all deductions other than those which are to be subtracted from gross income in computing adjusted gross income under Section 17072.",
    "(c) (1) The provisions of this section shall be applied in lieu of the provisions of Sections 63(c) and 63(f) of the Internal Revenue Code, relating to standard deductions.",
    "(2) Notwithstanding paragraph (1), Section 63(c)(5) of the Internal Revenue Code, relating to limitations on the standard deduction of certain dependents, and Section 63(c)(6)of the Internal Revenue Code, relating to certain individuals not eligible for the standard deduction, shall apply, except as otherwise provided. For purposes of this paragraph, the amount specified in Section 63(c)(5) of the Internal Revenue Code shall be adjusted for inflation in accordance with the provisions of Section 63(c)(4) of the Internal Revenue Code.",
    "(d) For each taxable year beginning on or after January 1, 1988, the Franchise Tax Board shall recompute the standard deduction amounts prescribed in subdivision (a). That computation shall be made as follows:",
    "(1) The California Department of Industrial Relations shall transmit annually to the Franchise Tax Board the percentage change in the California Consumer Price Index for all items from June of the prior calendar year to June of the current calendar year, no later than August 1 of the current calendar year.",
    "(2) The Franchise Tax Board shall compute an inflation adjustment factor by adding 100 percent to that portion of the percentage change figure which is furnished pursuant to paragraph (1) and dividing the result by 100.",
    "(3) The Franchise Tax Board shall multiply the standard deduction amounts in the preceding taxable year by the inflation adjustment factor determined in paragraph (2), and round off the resulting products to the nearest one dollar ($1).",
    "(4) In computing the standard deduction amounts pursuant to this subdivision, the amount provided in paragraph (2) of subdivision (a) shall be twice the amount provided in paragraph (1) of subdivision (a)."]
  -- CA:17077@RTC17077.20262363
  | .sec17077 =>
    ["Section 68 of the Internal Revenue Code, relating to overall limitation on itemized deductions, shall apply, except as otherwise provided.",
    "(a) “Six percent” shall be substituted for “3 percent” in Section 68(a)(1) of the Internal Revenue Code.",
    "(b) Section 68(b)(1) of the Internal Revenue Code shall not apply and in lieu thereof the term “applicable amount” in each place it appears in Section 68(a) of the Internal Revenue Code means one hundred thousand dollars ($100,000) in the case of a single individual, or a spouse filing a separate return, one hundred fifty thousand dollars ($150,000) in the case of a head of household, and two hundred thousand dollars ($200,000) in the case of a surviving spouse, or spouses filing a joint return.",
    "(c) Section 68(b)(2) of the Internal Revenue Code, relating to inflation adjustments, shall not apply. However, for any taxable year beginning on or after January 1, 1992, the applicable amounts specified in subdivision (b) shall be recomputed annually in the same manner as the recomputation of income tax brackets under subdivision (h) of Section 17041.",
    "(d) Section 68(f) of the Internal Revenue Code, relating to section not to apply, shall not apply."]
  -- CA:17052@RTC17052.20262362
  | .sec17052 =>
    ["(a) (1) For each taxable year beginning on or after January 1, 2015, there shall be allowed against the “net tax,” as defined by Section 17039, an earned income tax credit in an amount equal to an amount determined in accordance with Section 32 of the Internal Revenue Code, relating to earned income, as applicable for federal income tax purposes for the taxable year, except as otherwise provided in this section.",
    "(2) (A) The amount of the credit determined under Section 32 of the Internal Revenue Code, relating to earned income, as modified by this section, shall be multiplied by the earned income tax credit adjustment factor for the taxable year.",
    "(B) Unless otherwise specified in the annual Budget Act, the earned income tax credit adjustment factor for a taxable year beginning on or after January 1, 2015, shall be 0 percent.",
    "(C) The earned income tax credit authorized by this section shall only be operative for taxable years for which resources are authorized in the annual Budget Act for the Franchise Tax Board to oversee and audit returns associated with the credit.",
    "(b) (1) In lieu of the table prescribed in Section 32(b)(1) of the Internal Revenue Code, relating to percentages, the credit percentage and the phaseout percentage shall be determined as follows:",
    "In the case of an eligible individual with: | The credit percentage is: | The phaseout percentage is: No qualifying children | 7.65% | 7.65% 1 qualifying child | 34% | 34% 2 qualifying children | 40% | 40% 3 or more qualifying children | 45% | 45%",
    "(2) (A) In lieu of the table prescribed in Section 32(b)(2)(A) of the Internal Revenue Code, the earned income amount and the phaseout amount shall be determined as follows:",
    "In the case of an eligible individual with: | The earned income amount is: | The phaseout amount is: No qualifying children | $3,290 | $3,290 1 qualifying child | $4,940 | $4,940 2 or more qualifying children | $6,935 | $6,935",
    "(B) Section 32(b)(2)(B) of the Internal Revenue Code, relating to joint returns, shall not apply.",
    "(c) (1) Section 32(c)(1)(A)(ii)(I) of the Internal Revenue Code is modified by substituting “this state” for “the United States.”",
    "(2) For each taxable year beginning on or after January 1, 2018, Section 32(c)(1)(A)(ii)(II) of the Internal Revenue Code is modified by deleting “25 but not attained age 65” and inserting in lieu thereof the following: “18.”",
    "(3) Section 32(c)(2)(A) of the Internal Revenue Code is modified as follows:",
    "(A) Section 32(c)(2)(A)(i) of the Internal Revenue Code is modified by deleting “plus” and inserting in lieu thereof the following: “and only if such amounts are subject to withholding pursuant to Division 6 (commencing with Section 13000) of the Unemployment Insurance Code.”",
    "(B) Section 32(c)(2)(A)(ii) of the Internal Revenue Code shall not apply.",
    "(4) For taxable years beginning on or after January 1, 2017, paragraph (3) shall not apply and in lieu thereof Section 32(c)(2)(A) of the Internal Revenue Code is modified as follows:",
    "(A) Section 32(c)(2)(A)(i) of the Internal Revenue Code is modified by deleting “plus” and inserting in lieu thereof the following: “and only if such amounts are subject to withholding pursuant to Division 6 (commencing with Section 13000) of the Unemployment Insurance Code, plus.”",
    "(B) Section 32(c)(2)(A)(ii) of the Internal Revenue Code shall apply.",
    "(5) Section 32(c)(3)(C) of the Internal Revenue Code, relating to place of abode, is modified by substituting “this state” for “the United States.”",
    "(d) Section 32(i)(1) of the Internal Revenue Code is modified by substituting “$3,400” for the amount prescribed in that provision.",
    "(e) (1) In lieu of Section 32(j) of the Internal Revenue Code, relating to inflation adjustments, for taxable years beginning on or after January 1, 2016, the amounts specified in paragraph (2) of subdivision (b) and in subdivision (d) shall be recomputed annually in the same manner as the recomputation of income tax brackets under subdivision (h) of Section 17041.",
    "(2) For each taxable year beginning on or after January 1, 2018, and before January 1, 2019, when recomputing the amounts referenced in paragraph (1), the percentage change in the California Consumer Price Index shall be deemed to be the greater of 3.1 percent or the percentage change in the California Consumer Price Index as calculated under subdivision (h) of Section 17041 for that taxable year.",
    "(3) For each taxable year beginning on or after January 1, 2019, and before January 1, 2020, when recomputing the amounts referenced in paragraph (1), the percentage change in the California Consumer Price Index shall be deemed to be the greater of 3.5 percent or the percentage change in the California Consumer Price Index as calculated under subdivision (h) of Section 17041 for that taxable year.",
    "(f) If the amount allowable as a credit under this section exceeds the tax liability computed under this part for the taxable year, the excess shall be credited against other amounts due, if any, and the balance, if any, shall be paid from the Tax Relief and Refund Account and refunded to the taxpayer.",
    "(g) (1) The Franchise Tax Board may prescribe rules, guidelines, procedures, or other guidance to carry out the purposes of this section. Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any rule, guideline, or procedure prescribed by the Franchise Tax Board pursuant to this section.",
    "(2) (A) The Franchise Tax Board may prescribe any regulations necessary or appropriate to carry out the purposes of this section, including any regulations to prevent improper claims from being filed or improper payments from being made with respect to net earnings from self-employment.",
    "(B) The adoption of any regulations pursuant to subparagraph (A) may be adopted as emergency regulations in accordance with the rulemaking provisions of the Administrative Procedure Act (Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code) and shall be deemed an emergency and necessary for the immediate preservation of the public peace, health and safety, or general welfare. Notwithstanding Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code, these emergency regulations shall not be subject to the review and approval of the Office of Administrative Law. The regulations shall become effective immediately upon filing with the Secretary of State, and shall remain in effect until revised or repealed by the Franchise Tax Board.",
    "(h) Notwithstanding any other law, amounts refunded pursuant to this section shall be treated in the same manner as the federal earned income refund for the purpose of determining eligibility to receive benefits under Division 9 (commencing with Section 10000) of the Welfare and Institutions Code or amounts of those benefits.",
    "(i) (1) For the purpose of implementing the credit allowed by this section for the 2015 taxable year, the Franchise Tax Board shall be exempt from the following:",
    "(A) Special Project Report requirements under State Administrative Manual Sections 4819.36, 4945, and 4945.2.",
    "(B) Special Project Report requirements under Statewide Information Management Manual Section 30.",
    "(C) Section 11.00 of the 2015 Budget Act.",
    "(D) Sections 12101, 12101.5, 12102, and 12102.1 of the Public Contract Code.",
    "(2) The Franchise Tax Board shall formally incorporate the scope, costs, and schedule changes associated with the implementation of the credit allowed by this section in its next anticipated Special Project Report for its Enterprise Data to Revenue Project.",
    "(j) (1) In accordance with Section 41, the purpose of the California Earned Income Tax Credit is to reduce poverty among California’s poorest working families and individuals. To measure whether the credit achieves its intended purpose, the Franchise Tax Board shall annually prepare a written report on the following:",
    "(A) The number of tax returns claiming the credit.",
    "(B) The number of individuals represented on tax returns claiming the credit.",
    "(C) The average credit amount on tax returns claiming the credit.",
    "(D) The distribution of credits by number of dependents and income ranges. The income ranges shall encompass the phase-in and phaseout ranges of the credit.",
    "(E) Using data from tax returns claiming the credit, including an estimate of the federal tax credit determined under Section 32 of the Internal Revenue Code, an estimate of the number of families who are lifted out of deep poverty by the credit and an estimate of the number of families who are lifted out of deep poverty by the combination of the credit and the federal tax credit. For the purposes of this subdivision, a family is in “deep poverty” if the income of the family is less than 50 percent of the federal poverty threshold.",
    "(2) The Franchise Tax Board shall provide the written report to the Senate Committee on Budget and Fiscal Review, the Assembly Committee on Budget, the Senate and Assembly Committees on Appropriations, the Senate Committee on Revenue and Taxation, the Assembly Committee on Revenue and Taxation, and the Senate and Assembly Committees on Human Services.",
    "(k) The tax credit allowed by this section shall be known as the California Earned Income Tax Credit.",
    "(l) The amendments made to this section by Chapter 722 of the Statutes of 2016 shall apply to taxable years beginning on or after January 1, 2016.",
    "(m) (1) For each taxable year beginning on or after January 1, 2017, and before January 1, 2018, if the amount of credit computed pursuant to subdivisions (a) and (b) is less than or equal to one hundred dollars ($100) multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with no qualifying children, or less than or equal to two hundred fifty dollars ($250) multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with one or more qualifying children, and the earned income amount is greater than or equal to the corresponding amount in the table set forth in paragraph (2) below, then in lieu of the table prescribed in paragraph (1) of subdivision (b), the credit percentage and the phaseout percentage shall be determined as follows:",
    "In the case of an eligible individual with: The credit percentage is: The phaseout percentage is: No qualifying children 2.20% 1.22% 1 qualifying child 3.10% 2.29% 2 qualifying children 2.13% 3.45% 3 or more qualifying children 2.12% 3.49%",
    "(2) For each taxable year beginning on or after January 1, 2017, and before January 1, 2018, if the amount of credit computed pursuant to subdivisions (a) and (b) is less than or equal to one hundred dollars ($100) multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with no qualifying children, or less than or equal to two hundred fifty dollars ($250) multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with one or more qualifying children, then in lieu of the table prescribed in subparagraph (A) of paragraph (2) of subdivision (b), the earned income amount and the phaseout amount shall be determined as follows:",
    "In the case of an eligible individual with: The earned income amount is: The phaseout amount is: No qualifying children $5,354 $5,354 1 qualifying child $9,484 $9,484 2 qualifying children $13,794 $13,794 3 or more qualifying children $13,875 $13,875",
    "(n) (1) For each taxable year beginning on or after January 1, 2018, and before January 1, 2019, if the amount of credit computed pursuant to subdivisions (a) and (b) is less than or equal to one hundred three dollars ($103) multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with no qualifying children, or less than or equal to two hundred fifty-eight dollars ($258) multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with one or more qualifying children, and the earned income amount is greater than or equal to the corresponding amount in the table set forth in paragraph (2) below, then in lieu of the table prescribed in paragraph (1) of subdivision (b), the credit percentage and the phaseout percentage shall be determined as follows:",
    "In the case of an eligible individual with: The credit percentage is: The phaseout percentage is: No qualifying children 2.20% 1.08% 1 qualifying child 3.10% 2.00% 2 qualifying children 2.13% 2.82% 3 or more qualifying children 2.12% 2.85%",
    "(2) For each taxable year beginning on or after January 1, 2018, and before January 1, 2019, if the amount of credit computed pursuant to subdivisions (a) and (b) is less than or equal to one hundred three dollars ($103) multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with no qualifying children, or less than or equal to two hundred fifty-eight dollars ($258) multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with one or more qualifying children, then in lieu of the table prescribed in subparagraph (A) of paragraph (2) of subdivision (b), the earned income amount and the phaseout amount shall be determined as follows:",
    "In the case of an eligible individual with: The earned income amount is: The phaseout amount is: No qualifying children $5,520 $5,520 1 qualifying child $9,778 $9,778 2 qualifying children $14,222 $14,222 3 or more qualifying children $14,305 $14,305",
    "(o) (1) For each taxable year beginning on or after January 1, 2019, if the amount of credit computed pursuant to subdivisions (a) and (b) is less than or equal to two hundred dollars ($200) multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with no qualifying children, or less than or equal to five hundred five dollars ($505) multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with one or more qualifying children, and the earned income amount is greater than or equal to the corresponding amount in the table set forth in paragraph (2) below, then in lieu of the table prescribed in paragraph (1) of subdivision (b), the credit percentage and the phaseout percentage shall be determined as follows:",
    "In the case of an eligible individual with: The credit percentage is: The phaseout percentage is: No qualifying children 5.43% 0.92% 1 qualifying child 6.33% 2.88% 2 qualifying children 4.20% 3.75% 3 or more qualifying children 4.15% 3.78%",
    "(2) For each taxable year beginning on or after January 1, 2019, if the amount of credit computed pursuant to subdivisions (a) and (b) is less than or equal to two hundred dollars ($200) multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with no qualifying children, or less than or equal to five hundred five dollars ($505) multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with one or more qualifying children, then in lieu of the table prescribed in subparagraph (A) of paragraph (2) of subdivision (b), the earned income amount and the phaseout amount shall be determined as follows:",
    "In the case of an eligible individual with: The earned income amount is: The phaseout amount is: No qualifying children $4,334 $4,334 1 qualifying child $9,381 $9,381 2 qualifying children $14,137 $14,137 3 or more qualifying children $14,302 $14,302",
    "(3) For taxable years beginning on or after January 1, 2020, and until and including the taxable year in which the minimum wage, as defined in paragraph (1) of subdivision (b) of Section 1182.12 of the Labor Code, is set at fifteen dollars ($15) per hour, both of the following shall occur:",
    "(A) The amounts in paragraphs (1) and (2) shall be recomputed annually in the same manner as the recomputation of income tax brackets under subdivision (h) of Section 17041.",
    "(B) The phaseout percentage for each of the four categories of eligible individuals shall be recalculated by the Franchise Tax Board in such a manner that, for a taxpayer with an earned income of thirty thousand dollars ($30,000), the calculated amount of credit is equal to zero.",
    "(4) (A) For taxable years beginning after the taxable year in which the minimum wage, as defined in paragraph (1) of subdivision (b) of Section 1182.12 of the Labor Code, is set at fifteen dollars ($15) per hour, the amounts in paragraphs (1) and (2) shall be recomputed annually in the same manner as the recomputation of income tax brackets under subdivision (h) of Section 17041.",
    "(B) For taxable years beginning after the taxable year in which the minimum wage, as defined in paragraph (1) of subdivision (b) of Section 1182.12 of the Labor Code, is set at fifteen dollars ($15) per hour, the phaseout percentages for the prior taxable year, as recalculated under subparagraph (B) of paragraph (3), shall apply.",
    "(p) For each taxable year beginning on or after January 1, 2020, Section 32(m) of the Internal Revenue Code, relating to identification numbers, is modified as follows:",
    "(1) By deleting “(other than a social security number issued pursuant to clause (II) (or that portion of clause (III) that relates to clause (II)) of section 205(c)(2)(B)(i) of the Social Security Act).”",
    "(2) By substituting “federal individual taxpayer identification number or a social security number” for “social security number.”",
    "(q) An eligible individual, eligible individual’s spouse, or qualifying child using a federal individual taxpayer identification number as authorized under subdivision (p) shall:",
    "(1) Upon request of the Franchise Tax Board, provide:",
    "(A) Identifying documents acceptable for purposes of obtaining a California driver’s license or identification card as authorized by subdivisions (a), (b), and (c) of Section 12801.9 of the Vehicle Code and related regulations adopted for purposes of establishing documents acceptable to prove identity.",
    "(B) Identifying documents used to report earned income for the taxable year.",
    "(2) Upon receiving a valid social security number issued to that individual by the Social Security Administration, notify the Franchise Tax Board, in the time and manner prescribed by the Franchise Tax Board.",
    "(r) The Legislature finds and declares that, to the extent they are otherwise qualified for a credit under this section, undocumented persons are eligible for the tax credit authorized by this section within the meaning of subsection (d) of Section 1621 of Title 8 of the United States Code."]
  -- CA:17052.1@RTC17052.1.202567179
  | .sec17052_1 =>
    ["(a) (1) For each taxable year beginning on or after January 1, 2019, there shall be allowed against the “net tax,” as defined by Section 17039, a young child tax credit to a qualified taxpayer, in an amount as determined under paragraph (2).",
    "(2) (A) (i) The amount of the young child tax credit shall be equal to one thousand one hundred seventy-six dollars ($1,176), multiplied by the earned income tax credit adjustment factor for the taxable year as specified for in Section 17052.",
    "(ii) The amount of the young child tax credit specified under clause (i) shall be recomputed annually in the same manner as the recomputation of income tax brackets under subdivision (h) of Section 17041.",
    "(B) The young child tax credit allowable in any taxable year to any qualified taxpayer shall be limited to the maximum amount specified in clause (i) of subparagraph (A) as recomputed under clause (ii) of subparagraph (A).",
    "(C) (i) The young child tax credit shall be reduced by twenty dollars ($20) for each one hundred dollars ($100), or fraction thereof, by which the qualified taxpayer’s earned income, as defined in Section 17052, exceeds the “threshold amount.” For purposes of this section, the “threshold amount” shall be twenty-five thousand dollars ($25,000).",
    "(ii) (I) For each taxable year beginning on or after January 1, 2022, and before January 1, 2023, the twenty dollars ($20) in clause (i) shall be recomputed annually in the same manner as the recomputation of income tax brackets under subdivision (h) of Section 17041, except that the resulting products shall be rounded off to the nearest cent.",
    "(II) For taxable years beginning after the taxable year in which the minimum wage, as defined in paragraph (1) of subdivision (b) of Section 1182.12 of the Labor Code, is set at fifteen dollars ($15) per hour, and before January 1, 2024, the amount calculated under subclause (I) shall substitute for the twenty dollars ($20) in clause (i).",
    "(III) The Franchise Tax Board shall calculate a graduated reduction amount in such a manner that, for a qualified taxpayer with earned income of one dollar ($1) or more in excess of the maximum earned income that results in a credit amount greater than zero dollars ($0) pursuant to Section 17052, the amount of the credit under this section is equal to zero. For taxable years beginning on or after January 1, 2024, the graduated reduction amount calculated pursuant to this subclause shall be substituted for the twenty dollars ($20) in clause (i).",
    "(iii) For taxable years beginning after the taxable year in which the minimum wage, as defined in paragraph (1) of subdivision (b) of Section 1182.12 of the Labor Code, is set at fifteen dollars ($15) per hour, the “threshold amount” in this subparagraph shall be recomputed annually in the same manner as the recomputation of income tax brackets under subdivision (h) of Section 17041.",
    "(D) The young child tax credit authorized by this section shall only be operative for taxable years for which resources are authorized in the annual Budget Act for the Franchise Tax Board to oversee and audit returns associated with the credit allowed under Section 17052.",
    "(b) (1) “Qualified taxpayer” means an eligible individual who has at least one qualifying child and who satisfies either of the following:",
    "(A) Has been allowed a tax credit under Section 17052.",
    "(B) Meets all of the following requirements:",
    "(i) Would otherwise have been allowed a tax credit under Section 17052, but has earned income, as defined in Section 32(c)(2) of the Internal Revenue Code, as modified by Section 17052, of zero dollars ($0) or less.",
    "(ii) Does not have net losses in excess of thirty thousand dollars ($30,000) in the taxable year.",
    "(iii) Does not have wages, salaries, tips, and other employee compensation in excess of thirty thousand dollars ($30,000) in the taxable year.",
    "(2) For each taxable year beginning on or after January 1, 2022, the amounts specified under clauses (ii) and (iii) of subparagraph (B) shall be recomputed annually in the same manner as the recomputation of income tax brackets under subdivision (h) of Section 17041.",
    "(c) “Qualifying child” shall have the same meaning as under Section 17052, except that the child shall be younger than six years of age as of the last day of the taxable year.",
    "(d) (1) The Franchise Tax Board may prescribe rules, guidelines, procedures, or other guidance to carry out the purposes of this section. Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any rule, guideline, or procedure prescribed by the Franchise Tax Board pursuant to this section.",
    "(2) (A) The Franchise Tax Board may prescribe any regulations necessary or appropriate to carry out the purposes of this section, including any regulations to prevent improper claims from being filed or improper payments from being made with respect to net earnings from self-employment.",
    "(B) The adoption of any regulations pursuant to subparagraph (A) may be adopted as emergency regulations in accordance with the rulemaking provisions of the Administrative Procedure Act (Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code) and shall be deemed an emergency and necessary for the immediate preservation of the public peace, health and safety, or general welfare. Notwithstanding Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code, these emergency regulations shall not be subject to the review and approval of the Office of Administrative Law. The regulations shall become effective immediately upon filing with the Secretary of State, and shall remain in effect until revised or repealed by the Franchise Tax Board.",
    "(e) If the amount allowable as a credit under this section exceeds the tax liability computed under this part for the taxable year, the excess shall be credited against other amounts due, if any, and the balance, if any, shall be paid from the Tax Relief and Refund Account and refunded to the qualified taxpayer.",
    "(f) Notwithstanding any other law, amounts refunded pursuant to this section shall be treated in the same manner as the federal earned income refund for the purpose of determining eligibility to receive benefits under Division 9 (commencing with Section 10000) of the Welfare and Institutions Code or amounts of those benefits.",
    "(g) (1) In accordance with Section 41, the purpose of the Young Child Tax Credit is to reduce poverty among California’s poorest working families and young children. To measure whether the credit achieves its intended purpose, the Franchise Tax Board shall annually prepare a written report on the following:",
    "(A) The number of tax returns claiming the credit.",
    "(B) The number of qualifying children represented on tax returns claiming the credit.",
    "(C) The average credit amount on tax returns claiming the credit.",
    "(2) The Franchise Tax Board shall provide the written report to the Senate Committee on Budget and Fiscal Review, the Assembly Committee on Budget, the Senate and Assembly Committees on Appropriations, the Senate Committee on Governance and Finance, the Assembly Committee on Revenue and Taxation, and the Senate and Assembly Committees on Human Services.",
    "(h) The Legislature finds and declares that, to the extent they are otherwise qualified for a credit under this section, undocumented persons are eligible for the tax credit authorized by this section within the meaning of subsection (d) of Section 1621 of Title 8 of the United States Code.",
    "(i) The amendments made to this section by the act adding this subdivision shall apply for taxable years beginning on or after January 1, 2022, except as provided in subparagraph (C) of paragraph (2) of subdivision (a)."]
  -- CA:17052.2@RTC17052.2.20243417
  | .sec17052_2 =>
    ["(a) (1) For each taxable year beginning on or after January 1, 2022, there shall be allowed against the “net tax,” as defined by Section 17039, a foster youth tax credit to a qualified taxpayer, in an amount as determined under paragraph (2).",
    "(2) (A) The amount of the foster youth tax credit shall be equal to one thousand one hundred seventy-six dollars ($1,176), multiplied by the earned income tax credit adjustment factor for the taxable year, as specified in Section 17052.",
    "(B) For taxable years beginning on or after January 1, 2022, the amount in subparagraph (A) shall be recomputed annually in the same manner as the recomputation of income tax brackets under subdivision (h) of Section 17041.",
    "(C) (i) The foster youth tax credit shall be reduced by twenty dollars ($20) for each one hundred dollars ($100), or fraction thereof, by which the qualified taxpayer’s earned income, as defined in Section 17052, exceeds the threshold amount.",
    "(ii) (I) For taxable years beginning on or after January 1, 2022, and before January 1, 2023, the twenty dollars ($20) in clause (i) shall be recomputed in the same manner as the recomputation of income tax brackets under subdivision (h) of Section 17041, except that for purposes of this clause, subparagraph (B) of paragraph (2) of subdivision (h) of Section 17041 shall be modified by substituting “nearest cent” for “nearest one dollar ($1).”",
    "(II) For taxable years beginning after the taxable year in which the minimum wage, as defined in paragraph (1) of subdivision (b) of Section 1182.12 of the Labor Code, is set at fifteen dollars ($15) per hour, and before January 1, 2024, the amount calculated under subclause (I) shall substitute for the twenty dollars ($20) in clause (i).",
    "(III) The Franchise Tax Board shall calculate a graduated reduction amount in such a manner that, for a qualified taxpayer with earned income of one dollar ($1) or more in excess of the maximum earned income that results in a credit amount greater than zero dollars ($0) pursuant to Section 17052, the amount of the credit under this section is equal to zero. For taxable years beginning on or after January 1, 2024, the graduated reduction amount calculated pursuant to this subclause shall be substituted for the twenty dollars ($20) in clause (i).",
    "(iii) For taxable years beginning after the taxable year in which the minimum wage, as defined in paragraph (1) of subdivision (b) of Section 1182.12 of the Labor Code, is set at fifteen dollars ($15) per hour, the threshold amount shall be recomputed annually in the same manner as the recomputation of income tax brackets under subdivision (h) of Section 17041.",
    "(b) The foster youth tax credit authorized by this section shall only be operative for taxable years for which resources are authorized in the annual Budget Act for the Franchise Tax Board to oversee and audit returns associated with the earned income tax credit allowed under Section 17052.",
    "(c) For purposes of this section, the following definitions shall apply:",
    "(1) “Qualified taxpayer,” means an individual who satisfies all of the following:",
    "(A) Has been allowed a tax credit under Section 17052 for the taxable year.",
    "(B) Is 18 to 25 years of age, inclusive, as of the last day of the taxable year.",
    "(C) Was in foster care while 13 years of age or older in an AFDC-FC placement, as described in Section 11402 of the Welfare and Institutions Code, including a tribally approved home, as defined in subdivision (r) of Section 224.1 of the Welfare and Institutions Code, or Approved Relative Caregiver Funding Program eligible placement, as described in Article 6 (commencing with Section 11450) of Chapter 2 of Part 3 of Division 9 of the Welfare and Institutions Code, by a Title IV-E agency, pursuant to a voluntary placement agreement or a juvenile court order.",
    "(2) “Threshold amount” shall be twenty-five thousand dollars ($25,000).",
    "(3) “Title IV-E agency” means either of the following:",
    "(A) A county child welfare agency or probation department that administers foster care placements under Title IV-E of the federal Social Security Act (Part E (commencing with Section 670) of Subchapter IV of Chapter 7 of Title 42 of the United States Code).",
    "(B) An Indian tribe, tribal organization, or tribal consortium located in California or with lands that extend into the state that has an agreement with the State Department of Social Services pursuant to Section 10553.1 of the Welfare and Institutions Code to administer foster care placement under Title IV-E of the federal Social Security Act (Part E (commencing with Section 670) of Subchapter IV of Chapter 7 of Title 42 of the United States Code).",
    "(d) (1) As provided for in Section 10850.8 of the Welfare and Institutions Code, and subject to federal approvals or waivers, the State Department of Social Services shall provide to the Franchise Tax Board the data regarding a qualified taxpayer placed by a Title IV-E agency that may be necessary to verify that an individual qualifies for the foster youth tax credit. The data provided shall remain confidential and shall be used only for purposes directly connected with the foster youth tax credit.",
    "(2) In the event federal approval or waivers pursuant to paragraph (1) are not provided, the Franchise Tax Board and the State Department of Social Services shall explore alternative methods to verify foster care status for individuals described in paragraph (1) of subdivision (c) in a manner consistent with state and federal law.",
    "(3) The State Department of Social Services shall seek all appropriate federal waivers or approvals for the implementation of this subdivision as necessary. This subdivision shall be implemented only if necessary federal waivers or approvals are granted.",
    "(e) (1) The Franchise Tax Board may prescribe rules, guidelines, procedures, or other guidance to carry out the purposes of this section.",
    "(2) The Franchise Tax Board may prescribe any regulations necessary or appropriate to carry out the purposes of this section, including any regulations to prevent improper claims from being filed or improper payments from being made with respect to net earnings from self-employment.",
    "(3) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any regulation, guideline, or procedure prescribed by the Franchise Tax Board pursuant to this section.",
    "(f) If the amount allowable as a credit under this section exceeds the tax liability computed under this part for the taxable year, the excess shall be credited against other amounts due, if any, and the balance, if any, shall be paid from the Tax Relief and Refund Account and refunded to the qualified taxpayer.",
    "(g) Notwithstanding any other law, amounts refunded pursuant to this section shall be treated in the same manner as the federal earned income refund for the purpose of determining eligibility to receive benefits under Division 9 (commencing with Section 10000) of the Welfare and Institutions Code or amounts of those benefits.",
    "(h) Notwithstanding any other law, the payment authorized pursuant to this section shall not be taken into account as income, and shall not be taken into account as resources for a period of 12 months from receipt, for purposes of determining the eligibility of such individual, or any other individual, for benefits or assistance or the amount or extent of benefits or assistance under any state or local program not covered in subdivision (g). With respect to a state or local program, this subdivision shall only be implemented to the extent that it does not conflict with federal law relating to that program, and that any required federal approval or waiver is first obtained for that program.",
    "(i) The Legislature finds and declares that, to the extent they are otherwise qualified for a credit under this section, undocumented persons are eligible for the tax credit authorized by this section within the meaning of subsection (d) of Section 1621 of Title 8 of the United States Code.",
    "(j) (1) In accordance with Section 41, the purpose of the Foster Care Tax Credit is to reduce poverty among California’s young adults who have been in the foster care program. To measure whether the credit achieves its intended purpose, the Franchise Tax Board shall annually prepare a written report on the following:",
    "(A) The number of tax returns claiming the credit.",
    "(B) The average credit amount on tax returns claiming the credit.",
    "(2) The Franchise Tax Board shall provide the written report, in compliance with Section 9795 of the Government Code, to the Senate Committee on Budget and Fiscal Review, the Assembly Committee on Budget, the Senate and Assembly Committees on Appropriations, the Senate Committee on Governance and Finance, the Assembly Committee on Revenue and Taxation, and the Senate and Assembly Committees on Human Services.",
    "(3) The disclosure provisions of this subdivision shall be treated as an exception to Section 19542 under Article 2 (commencing with 19542) of Chapter 7 of Part 10.2."]
  -- CA:17039@RTC17039.202511963
  | .sec17039 =>
    ["(a) Notwithstanding any provision in this part to the contrary, for the purposes of computing tax credits, the term “net tax” means the tax imposed under either Section 17041 or 17048 plus the tax imposed under Section 17504 (relating to lump-sum distributions) less the credits allowed by Section 17054 (relating to personal exemption credits) and any amount imposed under paragraph (1) of subdivision (d) and paragraph (1) of subdivision (e) of Section 17560. Notwithstanding the preceding sentence, the “net tax” shall not be less than the tax imposed under Section 17504 (relating to the separate tax on lump-sum distributions), if any. Credits shall be allowed against “net tax” in the following order:",
    "(1) Credits that do not contain carryover or refundable provisions, except those described in paragraphs (4) and (5).",
    "(2) Credits that contain carryover provisions but do not contain refundable provisions, except for those that are allowed to reduce “net tax” below the tentative minimum tax, as defined by Section 17062.",
    "(3) Credits that contain both carryover and refundable provisions, except the credit described in paragraph (9).",
    "(4) The minimum tax credit allowed by Section 17063 (relating to the alternative minimum tax).",
    "(5) (A) For taxable years beginning on or after January 1, 2002, and before January 1, 2022, credits that are allowed to reduce “net tax” below the tentative minimum tax, as defined by Section 17062.",
    "(B) For taxable years beginning on or after January 1, 2022, credits that are allowed to reduce “net tax” below the tentative minimum tax, as defined by Section 17062, except the credit described in paragraph (7) and the credit described in paragraph (9).",
    "(6) Credits for taxes paid to other states allowed by Chapter 12 (commencing with Section 18001).",
    "(7) For taxable years beginning on or after January 1, 2022, the credit allowed by Section 17052.10 (relating to the elective tax under the Small Business Relief Act).",
    "(8) For taxable years beginning on or after January 1, 2026, the credit allowed by Section 17052.11 (relating to the elective tax under the Small Business Relief Act).",
    "(9) Credits that contain refundable provisions but do not contain carryover provisions.",
    "(10) For taxable years beginning on or after January 1, 2025, the credit allowed by Section 17053.98.1.",
    "(11) For taxable years beginning on or after January 1, 2027, the credit allowed by Section 17039.5.",
    "(12) The credits provided by Sections 17061 (relating to refunds pursuant to the Unemployment Insurance Code) and 19002 (relating to tax withholding).",
    "(b) The order within each paragraph of subdivision (a) shall be determined by the Franchise Tax Board.",
    "(c) (1) Notwithstanding any other provision of this part, no tax credit shall reduce the tax imposed under Section 17041 or 17048 plus the tax imposed under Section 17504 (relating to the separate tax on lump-sum distributions) below the tentative minimum tax, as defined by Section 17062, except the following credits:",
    "(A) The credit allowed by former Section 17052.2 (relating to teacher retention tax credit, repealed on August 24, 2007).",
    "(B) The credit allowed by former Section 17052.4 (relating to solar energy, repealed on December 1, 1989).",
    "(C) The credit allowed by former Section 17052.5 (relating to solar energy, repealed on January 1, 1987).",
    "(D) The credit allowed by former Section 17052.5 (relating to solar energy, repealed on December 1, 1994).",
    "(E) The credit allowed by Section 17052.12 (relating to research expenses).",
    "(F) The credit allowed by former Section 17052.13 (relating to sales and use tax credit, repealed on January 1, 1997).",
    "(G) The credit allowed by former Section 17052.15 (relating to Los Angeles Revitalization Zone sales tax credit, repealed on December 1, 1998).",
    "(H) The credit allowed by Section 17052.25 (relating to the adoption costs credit).",
    "(I) The credit allowed by Section 17053.5 (relating to the renter’s credit).",
    "(J) The credit allowed by former Section 17053.8 (relating to enterprise zone hiring credit, repealed on October 3, 1997).",
    "(K) The credit allowed by former Section 17053.10 (relating to Los Angeles Revitalization Zone hiring credit, repealed on December 1, 1998).",
    "(L) The credit allowed by former Section 17053.11 (relating to program area hiring credit, repealed on January 1, 1997).",
    "(M) For each taxable year beginning on or after January 1, 1994, the credit allowed by former Section 17053.17 (relating to Los Angeles Revitalization Zone hiring credit, repealed on December 1, 1998).",
    "(N) The credit allowed by former Section 17053.33 (relating to targeted tax area sales or use tax credit, repealed on December 1, 2015).",
    "(O) The credit allowed by former Section 17053.34 (relating to targeted tax area hiring credit, repealed on December 1, 2019).",
    "(P) The credit allowed by former Section 17053.49 (relating to qualified property, repealed on January 1, 2004).",
    "(Q) The credit allowed by former Section 17053.70 (relating to enterprise zone sales or use tax credit, repealed on December 1, 2015).",
    "(R) The credit allowed by former Section 17053.74 (relating to enterprise zone hiring credit, repealed on December 1, 2019).",
    "(S) The credit allowed by Section 17054 (relating to credits for personal exemption).",
    "(T) The credit allowed by Section 17054.5 (relating to the credits for a qualified joint custody head of household and a qualified taxpayer with a dependent parent).",
    "(U) The credit allowed by Section 17054.7 (relating to the credit for a senior head of household).",
    "(V) The credit allowed by former Section 17057 (relating to clinical testing expenses, repealed on December 1, 1993).",
    "(W) The credit allowed by Section 17058 (relating to low-income housing).",
    "(X) For taxable years beginning on or after January 1, 2014, the credit allowed by Section 17059.2 (relating to GO-Biz California Competes Credit).",
    "(Y) The credit allowed by Section 17061 (relating to refunds pursuant to the Unemployment Insurance Code).",
    "(Z) Credits for taxes paid to other states allowed by Chapter 12 (commencing with Section 18001).",
    "(AA) The credit allowed by Section 19002 (relating to tax withholding).",
    "(AB) For taxable years beginning on or after January 1, 2014, the credit allowed by former Section 17053.86 (relating to the College Access Tax Credit Fund, repealed on December 1, 2017).",
    "(AC) For taxable years beginning on or after January 1, 2017, the credit allowed by Section 17053.87 (relating to the College Access Tax Credit Fund).",
    "(AD) For taxable years beginning on or after January 1, 2021, the credit allowed by Section 17052.10 (relating to the elective tax under the Small Business Relief Act).",
    "(AE) For taxable years beginning on or after January 1, 2020, the credit allowed by Section 17053.98 (relating to the California Motion Picture and Television Production Credit).",
    "(AF) For taxable years beginning on or after January 1, 2025, the credit allowed by Section 17053.98.1 (relating to the California Motion Picture and Television Production Credit).",
    "(AG) For taxable years beginning on or after January 1, 2027, the credit allowed by Section 17039.5.",
    "(AH) For taxable years beginning on or after January 1, 2026, the credit allowed by Section 17052.11 (relating to the elective tax under the Small Business Relief Act).",
    "(AI) For taxable years beginning on or after January 1, 2026, and before January 1, 2036, the credit allowed by Section 17053.40 (relating to eligible transmission projects).",
    "(2) Any credit that is partially or totally denied under paragraph (1) shall be allowed to be carried over and applied to the net tax in succeeding taxable years, if the provisions relating to that credit include a provision to allow a carryover when that credit exceeds the net tax.",
    "(d) Unless otherwise provided, any remaining carryover of a credit allowed by a section that has been repealed or made inoperative shall continue to be allowed to be carried over under the provisions of that section as it read immediately before being repealed or becoming inoperative.",
    "(e) (1) Unless otherwise provided, if two or more taxpayers (other than spouses) share in costs that would be eligible for a tax credit allowed under this part, each taxpayer shall be eligible to receive the tax credit in proportion to the taxpayer’s respective share of the costs paid or incurred.",
    "(2) In the case of a partnership, the credit shall be allocated among the partners pursuant to a written partnership agreement in accordance with Section 704 of the Internal Revenue Code, relating to partner’s distributive share.",
    "(3) In the case of spouses who file separate returns, the credit may be taken by either or equally divided between them.",
    "(f) Unless otherwise provided, in the case of a partnership, any credit allowed by this part shall be computed at the partnership level, and any limitation on the expenses qualifying for the credit or limitation upon the amount of the credit shall be applied to the partnership and to each partner.",
    "(g) (1) With respect to any taxpayer that directly or indirectly owns an interest in a business entity that is disregarded for tax purposes pursuant to Section 23038 and any regulations thereunder, the amount of any credit or credit carryforward allowable for any taxable year attributable to the disregarded business entity shall be limited in accordance with paragraphs (2) and (3).",
    "(2) The amount of any credit otherwise allowed under this part, including any credit carryover from prior years, that may be applied to reduce the taxpayer’s “net tax,” as defined in subdivision (a), for the taxable year shall be limited to an amount equal to the excess of the taxpayer’s regular tax (as defined in Section 17062), determined by including income attributable to the disregarded business entity that generated the credit or credit carryover, over the taxpayer’s regular tax (as defined in Section 17062), determined by excluding the income attributable to that disregarded business entity. A credit shall not be allowed if the taxpayer’s regular tax (as defined in Section 17062), determined by including the income attributable to the disregarded business entity, is less than the taxpayer’s regular tax (as defined in Section 17062), determined by excluding the income attributable to the disregarded business entity.",
    "(3) If the amount of a credit allowed pursuant to the section establishing the credit exceeds the amount allowable under this subdivision in any taxable year, the excess amount may be carried over to subsequent taxable years pursuant to subdivisions (c) and (d).",
    "(h) (1) Unless otherwise specifically provided, in the case of a taxpayer that is a partner or shareholder of an eligible pass-thru entity described in paragraph (2), any credit passed through to the taxpayer in the taxpayer’s first taxable year beginning on or after the date the credit is no longer operative may be claimed by the taxpayer in that taxable year, notwithstanding the repeal of the statute authorizing the credit before the close of that taxable year.",
    "(2) For purposes of this subdivision, “eligible pass-thru entity” means any partnership or “S” corporation that files its return on a fiscal year basis pursuant to Section 18566, and that is entitled to a credit pursuant to this part for the taxable year that begins during the last year the credit is operative.",
    "(3) This subdivision applies to credits that become inoperative on or after January 1, 2002.",
    "(i) The amendments made to this section by Chapter 3 of the Statutes of 2022 shall apply as follows:",
    "(1) The amendments to subdivisions (a), (e), and (h) shall be operative for taxable years beginning on or after January 1, 2022.",
    "(2) The amendments to subdivision (c) shall be operative for taxable years beginning on or after January 1, 2021.",
    "(j) The amendments made to this section by Chapter 56 of the Statutes of 2023 shall apply as follows:",
    "(1) The amendments to paragraphs (3), (5), and (9) of subdivision (a) shall be operative for taxable years beginning on or after January 1, 2025.",
    "(2) The amendments to subparagraph (AE) of paragraph (1) of subdivision (c) shall be operative for taxable years beginning on or after January 1, 2020.",
    "(3) The amendments to subparagraph (AF) of paragraph (1) of subdivision (c) shall be operative for taxable years beginning on or after January 1, 2025."]
  -- CA:17039.2@RTC17039.2.2009172
  | .sec17039_2 =>
    ["(a) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, for each taxable year beginning on or after January 1, 2008, and before January 1, 2010, the total of all business credits otherwise allowable under any credit under any provision of Chapter 2 (commencing with Section 17041), including the carryover of any business credit under a former provision of that chapter, for the taxable year shall not reduce the “net tax” (as defined in Section 17039) below the applicable amount.",
    "(b) For purposes of this section, “business credit” means a credit allowable under any provision of Chapter 2 (commencing with Section 17041) other than the following credits:",
    "(1) The credit allowed by Section 17052.6 (relating to credit for household and dependent care).",
    "(2) The credit allowed by Section 17052.25 (relating to credit for adoption costs).",
    "(3) The credit allowed by Section 17053.5 (relating to renter’s tax credit).",
    "(4) The credit allowed by Section 17053.80 (relating to full time employment hiring credit).",
    "(5) The credit allowed by Section 17054 (relating to credit for personal exemption).",
    "(6) The credit allowed by Section 17054.5 (relating to credit for qualified joint custody head of household and a qualified taxpayer with a dependent parent).",
    "(7) The credit allowed by Section 17054.7 (relating to credit for senior head of household).",
    "(8) The credit allowed by Section 17061 (relating to refunds pursuant to the Unemployment Insurance Code).",
    "(c) For purposes of this section, the “applicable amount” shall be equal to 50 percent of the “net tax” (as defined in Section 17039) before application of any credits.",
    "(d) The amount of any credit otherwise allowable for the taxable year under Section 17039 that is not allowed due to application of this section shall remain a credit carryover amount under this part.",
    "(e) The carryover period for any credit that is not allowed due to the application of this section shall be increased by the number of taxable years the credit (or any portion thereof) was not allowed.",
    "(f) Notwithstanding anything to the contrary in this part or Part 10.2 (commencing with Section 18401) the credits listed in subdivision (b) shall be required to be applied before any business credits, as limited by subdivision (a), are applied.",
    "(g) The provisions of this section shall not apply to a taxpayer with net business income of less than five hundred thousand dollars ($500,000) for the taxable year. For purposes of this subdivision, business income means:",
    "(1) Income from a trade or business, whether conducted by the taxpayer or by a pasthrough entity owned directly or indirectly by the taxpayer. For purposes of this paragraph, the term “passthrough entity” means a partnership or an “S” corporation.",
    "(2) Income from rental activity.",
    "(3) Income attributable to a farming business."]
  -- CA:17052.10@RTC17052.10.2025177
  | .sec17052_10 =>
    ["(a) For taxable years beginning on or after January 1, 2021, and before January 1, 2026, there shall be allowed to a qualified taxpayer a credit against the “net tax,” as defined in Section 17039, in an amount equal to the qualified amount.",
    "(b) For purposes of this section:",
    "(1) “Electing qualified entity” means a qualified entity, as defined by Section 19902, that has elected to pay the elective tax under Part 10.4 (commencing with Section 19900).",
    "(2) “Qualified amount” means an amount equal to 9.3 percent of the sum of the qualified taxpayer’s guaranteed payments as defined by Section 707(c) of the Internal Revenue Code, relating to guaranteed payments, and the qualified taxpayer’s pro rata share or distributive share, as applicable, of income, as determined under this part and Part 11 (commencing with Section 23001), subject to tax under this part included in qualified net income, as defined in Section 19900, subject to the election made by an electing qualified entity under Part 10.4 (commencing with Section 19900).",
    "(3) “Qualified taxpayer” means:",
    "(A) A taxpayer, as defined in Section 17004, excluding partnerships, that is a partner, shareholder, or member of an electing qualified entity that consented to have the sum of their guaranteed payments and pro rata share or distributive share of income, as determined under this part and Part 11 (commencing with Section 23001), subject to tax under this part included in the qualified net income, as defined in Section 19900, of the electing qualified entity.",
    "(B) “Qualified taxpayer” does not include a business entity that is disregarded for federal tax purposes, as described in Section 23038, or its partners or members.",
    "(C) Subparagraph (B) shall not apply to a limited liability company that is disregarded for federal tax purposes, as described in Section 23038, and meets both of the following:",
    "(i) Is owned by a taxpayer, as defined in Section 17004, excluding partnerships, that consented to have the sum of their guaranteed payments and pro rata share or distributive share of income, as determined under this part and Part 11 (commencing with Section 23001), subject to tax under this part included in the qualified net income, as defined in Section 19900, of the electing qualified entity.",
    "(ii) Is a partner, shareholder, or member of an electing qualified entity.",
    "(c) In the case where the credit allowed by this section exceeds the “net tax,” the excess may be carried over to reduce the “net tax” in the following taxable year, and succeeding four years, if necessary, until the credit is exhausted.",
    "(d) Notwithstanding subdivision (a), a qualified taxpayer that is a partner, shareholder, or member of an electing qualified entity that makes the election under Section 19900 for their taxable year beginning on or after January 1, 2025, and before January 1, 2026, and files its return on a fiscal year basis pursuant to Section 18566, shall be allowed the credit pursuant to this section in the qualified taxpayer’s taxable year beginning on or after January 1, 2026, and before January 1, 2027.",
    "(e) (1) Any disallowance of a credit under this section due to any of the following conditions shall be treated as a mathematical error appearing on the return:",
    "(A) Timely payment was not made under subdivision (b) of Section 19904.",
    "(B) Payments made for the taxable year exceed the elective tax computed under Part 10.4 (commencing with Section 19900).",
    "(C) No election was made or allowed under Part 10.4 (commencing with Section 19900).",
    "(2) Any amount of tax resulting from such disallowance may be assessed by the Franchise Tax Board in the same manner as provided by Section 19051.",
    "(f) (1) For each taxable year the credit is allowed, for purposes of Sections 18001 and 18002, “‘net tax’ (as defined by Section 17039) payable under this part” shall be increased by the amount of credit under this section that reduced the “net tax,” as defined in Section 17039, in that taxable year.",
    "(2) This subdivision shall apply for taxable years beginning on or after January 1, 2022, and before January 1, 2027.",
    "(3) Section 41 shall not apply to the expansion of existing tax expenditures resulting from application of this subdivision.",
    "(g) (1) The Franchise Tax Board may adopt regulations that are necessary or appropriate to implement this section.",
    "(2) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any regulation, rule, guideline, or procedure prescribed by the Franchise Tax Board pursuant to this section.",
    "(h) For the purposes of complying with Section 41, the Legislature finds and declares that the goal of this tax credit is to provide tax relief to small businesses facing unprecedented economic hurdles due to COVID-19.",
    "(i) The amendments made to this section by Chapter 3 of the Statutes of 2022 shall apply for taxable years beginning on or after January 1, 2021, and before January 1, 2027.",
    "(j) The amendments made to this section by the act adding this subdivision shall apply for taxable years beginning on or after January 1, 2026, and before January 1, 2027.",
    "(k) This section shall remain in effect only until December 1, 2027, and as of that date is repealed."]
  -- CA:17052.11@RTC17052.11.2025178
  | .sec17052_11 =>
    ["(a) For taxable years beginning on or after January 1, 2026, and before January 1, 2031, there shall be allowed to a qualified taxpayer a credit against the “net tax,” as defined in Section 17039, in an amount equal to the qualified amount.",
    "(b) For purposes of this section:",
    "(1) “Electing qualified entity” means a qualified entity, as defined by Section 19912, that has elected to pay the elective tax under Part 10.4.1 (commencing with Section 19910).",
    "(2) (A) “Qualified amount” means an amount equal to 9.3 percent of the sum of the qualified taxpayer’s guaranteed payments as defined by Section 707(c) of the Internal Revenue Code, relating to guaranteed payments, and the qualified taxpayer’s pro rata share or distributive share, as applicable, of income, as determined under this part and Part 11 (commencing with Section 23001), subject to tax under this part included in qualified net income, as defined in Section 19910, subject to the election made by an electing qualified entity under Part 10.4.1 (commencing with Section 19910).",
    "(B) In the case of a qualified taxpayer who is a partner, shareholder, or member of an electing qualified entity that does not make the payment required by paragraph (1) of subdivision (a) of Section 19914, or makes a payment that is less than the amount due pursuant to paragraph (1) of subdivision (a) of Section 19914, “qualified amount” means an amount equal to the amount described in subparagraph (A), reduced by an amount equal to 12.5 percent of the qualified taxpayer’s pro rata share of the amount due but not paid under paragraph (1) of subdivision (a) of Section 19914.",
    "(3) “Qualified taxpayer” means:",
    "(A) A taxpayer, as defined in Section 17004, excluding partnerships, that is a partner, shareholder, or member of an electing qualified entity that consented to have the sum of their guaranteed payments and pro rata share or distributive share of income, as determined under this part and Part 11 (commencing with Section 23001), subject to tax under this part included in the qualified net income, as defined in Section 19910, of the electing qualified entity.",
    "(B) “Qualified taxpayer” does not include a business entity that is disregarded for federal tax purposes, as described in Section 23038, or its partners or members.",
    "(C) Subparagraph (B) shall not apply to a limited liability company that is disregarded for federal tax purposes, as described in Section 23038, and meets both of the following:",
    "(i) Is owned by a taxpayer, as defined in Section 17004, excluding partnerships, that consented to have the sum of their guaranteed payments and pro rata share or distributive share of income, as determined under this part and Part 11 (commencing with Section 23001), subject to tax under this part included in the qualified net income, as defined in Section 19910, of the electing qualified entity.",
    "(ii) Is a partner, shareholder, or member of an electing qualified entity.",
    "(c) In the case where the credit allowed by this section exceeds the “net tax,” the excess may be carried over to reduce the “net tax” in the following taxable year, and succeeding four years, if necessary, until the credit is exhausted.",
    "(d) Notwithstanding subdivision (a), a qualified taxpayer that is a partner, shareholder, or member of an electing qualified entity that makes the election under Section 19910 for their taxable year beginning on or after January 1, 2030, and before January 1, 2031, and files its return on a fiscal year basis pursuant to Section 18566, shall be allowed the credit pursuant to this section in the qualified taxpayer’s taxable year beginning on or after January 1, 2031, and before January 1, 2032.",
    "(e) (1) Any disallowance of a credit under this section due to any of the following conditions shall be treated as a mathematical error appearing on the return:",
    "(A) Timely payment was not made under subdivision (b) of Section 19914.",
    "(B) Payments made for the taxable year exceed the elective tax computed under Part 10.4.1 (commencing with Section 19910).",
    "(C) No election was made or allowed under Part 10.4.1 (commencing with Section 19910).",
    "(D) The amount of the credit claimed exceeds the credit amount determined pursuant to subparagraph (B) of paragraph (2) of subdivision (b).",
    "(2) Any amount of tax resulting from such disallowance may be assessed by the Franchise Tax Board in the same manner as provided by Section 19051.",
    "(f) For each taxable year the credit is allowed, for purposes of Sections 18001 and 18002, “‘net tax’ (as defined by Section 17039) payable under this part” shall be increased by the amount of credit under this section that reduced the “net tax,” as defined in Section 17039, in that taxable year.",
    "(g) (1) The Franchise Tax Board may adopt regulations that are necessary or appropriate to implement this section.",
    "(2) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any regulation, rule, guideline, or procedure prescribed by the Franchise Tax Board pursuant to this section.",
    "(h) This section shall only become operative if the operation of Section 164(b)(6) of the Internal Revenue Code, relating to the limitation on individual deductions for taxable years 2018 through 2025, is extended.",
    "(i) This section shall remain in effect only until December 1, 2032, and as of that date is repealed."]
  -- CA:17053.5@RTC17053.5.20252265
  | .sec17053_5 =>
    ["(a) (1) For a qualified renter, there shall be allowed a credit against the renter’s “net tax,” as defined in Section 17039. The amount of the credit shall be as follows:",
    "(A) For spouses filing joint returns, heads of household, and surviving spouses, as defined in Section 17046, if adjusted gross income is fifty thousand dollars ($50,000) or less, the credit shall be equal to:",
    "(i) For taxable years beginning before January 1, 2026, one hundred twenty dollars ($120).",
    "(ii) Except as otherwise provided in subdivision (k), for taxable years beginning on or after January 1, 2026:",
    "(I) Two hundred fifty dollars ($250) if the qualified renter has no dependents, as defined in Section 17056.",
    "(II) Five hundred dollars ($500) if the qualified renter has one or more dependents, as defined in Section 17056.",
    "(B) For other individuals, if adjusted gross income is twenty-five thousand dollars ($25,000) or less, the credit shall be equal to:",
    "(i) For taxable years beginning before January 1, 2026, sixty dollars ($60).",
    "(ii) Except as otherwise provided in subdivision (k), for taxable years beginning on or after January 1, 2026:",
    "(I) Two hundred fifty dollars ($250) if the qualified renter has no dependents, as defined in Section 17056.",
    "(II) Five hundred dollars ($500) if the qualified renter has one or more dependents, as defined in Section 17056.",
    "(2) Except as provided in subdivision (b), spouses shall receive only one credit under this section. If the spouses file separate returns, the credit may be taken by either or equally divided between them, except as follows:",
    "(A) If one spouse was a resident for the entire taxable year and the other spouse was a nonresident for part or all of the taxable year, the resident spouse shall be allowed one-half the credit allowed to married persons and the nonresident spouse shall be permitted one-half the credit allowed to married persons, prorated as provided in subdivision (e).",
    "(B) If both spouses were nonresidents for part of the taxable year, the credit allowed to married persons shall be divided equally between them subject to the proration provided in subdivision (e).",
    "(b) For spouses, if each spouse maintained a separate place of residence and resided in this state during the entire taxable year, each spouse will be allowed one-half the full credit allowed to married persons provided in subdivision (a).",
    "(c) For purposes of this section, a “qualified renter” means an individual who satisfies both of the following:",
    "(1) Was a resident of this state, as defined in Section 17014.",
    "(2) Rented and occupied premises in this state that constituted the individual’s principal place of residence during at least 50 percent of the taxable year.",
    "(d) “Qualified renter” does not include any of the following:",
    "(1) An individual who for more than 50 percent of the taxable year rented and occupied premises that were exempt from property taxes, except that an individual, otherwise qualified, is deemed a qualified renter if the individual or the individual’s landlord pays possessory interest taxes, or the owner of those premises makes payments in lieu of property taxes that are substantially equivalent to property taxes paid on properties of comparable market value.",
    "(2) An individual whose principal place of residence for more than 50 percent of the taxable year is with another person who claimed that individual as a dependent for income tax purposes.",
    "(3) An individual who has been granted or whose spouse has been granted the homeowners’ property tax exemption during the taxable year. This paragraph does not apply to an individual whose spouse has been granted the homeowners’ property tax exemption if each spouse maintained a separate residence for the entire taxable year.",
    "(e) An otherwise qualified renter who is a nonresident for any portion of the taxable year shall claim the credits set forth in subdivision (a) at the rate of one-twelfth of those credits for each full month that individual resided within this state during the taxable year.",
    "(f) A person claiming the credit provided in this section shall, as part of that claim, and under penalty of perjury, furnish that information as the Franchise Tax Board prescribes on a form supplied by the board.",
    "(g) The credit provided in this section shall be claimed on returns in the form as the Franchise Tax Board may from time to time prescribe.",
    "(h) For purposes of this section, “premises” means a house or a dwelling unit used to provide living accommodations in a building or structure and the land incidental thereto, but does not include land only, unless the dwelling unit is a mobilehome. The credit is not allowed for any taxable year for the rental of land upon which a mobilehome is located if the mobilehome has been granted a homeowners’ exemption under Section 218 in that year.",
    "(i) This section shall become operative on January 1, 1998, and applies to any taxable year beginning on or after January 1, 1998.",
    "(j) For each taxable year beginning on or after January 1, 1999, the Franchise Tax Board shall recompute the adjusted gross income amounts set forth in subdivision (a). The computation shall be made as follows:",
    "(1) The Department of Industrial Relations shall transmit annually to the Franchise Tax Board the percentage change in the California Consumer Price Index for all items from June of the prior calendar year to June of the current year, no later than August 1 of the current calendar year.",
    "(2) The Franchise Tax Board shall compute an inflation adjustment factor by adding 100 percent to the portion of the percentage change figure that is furnished pursuant to paragraph (1) and dividing the result by 100.",
    "(3) The Franchise Tax Board shall multiply the adjusted gross income amount in subparagraph (B) of paragraph (1) of subdivision (a) for the preceding taxable year by the inflation adjustment factor determined in paragraph (2), and round off the resulting products to the nearest one dollar ($1).",
    "(4) In computing the adjusted gross income amounts pursuant to this subdivision, the adjusted gross income amounts provided in subparagraph (A) of paragraph (1) of subdivision (a) shall be twice the amount provided in subparagraph (B) of paragraph (1) of subdivision (a).",
    "(k) (1) Unless otherwise specified annually in any bill providing for appropriations related to the Budget Act, for taxable years beginning on or after January 1, 2026, the amount of credit under clause (ii) of subparagraph (A) of, and clause (ii) of subparagraph (B) of, paragraph (1) of subdivision (a) shall be zero dollars ($0).",
    "(2) For any taxable year for which the amount of the credit under clause (ii) of subparagraph (A) of, or clause (ii) of subparagraph (B), as applicable, of, paragraph (1) of subdivision (a) is zero dollars ($0) pursuant to paragraph (1), the credit amounts set forth in clause (i) of subparagraph (A) of, or clause (i) of subparagraph (B), as applicable, of, paragraph (1) of subdivision (a) shall be the credit amounts for a qualified renter for the taxable year.",
    "(l) For the purposes of complying with Section 41, the Legislature finds and declares as follows:",
    "(1) The specific goals, purposes, and objectives of this bill are as follows:",
    "(A) To address the housing affordability crisis in California, as millions of Californians, who are disproportionately lower income and people of color, are making difficult decisions about paying for housing at the expense of other costs like food, health care, or childcare, as one in three households do not earn enough money to meet their basic needs.",
    "(B) To compensate low- and middle-income renters who are rent burdened by the increasing rates of rent throughout the State of California.",
    "(C) To restructure the credit to reflect the disproportionate burden of high rents on single-parent families.",
    "(D) To stimulate consumer spending and economic growth by providing more disposable income to reinvest in the economy.",
    "(2) To measure whether the credit achieves its intended purpose, for those taxable years for which the amount of credit under clause (ii) of subparagraph (A) of, or clause (ii) of subparagraph (B) of, paragraph (1) of subdivision (a) is not zero dollars ($0), the Franchise Tax Board shall prepare a written report on both of the following:",
    "(A) The number of taxpayers claiming the credit.",
    "(B) The average credit amount on tax returns claiming the credit.",
    "(3) The Franchise Tax Board shall provide the written report prepared pursuant to paragraph (2) to the Senate Committee on Budget and Fiscal Review, the Assembly Committee on Budget, the Assembly and Senate Committees on Appropriations, the Senate Committee on Revenue and Taxation, and the Assembly Committee on Revenue and Taxation. The report shall be submitted in compliance with Section 9795 of the Government Code. The report shall be due July 1 two years following any taxable year that the credit under paragraph (1) of subdivision (k) is not equal to zero dollars ($0)."]
  -- CA:17131.1@RTC17131.1.20027012
  | .sec17131_1 =>
    ["(a) Gross income does not include any excludable restitution payments received by an eligible individual (or the individual’s heirs or estate) and any excludable interest.",
    "(b) For purposes of this section:",
    "(1) The basis of any property received by an eligible individual (or the individual’s heirs or estate) as part of an excludable restitution payment shall be the fair market value of that property as of the time of the receipt.",
    "(2) “Eligible individual” means a person who was persecuted on the basis of race, religion, physical or mental disability, or sexual orientation by Nazi Germany, any other Axis regime, or any other Nazi-controlled or Nazi-allied country.",
    "(3) “Excludable restitution payment” means any payment or distribution to an individual (or the individual’s heirs or estate) that is any of the following:",
    "(A) Is payable by reason of the individual’s status as an eligible individual, including any amount payable by any foreign country, the United States of America, or any other foreign or domestic entity, or a fund established by any such country or entity, any amount payable as a result of a final resolution of a legal action, and any amount payable under a law providing for payments or restitution of property.",
    "(B) Constitutes the direct or indirect return of, or compensation or reparation for, assets stolen or hidden from, or otherwise lost to, the individual before, during, or immediately after World War II by reason of the individual’s status as an eligible individual, including any proceeds of insurance under policies issued on eligible individuals by European insurance companies immediately before and during World War II.",
    "(C) Consists of interest which is payable as part of any payment or distribution described in subparagraph (A) or (B).",
    "(4) “Excludable interest” means any interest earned by any of the following:",
    "(A) Escrow accounts or settlement funds established pursuant to the settlement of the action entitled “In re: Holocaust Victim Assets Litigation,” (E.D.N.Y.) C.A. No. 96-4849.",
    "(B) Funds to benefit eligible individuals or their heirs created by the International Commission on Holocaust Insurance Claims as a result of the Agreement between the Government of the United States of America and the Government of the Federal Republic of Germany concerning the Foundation “Remembrance, Responsibility, and Future,” dated July 17, 2000.",
    "(C) Similar funds subject to the administration of the United States courts created to provide excludable restitution payments to eligible individuals (or eligible individuals’ heirs or estates).",
    "(c) (1) This section shall apply to any amount received on or after January 1, 2000.",
    "(2) Nothing in this section shall be construed to create any inference with respect to the proper tax treatment of any amount received before January 1, 2000."]
  -- CA:17131.2@RTC17131.2.20044022
  | .sec17131_2 =>
    ["(a) Gross income does not include any excludable settlement payments received by an eligible individual (or the individual’s heirs or estate) and any excludable interest.",
    "(b) For purposes of this section:",
    "(1) The basis of any property received by an eligible individual (or the individual’s heirs or estate) as part of an excludable settlement payment shall be the fair market value of that property as of the time of the receipt.",
    "(2) “Eligible individual” means a person who was persecuted on the basis of race or religion by the regime that was in control of the Ottoman Turkish Empire from 1915 through 1923.",
    "(3) “Excludable settlement payment” means any payment or distribution to an individual (or the individual’s heirs or estate) that is any of the following:",
    "(A) Is payable by reason of the individual’s status as an eligible individual, including any amount payable by any foreign or domestic entity or a fund established by any entity, any amount payable as a result of a final resolution of a legal action, and any amount payable under a law providing for payments or restitution of property.",
    "(B) Constitutes compensation to the individual from 1915 until 1923, by reason of the individual’s status as an eligible individual, including any proceeds of insurance under policies issued on eligible individuals immediately before 1915 and during the time period from 1915 until 1923.",
    "(C) Consists of interest that is payable as part of any payment or distribution described in subparagraph (A) or (B).",
    "(4) “Excludable interest” means any interest earned by any of the following:",
    "(A) A fund to benefit eligible individuals or their heirs created by an international commission or an international organization.",
    "(B) A fund subject to the administration of the United States courts created to provide excludable settlement payments to eligible individuals (or eligible individuals’ heirs or estates).",
    "(c) (1) This section applies to any amount received on or after January 1, 2005.",
    "(2) This section may not be construed to create any inference with respect to the proper tax treatment of any amount received before January 1, 2005."]
  -- CA:17155@RTC17155.19989621
  | .sec17155 =>
    ["Gross income shall not include either of the following:",
    "(a) (1) Any amount, including any interest or property, that is received as compensation in any taxable year by a taxpayer pursuant to the German Act Regulating Unresolved Property Claims, as amended (Gesetz zur Regelung offener Vermogensfragen).",
    "(2) For purposes of this subdivision, the basis of any property received pursuant to the German Act Regulating Unresolved Property Claims shall be the fair market value of the property at the time of receipt by the taxpayer.",
    "(b) (1) Any amount received by a taxpayer who is a Holocaust victim or the heir or beneficiary of a Holocaust victim as a result of a settlement of claims against any entity or individual for any recovered asset.",
    "(2) For purposes of this subdivision:",
    "(A) “Holocaust victim” means a person who was persecuted by Nazi Germany or any Axis regime during any period from 1933 to 1945, inclusive.",
    "(B) “Recovered asset” means any asset of any type, including any bank deposits, insurance proceeds, or artwork owned by a Holocaust victim during any period from 1920 to 1945, inclusive, withheld from that Holocaust victim or his or her heirs or beneficiaries from and after 1945, and not recovered, returned, or otherwise compensated to a Holocaust victim or his or her heirs or beneficiaries until 1995, or thereafter. “Recovered asset” shall also include any interest earned on any of these assets."]
  -- CA:17147.7@RTC17147.7.19944811
  | .sec17147_7 =>
    ["(a) Gross income does not include any income which is received as a reward from a crime hotline that is authorized by any governmental entity.",
    "(b) For the purposes of this section, “crime hotline” means any method of direct communication established by a government agency or a private, nonprofit organization exempt from taxation under Section 23701d for the purpose of permitting individuals to report criminal activity to that agency or organization, or any other designated government agency.",
    "(c) This section shall not apply to an employee of an agency or organization establishing or operating a crime hotline or to an employee of an organization that has contributed to the reward described in subdivision (a)."]
  -- US:139F
  | .secUS_139F =>
    ["In the case of any wrongfully incarcerated individual, gross income shall not include any civil damages, restitution, or other monetary award (including compensatory or statutory damages and restitution imposed in a criminal matter) relating to the incarceration of such individual for the covered offense for which such individual was convicted.",
    "For purposes of this section, the term “wrongfully incarcerated individual” means an individual—",
    "who was convicted of a covered offense,",
    "who served all or part of a sentence of imprisonment relating to that covered offense, and",
    "who was pardoned, granted clemency, or granted amnesty for that covered offense because that individual was innocent of that covered offense, or",
    "for whom the judgment of conviction for that covered offense was reversed or vacated, and",
    "for whom the indictment, information, or other accusatory instrument for that covered offense was dismissed or who was found not guilty at a new trial after the judgment of conviction for that covered offense was reversed or vacated.",
    "For purposes of this section, the term “covered offense” means any criminal offense under Federal or State law, and includes any criminal offense arising from the same course of conduct as that criminal offense."]
  -- US:107
  | .secUS_107 =>
    ["In the case of a minister of the gospel, gross income does not include—",
    "the rental value of a home furnished to him as part of his compensation; or",
    "the rental allowance paid to him as part of his compensation, to the extent used by him to rent or provide a home and to the extent such allowance does not exceed the fair rental value of the home, including furnishings and appurtenances such as a garage, plus the cost of utilities."]
  -- US:122
  | .secUS_122 =>
    ["In the case of a member or former member of the uniformed services of the United States, gross income does not include the amount of any reduction in his retired or retainer pay pursuant to the provisions of chapter 73 of title 10, United States Code.",
    "In the case of any individual referred to in subsection (a), all amounts received as retired or retainer pay shall be excluded from gross income until there has been so excluded an amount equal to the consideration for the contract. The preceding sentence shall apply only to the extent that the amounts received would, but for such sentence, be includible in gross income.",
    "For purposes of paragraph (1) and section 72(n), the term “consideration for the contract” means, in respect of any individual, the sum of—",
    "the total amount of the reductions before January 1, 1966 , in his retired or retainer pay by reason of an election under chapter 73 of title 10 of the United States Code, and",
    "any amounts deposited at any time by him pursuant to section 1438 or 1452(d) of such title 10."]
  -- US:139B
  | .secUS_139B =>
    ["In the case of any member of a qualified volunteer emergency response organization, gross income shall not include—",
    "any qualified State and local tax benefit, and",
    "any qualified payment.",
    "In the case of any member of a qualified volunteer emergency response organization—",
    "the deduction under 164 shall be determined with regard to any qualified State and local tax benefit, and",
    "expenses paid or incurred by the taxpayer in connection with the performance of services as such a member shall be taken into account under section 170 only to the extent such expenses exceed the amount of any qualified payment excluded from gross income under subsection (a).",
    "For purposes of this section—",
    "The term “qualified state and local tax benefit” means any reduction or rebate of a tax described in paragraph (1), (2), or (3) of section 164(a) provided by a State or political division thereof on account of services performed as a member of a qualified volunteer emergency response organization.",
    "The term “qualified payment” means any payment (whether reimbursement or otherwise) provided by a State or political division thereof on account of the performance of services as a member of a qualified volunteer emergency response organization.",
    "The amount determined under subparagraph (A) for any taxable year shall not exceed $50 multiplied by the number of months during such year that the taxpayer performs such services.",
    "The term “qualified volunteer emergency response organization” means any volunteer organization—",
    "which is organized and operated to provide firefighting or emergency medical services for persons in the State or political subdivision, as the case may be, and",
    "which is required (by written agreement) by the State or political subdivision to furnish firefighting or emergency medical services in such State or political subdivision."]
  -- US:139C
  | .secUS_139C =>
    ["In the case of an individual who receives qualified first responder retirement payments for any taxable year, gross income shall not include so much of such payments as do not exceed the annualized excludable disability amount with respect to such individual.",
    "For purposes of this section, the term “qualified first responder retirement payments” means, with respect to any taxable year, any pension or annuity which but for this section would be includible in gross income for such taxable year and which is received—",
    "from a plan described in clause (iii), (iv), (v), or (vi) of section 402(c)(8)(B), and",
    "in connection with such individual’s qualified first responder service.",
    "For purposes of this section—",
    "The term “annualized excludable disability amount” means, with respect to any individual, the service-connected excludable disability amounts which are properly attributable to the 12-month period immediately preceding the date on which such individual attains retirement age.",
    "The term “service-connected excludable disability amount” means periodic payments received by an individual which—",
    "are not includible in such individual’s gross income under section 104(a)(1),",
    "are received in connection with such individual’s qualified first responder service, and",
    "terminate when such individual attains retirement age.",
    "In the case of an individual who only receives service-connected excludable disability amounts properly attributable to a portion of the 12-month period described in paragraph (1), such paragraph shall be applied by multiplying such amounts by the ratio of 365 to the number of days in such period to which such amounts were properly attributable.",
    "For purposes of this section, the term “qualified first responder service” means service as a law enforcement officer, firefighter, paramedic, or emergency medical technician."]
  -- CA:17156.2@RTC17156.2.202523124
  | .sec17156_2 =>
    ["(a) Section 139C of the Internal Revenue Code, relating to certain disability-related first responder retirement payments, shall apply.",
    "(b) This section shall apply to amounts received with respect to taxable years beginning on or after January 1, 2027."]
  -- CA:17156@RTC17156.19996192
  | .sec17156 =>
    ["(a) Gross income shall not include any amount received as compensation in any taxable year by a taxpayer pursuant to Assembly Bill 110 of the 1999–2000 Regular Session.",
    "(b) This section shall apply to taxable years beginning on or after January 1, 1999."]
  -- CA:17131.4@RTC17131.4.202523116
  | .sec17131_4 =>
    ["(a) Section 106(d) of the Internal Revenue Code, relating to contributions to health savings accounts, shall not apply.",
    "(b) Section 106(g) of the Internal Revenue Code, relating to qualified small employer health reimbursement arrangement, shall not apply."]
  -- CA:17131.7@RTC17131.7.2018524
  | .sec17131_7 =>
    ["(a) For taxable years beginning on or after January 1, 2018, gross income shall not include earned income of an eligible taxpayer.",
    "(b) For purposes of this section, the following definitions shall apply:",
    "(1) “Earned income” has the same meaning as provided in Section 32(c)(2) of the Internal Revenue Code, relating to earned income, as modified to substitute the phrase “but only if such amounts would have been otherwise properly includable in gross income for the taxable year without regard to subdivision (a) and only to the extent that the earned income is derived from sources within Indian country in this state” for the phrase “but only if such amounts are includable in gross income for the taxable year.”",
    "(2) “Eligible taxpayer” means an individual who is a member of a federally recognized Indian tribe in this state who resides within Indian country in this state.",
    "(3) “Indian country” has the same meaning as provided in Section 30101.7."]
  -- CA:17131.12@RTC17131.12.20225012
  | .sec17131_12 =>
    ["(a) Gross income does not include any payments received by an individual from a guaranteed income pilot program or project that receives a grant pursuant to Section 18997 of the Welfare and Institutions Code.",
    "(b) This section shall become inoperative on July 1, 2026, and, as of January 1, 2027, is repealed."]
  -- CA:17131.15@RTC17131.15.2023131209
  | .sec17131_15 =>
    ["(a) Gross income does not include any payments received by an individual pursuant to Section 8161 of the Welfare and Institutions Code.",
    "(b) This section shall remain in effect only until January 1, 2027, and as of that date is repealed."]
  -- CA:17131.21@RTC17131.21.202351
  | .sec17131_21 =>
    ["(a) For taxable years beginning on or after January 1, 2022, and before January 1, 2027, gross income does not include any amount relating to the discharge of any unpaid fees due or owed by a student to a community college which was discharged pursuant to subparagraph (G) of paragraph (3) of subdivision (a) of Section 32527 of the Education Code.",
    "(b) (1) For the purposes of complying with Section 41, the Legislature finds and declares that the purpose of the exclusion allowed by this section is to provide financial relief to community college students affected by the adverse impacts of the economic disruptions and hardships resulting from the COVID-19 emergency.",
    "(2) The performance indicators used to determine whether the exclusion is achieving its stated purpose are the number of students that had fees discharged pursuant to subparagraph (G) of paragraph (3) of subdivision (a) of Section 32527 of the Education Code, and the total dollar value of those fees discharged.",
    "(3) The report required to be submitted by the Chancellor’s Office of the California Community Colleges to the Legislature, as required by paragraph (5) of subdivision (a) of Section 32527 of the Education Code, shall constitute reporting for the purpose of complying with Section 41.",
    "(c) This section shall remain in effect only until December 1, 2027, and as of that date is repealed."]
  -- CA:17131.22@RTC17131.22.202352
  | .sec17131_22 =>
    ["(a) For taxable years beginning on or after January 1, 2020, and before January 1, 2028, gross income does not include amounts of certain emergency financial aid grants received by a student in postsecondary education pursuant to, or described in, any of the following:",
    "(1) Section 3504 or 18004 of the Coronavirus Aid, Relief, and Economic Security Act (CARES Act) (Public Law 116-136).",
    "(2) Section 314 of Division M or Section 277 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260).",
    "(3) Section 2003 of the American Rescue Plan Act of 2021 (Public Law 117-2).",
    "(b) (1) For purposes of complying with Section 41, as it pertains to this section, the Legislature finds and declares as follows:",
    "(A) The specific goal, purpose, and objective of the exclusion is to provide financial relief to recipients of specified pandemic relief funds.",
    "(B) The performance indicators for the Legislature to use in determining if the exclusion has achieved this goal shall be the number of taxpayers excluding specified pandemic relief from income based on this section, and the total dollar value of income so excluded.",
    "(2) The Legislative Analyst’s Office shall, no later than November 1, 2028, submit a report to the Legislature, in accordance with Section 9795 of the Government Code, that estimates the number of taxpayers with specified pandemic relief excluded from income, and estimates the total dollar value of the specified pandemic relief received, to the extent data is available.",
    "(c) This section shall remain in effect only until December 1, 2028, and as of that date is repealed."]
  -- CA:17132.3@RTC17132.3.20252152
  | .sec17132_3 =>
    ["(a) For taxable years beginning on or after January 1, 2026, and before January 1, 2031, gross income does not include any payment made pursuant to Section 6417 of the Internal Revenue Code, as added by Public Law 117-169, relating to elective payment of applicable credits. Sections 6417(c)(1)(C) and 6417(c)(1)(D) of the Internal Revenue Code, as added by Public Law 117-169, shall apply.",
    "(b) For taxable years beginning on or after January 1, 2026, and before January 1, 2031, gross income does not include any payment made pursuant to Section 6418 of the Internal Revenue Code, as added by Public Law 117-169, relating to transfer of certain credits.",
    "(1) Sections 6418(c)(1)(A) and 6418(c)(1)(B) of the Internal Revenue Code, as added by Public Law 117-169, shall apply.",
    "(2) No deduction shall be allowed for any amount paid in consideration of a transfer made as described in Section 6418 of the Internal Revenue Code, as added by Public Law 117-169.",
    "(c) For purposes of this section, “payment made pursuant to Section 6418 of the Internal Revenue Code” includes the value of a credit received by a transferee pursuant to Section 6418 of the Internal Revenue Code, as added by Public Law 117-169.",
    "(d) (1) For purposes of complying with Section 41, for this section and Section 24310.5, the Legislature finds and declares all of the following:",
    "(A) The goal, purpose, and objective of the conformity to the exclusion and deduction provisions of Sections 6417 and 6418 of the Internal Revenue Code is to promote the investment and construction of clean energy projects and clean energy advanced manufacturing facilities in California.",
    "(B) The performance indicators to measure whether the conformity meets the goal, purpose, and objective stated in subparagraph (A) are data from taxpayers utilizing credits under Sections 6417 and 6418 of the Internal Revenue Code filing in California.",
    "(2) To assist the Legislature in determining whether the conformity fulfills the goal, purpose, and objective stated in subparagraph (A) of paragraph (1), the Franchise Tax Board shall report to the Legislature regarding the data described in subparagraph (B) of paragraph (1) on or before November 1, 2029, in compliance with Section 9795 of the Government Code.",
    "(e) This section shall remain in effect only until December 1, 2031, and as of that date is repealed."]
  -- CA:17132.4@RTC17132.4.20209746
  | .sec17132_4 =>
    ["(a) For taxable years beginning on or after January 1, 2005, gross income does not include the death benefits received by an eligible individual.",
    "(b) For purposes of this section:",
    "(1) “Death benefit” means the entire amount of the death benefit payment made pursuant to Chapter 3.5 (commencing with Section 850) of Division 4 of the Military and Veterans Code.",
    "(2) “Eligible individual” means the surviving spouse of, or a beneficiary designated by, any member of the California National Guard, State Guard, or Naval Militia who dies or is killed in the performance of duty, as provided in Section 850 of the Military and Veterans Code."]
  -- CA:17132.5@RTC17132.5.20101412
  | .sec17132_5 =>
    ["Section 101 of the Internal Revenue Code, relating to certain death benefits, is modified as follows:",
    "(a) Section 101(h) of the Internal Revenue Code, relating to survivor benefits attributable to service by a public safety officer who is killed in the line of duty, is modified to apply to amounts received in taxable years beginning after December 31, 1996, with respect to individuals dying after December 31, 1996.",
    "(b) (1) Section 101 of the Internal Revenue Code, as modified by subdivision (a) is modified to additionally provide that Section 101(h) of the Internal Revenue Code shall not apply to survivor benefits attributable to service by a public safety officer who is killed in the line of duty with respect to deaths occurring before December 31, 1996, that would otherwise be eligible for exclusion pursuant to Section 101(h) of the Internal Revenue Code, as modified by Public Law 107-15.",
    "(2) The amendments made to this section by Chapter 691 of the Statutes of 2005 shall apply to amounts paid after December 31, 2001, with respect to deaths occurring on or before December 31, 1996.",
    "(c) (1) Section 101 of the Internal Revenue Code, as modified by subdivision (b), is modified to additionally provide that Section 101(i) of the Internal Revenue Code shall apply to any astronaut whose death occurs in the line of duty.",
    "(2) The amendments made to this section by Chapter 552 of the Statutes of 2004 shall apply to amounts received in taxable years beginning after December 31, 2002, with respect to deaths occurring after that date.",
    "(d) Section 101(j) of the Internal Revenue Code, relating to the treatment of certain employer-owned life insurance contracts, shall apply in accordance with the provisions of Section 863 of the Pension Protection Act of 2006 (Public Law 109-280), relating to effective dates, except that the phrase “January 1, 2010,” shall be substituted for “the date of the enactment of this Act” contained therein."]
  -- CA:17132.8@RTC17132.8.20101413
  | .sec17132_8 =>
    ["(a) For purposes of this part, Part 10.2 (commencing with Section 18401), and Part 11 (commencing with Section 23001), gross income shall not include any amount received from the Virginia Polytechnic Institute and State University, out of amounts transferred from the Hokie Spirit Memorial Fund established by the Virginia Tech Foundation, an organization organized and operated as described in Section 501(c)(3) of the Internal Revenue Code, if that amount is paid on account of the events on April 16, 2007, at that university.",
    "(b) This section shall apply without regard to taxable year."]
  -- CA:17132.9@RTC17132.9.20251712
  | .sec17132_9 =>
    ["(a) For taxable years beginning on or after January 1, 2025, and before January 1, 2030, gross income shall not include retirement pay received by a qualified taxpayer during the taxable year, not to exceed twenty thousand dollars ($20,000), from the federal government for service in the uniformed services.",
    "(b) For purposes of this section, the following definitions apply:",
    "(1) “Qualified taxpayer” means a taxpayer that satisfies either of the following:",
    "(A) In the case of a surviving spouse or spouses filing a joint return, adjusted gross income, as required to be shown on the federal tax return for the same taxable year, does not exceed two hundred fifty thousand dollars ($250,000).",
    "(B) In the case of any other individual, adjusted gross income, as required to be shown on the federal tax return for the same taxable year, does not exceed one hundred twenty-five thousand dollars ($125,000).",
    "(2) “Uniformed services” means the Armed Forces of the United States, the Army National Guard and the Air National Guard when engaged in active duty for training, inactive duty training, or full-time National Guard duty, the commissioned corps of the United States Public Health Service, and the National Oceanic and Atmospheric Administration Commissioned Officer Corps.",
    "(c) This section shall remain in effect only until December 1, 2030, and as of that date is repealed."]
  -- CA:17132.10@RTC17132.10.20251713
  | .sec17132_10 =>
    ["(a) For taxable years beginning on or after January 1, 2025, and before January 1, 2030, gross income shall not include annuity payments received by a qualified taxpayer during the taxable year, not to exceed twenty thousand dollars ($20,000), pursuant to a United States Department of Defense Survivor Benefit Plan.",
    "(b) For purposes of this section, the following definitions apply:",
    "(1) “Qualified taxpayer” means the surviving spouse or other named beneficiary of a plan who satisfies either of the following:",
    "(A) In the case of a surviving spouse or spouses filing a joint return, adjusted gross income, as required to be shown on the federal tax return for the same taxable year, does not exceed two hundred fifty thousand dollars ($250,000).",
    "(B) In the case of any other individual, adjusted gross income, as required to be shown on the federal tax return for the same taxable year, does not exceed one hundred twenty-five thousand dollars ($125,000).",
    "(2) “United States Department of Defense Survivor Benefit Plan” or “plan” means a survivor benefit plan established pursuant to Sections 1447 to 1455, inclusive, of Title 10 of the United States Code.",
    "(c) This section shall remain in effect only until December 1, 2030, and as of that date is repealed."]
  -- CA:17132.11@RTC17132.11.201892193
  | .sec17132_11 =>
    ["(a) For taxable years beginning on or after January 1, 2014, gross income shall not include any loan amount repaid by the United States Secretary of Education or canceled pursuant to Section 1098e of Title 20 of the United States Code relating to income-based repayment.",
    "(b) For taxable years beginning on or after January 1, 2017, and before January 1, 2022, gross income shall not include any loan amount repaid by the United States Secretary of Education or canceled pursuant to Section 1087e(e) of Title 20 of the United States Code relating to income-contingent repayment."]
  -- CA:17138@RTC17138.20012121
  | .sec17138 =>
    ["Any amount received as a rebate or voucher from a local water or energy agency or supplier for any expenses the taxpayer paid or incurred for the purchase or installation of any of the following devices shall be treated as a refund or price adjustment of amounts payable to that water or energy agency or supplier:",
    "(a) A water conservation water closet that meets the performance standards of American National Standards Institute Standard A112.19.2 and uses no more than 1.6 gallons per flush, or for the installation of a urinal that meets the performance standards of American National Standards Institute Standard A112.19.2 and uses no more than one gallon per flush.",
    "(b) A water and energy efficient clothes washer that meets a 1.04 modified energy factor and 9.5 water use efficiency factor as determined by the State Energy Resources and Conservation Commission.",
    "(c) A plumbing device necessary to serve the recycled water uses described in Sections 13553 and 13554 of the Water Code."]
  -- CA:17141.5@RTC17141.5.202256954
  | .sec17141_5 =>
    ["(a) Notwithstanding any other law or guidance, for taxable years beginning on or after January 1, 2023, gross income does not include either of the following:",
    "(1) Any funds deposited, any investment returns accrued, and any accrued interest in a trust account under the California Hope, Opportunity, Perseverance, and Empowerment (HOPE) for Children Trust Account Act (Chapter 16.1 (commencing with Section 18997.5) of Part 6 of Division 9 of the Welfare and Institutions Code).",
    "(2) Any funds from the trust account described in paragraph (1) that is withdrawn or transferred by an eligible youth.",
    "(b) Notwithstanding any other law or guidance, for taxable years beginning on or after January 1, 2023, funds deposited, any investment returns accrued, and any accrued interest in a trust account under the California Hope, Opportunity, Perseverance, and Empowerment (HOPE) for Children Trust Account Act (Chapter 16.1 (commencing with Section 18997.5) of Part 6 of Division 9 of the Welfare and Institutions Code) and any funds from a trust account that is withdrawn or transferred by an eligible youth shall not be considered earned income for purposes of eligibility for the California Earned Income Tax Credit pursuant to Section 17052 and the Young Child Tax Credit pursuant to Section 17052.1."]
  -- US:1341
  | .secUS_1341 =>
    ["If—",
    "an item was included in gross income for a prior taxable year (or years) because it appeared that the taxpayer had an unrestricted right to such item;",
    "a deduction is allowable for the taxable year because it was established after the close of such prior taxable year (or years) that the taxpayer did not have an unrestricted right to such item or to a portion of such item; and",
    "the amount of such deduction exceeds $3,000,",
    "then the tax imposed by this chapter for the taxable year shall be the lesser of the following:",
    "the tax for the taxable year computed with such deduction; or",
    "an amount equal to—",
    "the tax for the taxable year computed without such deduction, minus",
    "the decrease in tax under this chapter (or the corresponding provisions of prior revenue laws) for the prior taxable year (or years) which would result solely from the exclusion of such item (or portion thereof) from gross income for such prior taxable year (or years).",
    "For purposes of paragraph (5)(B), the corresponding provisions of the Internal Revenue Code of 1939 shall be chapter 1 of such code (other than subchapter E, relating to self-employment income) and subchapter E of chapter 2 of such code.",
    "If the decrease in tax ascertained under subsection (a)(5)(B) exceeds the tax imposed by this chapter for the taxable year (computed without the deduction) such excess shall be considered to be a payment of tax on the last day prescribed by law for the payment of tax for the taxable year, and shall be refunded or credited in the same manner as if it were an overpayment for such taxable year.",
    "Subsection (a) does not apply to any deduction allowable with respect to an item which was included in gross income by reason of the sale or other disposition of stock in trade of the taxpayer (or other property of a kind which would properly have been included in the inventory of the taxpayer if on hand at the close of the prior taxable year) or property held by the taxpayer primarily for sale to customers in the ordinary course of his trade or business. This paragraph shall not apply if the deduction arises out of refunds or repayments with respect to rates made by a regulated public utility (as defined in section 7701(a)(33) without regard to the limitation contained in the last two sentences thereof) if such refunds or repayments are required to be made by the Government, political subdivision, agency, or instrumentality referred to in such section, or by an order of a court, or are made in settlement of litigation or under threat or imminence of litigation.",
    "If the tax imposed by this chapter for the taxable year is the amount determined under subsection (a)(5), then the deduction referred to in subsection (a)(2) shall not be taken into account for any purpose of this subtitle other than this section.",
    "For purposes of determining whether paragraph (4) or paragraph (5) of subsection (a) applies—",
    "in any case where the deduction referred to in paragraph (4) of subsection (a) results in a net operating loss, such loss shall, for purposes of computing the tax for the taxable year under such paragraph (4), be carried back to the same extent and in the same manner as is provided under section 172; and",
    "in any case where the exclusion referred to in paragraph (5)(B) of subsection (a) results in a net operating loss or capital loss for the prior taxable year (or years), such loss shall, for purposes of computing the decrease in tax for the prior taxable year (or years) under such paragraph (5) (B), be carried back and carried over to the same extent and in the same manner as is provided under section 172 or section 1212, except that no carryover beyond the taxable year shall be taken into account.",
    "For purposes of this chapter, the net operating loss described in paragraph (4)(A) of this subsection, or the net operating loss or capital loss described in paragraph (4)(B) of this subsection, as the case may be, shall (after the application of paragraph (4) or (5)(B) of subsection (a) for the taxable year) be taken into account under section 172 or 1212 for taxable years after the taxable year to the same extent and in the same manner as—",
    "a net operating loss sustained for the taxable year, if paragraph (4) of subsection (a) applied, or",
    "a net operating loss or capital loss sustained for the prior taxable year (or years), if paragraph (5)(B) of subsection (a) applied."]
  -- CA:17049@RTC17049.20053491
  | .sec17049 =>
    ["(a) If an item of income was included in the gross income of an individual for a preceding taxable year or years because it appeared that the individual had an unrestricted right to that item, a deduction is allowable for the taxable year based on the repayment of the item by the individual during the taxable year, and the amount of that deduction exceeds three thousand dollars ($3,000), then the tax imposed by this part for the taxable year on that individual shall be the lesser of the following:",
    "(1) The tax for the taxable year computed with that deduction.",
    "(2) An amount equal to (A) the tax for the taxable year computed without that deduction, minus (B) the decrease in tax under this part for the preceding taxable year or years which would result solely from the exclusion of the item or portion thereof from the gross income required to be shown on the California return of that individual for the preceding taxable year or years.",
    "(b) If the decrease in tax determined under subparagraph (B) of paragraph (2) of subdivision (a) for the preceding taxable year or years exceeds the tax imposed for the taxable year, computed without the deduction, that excess shall be considered to be a payment of tax on the last day prescribed for the payment of tax for the taxable year, and shall be refunded or credited in the same manner as if it were an overpayment for the taxable year.",
    "(c) Subdivision (a) does not apply to any deduction allowable with respect to an item which was included in gross income by reason of the sale or other disposition of stock in trade of the taxpayer, or other property of a kind which would properly have been included in the inventory of the taxpayer if on hand at the close of the prior taxable year, or property held by the taxpayer primarily for sale to customers in the ordinary course of his or her trade or business.",
    "(d) If the tax imposed by this part for the taxable year is the amount determined under paragraph (2) of subdivision (a), then the deduction referred to in subdivision (a) shall not be taken into account for any purpose of this part, or Part 10.2 (commencing with Section 18401), other than this section.",
    "(e) For purposes of determining whether paragraph (1) or paragraph (2) of subdivision (a) applies, in any case where the exclusion referred to in subparagraph (B) of paragraph (2) of subdivision (a) results in a net operating loss or capital loss for the prior taxable year, or years, that loss shall, for purposes of computing the decrease in tax for the prior taxable year, or years, under subparagraph (B) of paragraph (2) of subdivision (a), be carried over to the same extent and in the same manner as is provided under Section 17276, 17276.1, 17276.2, 17276.4, 17276.5, or 17276.7, or Section 1212 of the Internal Revenue Code, as applicable for California purposes, except that no carryover beyond the taxable year shall be taken into account.",
    "(f) For purposes of this part, the net operating loss or capital loss described in subdivision (e) shall, after the application of paragraph (1) or (2) of subdivision (a) for the taxable year, be taken into account under Section 17276, 17276.1, 17276.2, 17276.4, 17276.5, or 17276.7, or Section 1212 of the Internal Revenue Code, as applicable for California purposes, for taxable years after the taxable year to the same extent and in the same manner as either of the following:",
    "(A) A net operating loss sustained for the taxable year, if paragraph (1) of subdivision (a) applied.",
    "(B) A net operating loss or capital loss sustained for the prior taxable year, or years, if paragraph (2) of subdivision (a) applied.",
    "(g) Regulations promulgated by the Secretary of the Treasury under Section 1341 of the Internal Revenue Code shall apply, except to the extent that those regulations conflict with this section, provisions of this part, or with regulations promulgated by the Franchise Tax Board."]
  -- CA:17052.6@RTC17052.6.20252312
  | .sec17052_6 =>
    ["(a) (1) For each taxable year beginning on or after January 1, 2000, there shall be allowed as a credit against the “net tax,” as defined in Section 17039, an amount determined in accordance with Section 21 of the Internal Revenue Code, relating to expense for household and dependent care services necessary for gainful employment, as applicable for federal income tax purposes for the taxable year, except as otherwise provided in this section.",
    "(2) The amount of the credit shall be a percentage, as provided in subdivision (b) of the allowable federal credit without taking into account whether there is a federal tax liability.",
    "(b) For the purposes of subdivision (a), the percentage of the allowable federal credit shall be determined as follows:",
    "(1) For taxable years beginning before January 1, 2003:",
    "If the adjusted gross income is: | The percentage of credit is: $40,000 or less | 63% Over $40,000 but not over $70,000 | 53% Over $70,000 but not over $100,000 | 42% Over $100,000 | 0%",
    "(2) For taxable years beginning on or after January 1, 2003:",
    "If the adjusted gross income is: | The percentage of credit is: $40,000 or less | 50% Over $40,000 but not over $70,000 | 43% Over $70,000 but not over $100,000 | 34% Over $100,000 | 0%",
    "(c) For purposes of this section, “adjusted gross income” means adjusted gross income as computed for purposes of paragraph (2) of subdivision (h) of Section 17024.5.",
    "(d) The credit authorized by this section shall be limited, as follows:",
    "(1) Employment-related expenses, within the meaning of Section 21 of the Internal Revenue Code, shall be limited to expenses for household services and care provided in this state.",
    "(2) Earned income, within the meaning of Section 21(d) of the Internal Revenue Code, shall be limited to earned income subject to tax under this part. For purposes of this paragraph, compensation received by a member of the armed forces for active services as a member of the armed forces, other than pensions or retired pay, shall be considered earned income subject to tax under this part, whether or not the member is domiciled in this state.",
    "(e) For purposes of this section, Section 21(b)(1) of the Internal Revenue Code, relating to a qualifying individual, is modified to additionally provide that a child, as defined in Section 152(f)(1) of the Internal Revenue Code, shall be treated, for purposes of Section 152 of the Internal Revenue Code, as applicable for purposes of this section, as receiving over one-half of their support during the calendar year from the parent having custody for a greater portion of the calendar year, that parent shall be treated as a “custodial parent,” within the meaning of Section 152(e) of the Internal Revenue Code, as applicable for purposes of this section, and the child shall be treated as a qualifying individual under Section 21(b)(1) of the Internal Revenue Code, as applicable for purposes of this section, if both of the following apply:",
    "(1) The child receives over one-half of their support during the calendar year from their parents who never married each other and who lived apart at all times during the last six months of the calendar year.",
    "(2) The child is in the custody of one or both of their parents for more than one-half of the calendar year.",
    "(f) Section 21(g) of the Internal Revenue Code, relating to special rules for 2021, as added by Section 9631(a) of the American Rescue Plan Act of 2021 (Public Law 117-2), shall not apply."]
  -- CA:17052.25@RTC17052.25.19983229
  | .sec17052_25 =>
    ["(a) For each taxable year beginning on or after January 1, 1994, there shall be allowed as a credit against the “net tax,” as defined in Section 17039, an amount equal to 50 percent of the costs paid or incurred by a taxpayer for the adoption of any minor child who is a citizen or legal resident of the United States and was in the custody of a public agency of either this state or a political subdivision of this state. The credit shall not exceed two thousand five hundred dollars ($2,500) per minor child.",
    "(b) “Costs” eligible for the credit pursuant to subdivision (a) shall include the following:",
    "(1) Fees for required services of either the Department of Social Services or a licensed adoption agency.",
    "(2) Travel and related expenses for the adoptive family that are directly related to the adoption process.",
    "(3) Medical fees and expenses that are not reimbursed by insurance and are directly related to the adoption process.",
    "(c) The credit authorized by this section shall be claimed for the taxable year in which the decree or order of adoption is entered pursuant to Section 8612 of the Family Code. However, the allowable credit claimed may include any costs of that adoption paid or incurred in any prior taxable year.",
    "(d) In the case where the credit allowed by this section exceeds the “net tax,” the excess may be carried over to reduce the “net tax” in the following year, and succeeding years if necessary, until the total credit of two thousand five hundred dollars ($2,500) per minor child is exhausted.",
    "(e) Any deduction otherwise allowed under this part for any amount paid or incurred by the taxpayer upon which the credit is based shall be reduced by the amount of the credit allowed under this section."]
  -- CA:17082@RTC17082.20254102
  | .sec17082 =>
    ["(a) For taxable years beginning on or after January 1, 2023, the income of an incomplete gift nongrantor trust shall be included in a qualified taxpayer’s gross income to the extent the income of the trust would be taken into account in computing the qualified taxpayer’s taxable income if the trust in its entirety were treated as a grantor trust under Section 17731.",
    "(b) Notwithstanding subdivision (a), Section 17745 applies to distributions from an incomplete gift nongrantor trust.",
    "(c) Notwithstanding subdivision (a), the income of an incomplete gift nongrantor trust shall not be included in a qualified taxpayer’s gross income for a taxable year if all of the following apply:",
    "(1) The fiduciary of the incomplete gift nongrantor trust timely files an original California Fiduciary Income Tax Return and makes an irrevocable election on that return to be taxed as a resident nongrantor trust, pursuant to Chapter 9 (commencing with Section 17731). The election shall be made in the form and manner prescribed by the Franchise Tax Board.",
    "(2) The incomplete gift nongrantor trust is a nongrantor trust pursuant to Chapter 9 (commencing with Section 17731).",
    "(3) Ninety percent or more of the distributable net income of the incomplete gift nongrantor trust, pursuant to Chapter 9 (commencing with Section 17731), is distributed, or treated as being distributed pursuant to Section 17752 or 17731, including subdivision (a), for purposes of Chapter 9 (commencing with Section 17731), to a charitable organization, as defined in Section 501(c)(3) of the Internal Revenue Code.",
    "(d) For purposes of this section, the following definitions apply:",
    "(1) (A) “Incomplete gift nongrantor trust” means a trust that meets both of the following conditions:",
    "(i) The trust does not qualify as a grantor trust under Subpart E of Part I of Subchapter J of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to grantors and others treated as substantial owners.",
    "(ii) The qualified taxpayer’s transfer of assets to the trust is treated as an incomplete gift under Section 2511 of the Internal Revenue Code, relating to transfers in general.",
    "(B) “Incomplete gift nongrantor trust” shall not include a trust, or portion of a trust, that qualifies as a charitable remainder trust under Section 664 of the Internal Revenue Code.",
    "(2) “Qualified taxpayer” means a grantor of an incomplete gift nongrantor trust.",
    "(3) “Resident nongrantor trust” means a trust that is not a grantor trust and where the tax applies to the entire taxable income of the trust based on the residency of the fiduciary or beneficiary in accordance with Section 17742.",
    "(e) (1) The Franchise Tax Board may prescribe any regulations necessary or appropriate to carry out the purposes of this section.",
    "(2) The Franchise Tax Board may prescribe rules, guidelines, procedures, or other guidance to carry out the purposes of this section. Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any rule, guideline, procedure, or other guidance prescribed by the Franchise Tax Board pursuant to this section."]
  -- CA:17085@RTC17085.20262364
  | .sec17085 =>
    ["Section 72 of the Internal Revenue Code, relating to annuities, certain proceeds of endowment and life insurance contracts, is modified as follows:",
    "(a) The amendments and transitional rules made by Public Law 99-514 shall be applicable to this part for the same transactions and the same years as they are applicable for federal purposes, except that the repeal of Section 72(d) of the Internal Revenue Code, relating to repeal of special rule for employees’ annuities, shall apply only to the following:",
    "(1) Any individual whose annuity starting date is after December 31, 1986.",
    "(2) At the election of the taxpayer, any individual whose annuity starting date is after July 1, 1986, and before January 1, 1987.",
    "(b) The amount of a distribution from an individual retirement account or annuity or employee trust or employee annuity that is includable in gross income for federal purposes shall be reduced for purposes of this part by the lesser of either of the following:",
    "(1) An amount equal to the amount includable in federal gross income for the taxable year.",
    "(2) An amount equal to the basis in the account or annuity allowed by Section 17507 (relating to individual retirement accounts and simplified employee pensions), the increased basis allowed by Sections 17504 and 17506 (relating to plans of self-employed individuals), the increased basis allowed by Section 17501, or the increased basis allowed by Section 17551 that is remaining after adjustment for reductions in gross income under this provision in prior taxable years.",
    "(c) (1) Except as provided in paragraph (2), the amount of the additional tax imposed under this part shall be computed in accordance with Sections 72(m), (q), (t), and (v) of the Internal Revenue Code, as applicable for federal income tax purposes for the same taxable year, using a rate of 21/2 percent, in lieu of the rate provided in those sections.",
    "(2) In the case where Section 72(t)(6) of the Internal Revenue Code, relating to special rules for simple retirement accounts, as applicable for federal income tax purposes for the same taxable year, applies, the rate in paragraph (1) shall be 6 percent in lieu of the 21/2 percent rate specified therein.",
    "(d) Section 72(f)(2) of the Internal Revenue Code shall be applicable without applying the exceptions which immediately follow that paragraph.",
    "(e) The amendments made by Section 844 of the federal Pension Protection Act of 2006 (Public Law 109-280) to Section 72(e) of the Internal Revenue Code, shall not apply."]
  -- CA:17085.7@RTC17085.7.19999314
  | .sec17085_7 =>
    ["(a) In the case of any distribution made on account of a notice to withhold (pursuant to Section 18670 or 18670.5) on a qualified retirement plan, no additional tax shall be imposed in accordance with Section 72(t) of the Internal Revenue Code.",
    "(b) This section shall apply to distributions after December 31, 1999."]
  -- US:86
  | .secUS_86 =>
    ["Except as provided in paragraph (2), gross income for the taxable year of any taxpayer described in subsection (b) (notwithstanding section 207 of the Social Security Act) includes social security benefits in an amount equal to the lesser of—",
    "one-half of the social security benefits received during the taxable year, or",
    "one-half of the excess described in subsection (b)(1).",
    "In the case of a taxpayer with respect to whom the amount determined under subsection (b)(1)(A) exceeds the adjusted base amount, the amount included in gross income under this section shall be equal to the lesser of—",
    "the sum of—",
    "85 percent of such excess, plus",
    "the lesser of the amount determined under paragraph (1) or an amount equal to one-half of the difference between the adjusted base amount and the base amount of the taxpayer, or",
    "85 percent of the social security benefits received during the taxable year.",
    "A taxpayer is described in this subsection if—",
    "the sum of—",
    "the modified adjusted gross income of the taxpayer for the taxable year, plus",
    "one-half of the social security benefits received during the taxable year, exceeds",
    "the base amount.",
    "For purposes of this subsection, the term “modified adjusted gross income” means adjusted gross income—",
    "determined without regard to this section and sections 85(c), 135, 137, 221, 911, 931, and 933, and",
    "increased by the amount of interest received or accrued by the taxpayer during the taxable year which is exempt from tax.",
    "For purposes of this section—",
    "The term “base amount” means—",
    "except as otherwise provided in this paragraph, $25,000,",
    "$32,000 in the case of a joint return, and",
    "zero in the case of a taxpayer who—",
    "is married as of the close of the taxable year (within the meaning of section 7703) but does not file a joint return for such year, and",
    "does not live apart from his spouse at all times during the taxable year.",
    "The term “adjusted base amount” means—",
    "except as otherwise provided in this paragraph, $34,000,",
    "$44,000 in the case of a joint return, and",
    "zero in the case of a taxpayer described in paragraph (1)(C).",
    "For purposes of this section, the term “social security benefit” means any amount received by the taxpayer by reason of entitlement to—",
    "a monthly benefit under title II of the Social Security Act, or",
    "a tier 1 railroad retirement benefit.",
    "For purposes of this section, the amount of social security benefits received during any taxable year shall be reduced by any repayment made by the taxpayer during the taxable year of a social security benefit previously received by the taxpayer (whether or not such benefit was received during the taxable year).",
    "If (but for this subparagraph) any portion of the repayments referred to in subparagraph (A) would have been allowable as a deduction for the taxable year under section 165, such portion shall be allowable as a deduction only to the extent it exceeds the social security benefits received by the taxpayer during the taxable year (and not repaid during such taxable year).",
    "For purposes of this section, if, by reason of section 224 of the Social Security Act (or by reason of section 3(a)(1) of the Railroad Retirement Act of 1974), any social security benefit is reduced by reason of the receipt of a benefit under a workmen’s compensation act, the term “social security benefit” includes that portion of such benefit received under the workmen’s compensation act which equals such reduction.",
    "For purposes of paragraph (1), the term “tier 1 railroad retirement benefit” means—",
    "the amount of the annuity under the Railroad Retirement Act of 1974 equal to the amount of the benefit to which the taxpayer would have been entitled under the Social Security Act if all of the service after December 31, 1936 , of the employee (on whose employment record the annuity is being paid) had been included in the term “employment” as defined in the Social Security Act, and",
    "a monthly annuity amount under section 3(f)(3) of the Railroad Retirement Act of 1974.",
    "For purposes of subsection (a), in any case where section 708 of the Social Security Act causes social security benefit checks to be delivered before the end of the calendar month for which they are issued, the benefits involved shall be deemed to have been received in the succeeding calendar month.",
    "If—",
    "any portion of a lump-sum payment of social security benefits received during the taxable year is attributable to prior taxable years, and",
    "the taxpayer makes an election under this subsection for the taxable year,",
    "then the amount included in gross income under this section for the taxable year by reason of the receipt of such portion shall not exceed the sum of the increases in gross income under this chapter for prior taxable years which would result solely from taking into account such portion in the taxable years to which it is attributable.",
    "For purposes of this subsection, a social security benefit is attributable to a taxable year if the generally applicable payment date for such benefit occurred during such taxable year.",
    "An election under this subsection shall be made at such time and in such manner as the Secretary shall by regulations prescribe. Such election, once made, may be revoked only with the consent of the Secretary.",
    "For purposes of—",
    "section 22(c)(3)(A) (relating to reduction for amounts received as pension or annuity),",
    "section 32(c)(2) (defining earned income),",
    "section 219(f)(1) (defining compensation), and",
    "section 911(b)(1) (defining foreign earned income),",
    "any social security benefit shall be treated as an amount received as a pension or annuity."]
  -- CA:17087@RTC17087.199998718
  | .sec17087 =>
    ["(a) Section 86 of the Internal Revenue Code, relating to Social Security and Tier 1 Railroad Retirement Benefits, shall not apply.",
    "(b) Section 72(r) of the Internal Revenue Code, relating to Tier 2 Railroad Retirement Benefits, shall not apply.",
    "(c) Section 105(h) of the Internal Revenue Code, relating to sick pay under the Railroad Unemployment Insurance Act, shall not apply."]
  -- CA:17087.5@RTC17087.5.202523113
  | .sec17087_5 =>
    ["(a) Subchapter S of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to tax treatment of “S corporations” and their shareholders, shall apply, except as otherwise provided under this part or Part 11 (commencing with Section 23001).",
    "(b) Section 1371(f) of the Internal Revenue Code, relating to cash distributions following post-termination transition period, shall not apply."]
  -- CA:17088@RTC17088.20153595
  | .sec17088 =>
    ["(a) Subchapter M of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to regulated investment companies and real estate investment trusts, shall apply, except as otherwise provided.",
    "(b) Section 17145 shall apply in lieu of Section 852(b)(5) of the Internal Revenue Code, relating to exempt-interest dividends.",
    "(c) (1) Section 852(b)(3)(D) of the Internal Revenue Code, relating to treatment by shareholders of undistributed capital gains, shall not apply.",
    "(2) Section 852(g)(1)(A) of the Internal Revenue Code is modified by substituting the phrase “subdivision (a) of Section 17145” for the phrase “the first sentence of subsection (b)(5)” contained therein."]
  -- CA:17091@RTC17091.20262365
  | .sec17091 =>
    ["(a) Section 71 of the Internal Revenue Code, relating to alimony and separate maintenance payments, as it read on January 1, 2015, shall apply, except as otherwise provided.",
    "(b) Subdivision (a) shall not apply for any divorce or separation instrument executed after December 31, 2025, or for any divorce or separation instrument executed on or before December 31, 2025, and modified after that date, if the modification expressly provides that the amendments made by this subdivision apply to such modification."]
  -- US:123
  | .secUS_123 =>
    ["In the case of an individual whose principal residence is damaged or destroyed by fire, storm, or other casualty, or who is denied access to his principal residence by governmental authorities because of the occurrence or threat of occurrence of such a casualty, gross income does not include amounts received by such individual under an insurance contract which are paid to compensate or reimburse such individual for living expenses incurred for himself and members of his household resulting from the loss of use or occupancy of such residence.",
    "Subsection (a) shall apply to amounts received by the taxpayer for living expenses incurred during any period only to the extent the amounts received do not exceed the amount by which—",
    "the actual living expenses incurred during such period for himself and members of his household resulting from the loss of use or occupancy of their residence, exceed",
    "the normal living expenses which would have been incurred for himself and members of his household during such period."]
  -- US:139
  | .secUS_139 =>
    ["Gross income shall not include any amount received by an individual as a qualified disaster relief payment.",
    "For purposes of this section, the term “qualified disaster relief payment” means any amount paid to or for the benefit of an individual—",
    "to reimburse or pay reasonable and necessary personal, family, living, or funeral expenses incurred as a result of a qualified disaster,",
    "to reimburse or pay reasonable and necessary expenses incurred for the repair or rehabilitation of a personal residence or repair or replacement of its contents to the extent that the need for such repair, rehabilitation, or replacement is attributable to a qualified disaster,",
    "by a person engaged in the furnishing or sale of transportation as a common carrier by reason of the death or personal physical injuries incurred as a result of a qualified disaster, or",
    "if such amount is paid by a Federal, State, or local government, or agency or instrumentality thereof, in connection with a qualified disaster in order to promote the general welfare,",
    "but only to the extent any expense compensated by such payment is not otherwise compensated for by insurance or otherwise.",
    "For purposes of this section, the term “qualified disaster” means—",
    "a disaster which results from a terroristic or military action (as defined in section 692(c)(2)),",
    "a federally declared disaster (as defined by section 165(i)(5)(A)),",
    "a disaster which results from an accident involving a common carrier, or from any other event, which is determined by the Secretary to be of a catastrophic nature, or",
    "with respect to amounts described in subsection (b)(4), a disaster which is determined by an applicable Federal, State, or local authority (as determined by the Secretary) to warrant assistance from the Federal, State, or local government or agency or instrumentality thereof.",
    "For purposes of chapter 2 and subtitle C, qualified disaster relief payments and qualified disaster mitigation payments shall not be treated as net earnings from self-employment, wages, or compensation subject to tax.",
    "Subsections (a), (f), and (g) shall not apply with respect to any individual identified by the Attorney General to have been a participant or conspirator in a terroristic action (as so defined), or a representative of such individual.",
    "Gross income shall not include any amount received as payment under section 406 of the Air Transportation Safety and System Stabilization Act.",
    "Gross income shall not include any amount received as a qualified disaster mitigation payment.",
    "For purposes of this section, the term “qualified disaster mitigation payment” means any amount which is paid pursuant to the Robert T. Stafford Disaster Relief and Emergency Assistance Act (as in effect on the date of the enactment of this subsection) or the National Flood Insurance Act (as in effect on such date) to or for the benefit of the owner of any property for hazard mitigation with respect to such property. Such term shall not include any amount received for the sale or disposition of any property.",
    "Notwithstanding any other provision of this subtitle, no increase in the basis or adjusted basis of any property shall result from any amount excluded under this subsection with respect to such property.",
    "Notwithstanding any other provision of this subtitle, no deduction or credit shall be allowed (to the person for whose benefit a qualified disaster relief payment or qualified disaster mitigation payment is made) for, or by reason of, any expenditure to the extent of the amount excluded under this section with respect to such expenditure."]
  -- US:139M
  | .secUS_139M =>
    ["Gross income shall not include any amount received by an individual as a qualified wildfire relief payment.",
    "For purposes of this section—",
    "The term “qualified wildfire relief payment” means any amount received by or on behalf of an individual as compensation for losses, expenses, or damages (including compensation for additional living expenses, lost wages (other than compensation for lost wages paid by the employer which would have otherwise paid such wages), personal injury, death, or emotional distress) incurred as a result of a qualified wildfire disaster, but only to the extent the losses, expenses, or damages compensated by such payment are not compensated for by insurance or otherwise.",
    "The term “qualified wildfire disaster” means any Federally 1 1 So in original. Probably should not be capitalized. declared disaster (as defined in section 165(i)(5)(A)) declared after December 31, 2014 , and before January 1, 2027 , as a result of any forest or range fire.",
    "Notwithstanding any other provision of this title—",
    "no deduction or credit shall be allowed (to the individual for whose benefit a qualified wildfire relief payment is made) for, or by reason of, any expenditure to the extent of the amount excluded under this section with respect to such expenditure, and",
    "no increase in the basis or adjusted basis of any property shall result from any amount excluded under this section with respect to such property."]
  -- CA:17138.8@RTC17138.8.20262611
  | .sec17138_8 =>
    ["(a) For taxable years beginning on or after January 1, 2024, and before January 1, 2031, gross income shall not include any amount received by a qualified taxpayer as a California qualified wildfire loss mitigation payment.",
    "(b) For purposes of this section, the following definitions apply:",
    "(1) “California qualified wildfire loss mitigation payment” means any grant, rebate, direct assistance, or other financial assistance for wildfire mitigation, home hardening, structure hardening, vegetation management, defensible space, fuel modification activities, or community wildfire resilience received through either of the following:",
    "(A) The California Wildfire Mitigation Financial Assistance Program under Article 16.5 (commencing with Section 8654.2) of Chapter 7 of Division 1 of Title 2 of the Government Code.",
    "(B) A wildfire mitigation grant program under Section 91510 of the Public Resources Code.",
    "(2) “Qualified taxpayer” means a taxpayer that owns the structure for which a California qualified wildfire loss mitigation payment was received.",
    "(3) “Wildfire loss mitigation” means an activity that reduces wildfire risks to a residential structure or its contents, or both.",
    "(c) (1) For the purpose of complying with Section 41, as it relates to the tax exclusion provided by this section and Section 24308.10, the Legislature finds and declares the following:",
    "(A) The specific goal, purpose, and objective of the tax exclusion is to provide relief to qualifying property owners in high fire areas who participate in either of the following:",
    "(i) The California Wildfire Mitigation Financial Assistance Program pursuant to Section 8654.2 of the Government Code.",
    "(ii) A wildfire mitigation grant program pursuant to paragraph (4) of subdivision (a) of Section 91510 of the Public Resources Code.",
    "(B) The performance indicators for the Legislature to use in determining if the exclusion achieves the stated goal, purpose, and objective shall be the number of qualified taxpayers that may be eligible to exclude qualified amounts from gross income, and the aggregate amount of funds distributed from the California Wildfire Mitigation Financial Assistance Program pursuant to Section 8654.2 of the Government Code and a wildfire mitigation grant program pursuant to paragraph (4) of subdivision (a) of Section 91510 of the Public Resources Code.",
    "(2) (A) No later than December 1, 2029, the joint powers authority created pursuant to Section 8654.4 of the Government Code shall submit a report to the Legislature, in compliance with Section 9795 of the Government Code, detailing, to the extent data is available, the aggregate amount of funds distributed from the California Wildfire Mitigation Financial Assistance Program, and the number of individuals who accepted funds from the program who may be eligible to exclude the income pursuant to this section and Section 24308.10.",
    "(B) Notwithstanding Section 19542, the Franchise Tax Board may provide data related to amounts excluded from gross income pursuant to this section and Section 24308.10, requested by the joint powers authority, to the extent that data is available. Taxpayer information received by the joint powers authority pursuant to this section is subject to Section 19542.",
    "(3) No later than December 1, 2031, the Office of Emergency Services shall submit a report to the Legislature, in compliance with Section 9795 of the Government Code, detailing, to the extent data is available, the aggregate amount of funds distributed from a wildfire mitigation grant program pursuant to paragraph (4) of subdivision (a) of Section 91510 of the Public Resources Code and the number of individuals or entities who accepted funds from the program who may be eligible to exclude the income pursuant to this section and Section 24308.10.",
    "(d) This section shall remain in effect only until December 1, 2031, and as of that date is repealed."]
  -- CA:17139.2@RTC17139.2.2023555
  | .sec17139_2 =>
    ["(a) For taxable years beginning on or after January 1, 2020, and before January 1, 2028, gross income does not include any qualified amount received by a qualified taxpayer.",
    "(b) For purposes of this section:",
    "(1) “Qualified amount” means any amount received in settlement by a qualified taxpayer from a settlement entity in connection with the 2019 Kincade Fire.",
    "(2) “Qualified taxpayer” means any of the following:",
    "(A) Any taxpayer that owned real property located in the County of Sonoma during the 2019 Kincade Fire who paid or incurred expenses and received amounts from a settlement arising out of or pursuant to the 2019 Kincade Fire.",
    "(B) Any taxpayer that resided within the County of Sonoma during the 2019 Kincade Fire who paid or incurred expenses and received amounts from a settlement arising out of or pursuant to the 2019 Kincade Fire.",
    "(C) Any taxpayer that had a place of business within the County of Sonoma during the 2019 Kincade Fire who paid or incurred expenses and received amounts from a settlement arising out of or pursuant to the Kincade Fire.",
    "(3) “Settlement entity” means Pacific Gas and Electric Company or its subsidiary that is making the settlement payment to a qualified taxpayer.",
    "(c) The settlement entity shall provide, upon request by the Franchise Tax Board, documentation of the settlement payments in the form and manner requested by the Franchise Tax Board.",
    "(d) (1) For the purpose of complying with Section 41 in regards to the exclusion provided by this section and Section 24309.6, the Legislature finds and declares that the specific goal, purpose, and objective of the tax exclusion is to provide essential relief to individuals who have suffered injury, loss, inconvenience, and expenses resulting from the devastating 2019 Kincade Fire.",
    "(2) (A) On December 1, 2028, the Legislative Analyst’s Office shall deliver to the Legislature a written report that includes both of the following:",
    "(i) To the extent feasible, the estimated number of qualified taxpayers that excluded qualified amounts from gross income, as those terms are used in this section and Section 24309.6, as a result of the exclusion.",
    "(ii) The estimated aggregate amount of those settlement payments arising out of the 2019 Kincade Fire.",
    "(B) The report required by this paragraph shall be delivered to the Legislature in compliance with Section 9795 of the Government Code.",
    "(e) This section shall remain in effect only until December 1, 2028, and as of that date is repealed."]
  -- CA:17139.3@RTC17139.3.2023556
  | .sec17139_3 =>
    ["(a) For taxable years beginning on or after January 1, 2020, and before January 1, 2028, gross income does not include any qualified amount received by a qualified taxpayer.",
    "(b) For purposes of this section:",
    "(1) “Qualified amount” means any amount received in settlement by a qualified taxpayer from a settlement entity in connection with the 2020 Zogg Fire.",
    "(2) “Qualified taxpayer” means any of the following:",
    "(A) Any taxpayer that owned real property located in the County of Shasta or the County of Tehama during the 2020 Zogg Fire who paid or incurred expenses and received amounts from a settlement arising out of or pursuant to the 2020 Zogg Fire.",
    "(B) Any taxpayer that resided within the County of Shasta or the County of Tehama during the 2020 Zogg Fire who paid or incurred expenses and received amounts from a settlement arising out of or pursuant to the 2020 Zogg Fire.",
    "(C) Any taxpayer that had a place of business within the County of Shasta or the County of Tehama during the 2020 Zogg Fire who paid or incurred expenses and received amounts from a settlement arising out of or pursuant to the 2020 Zogg Fire.",
    "(3) “Settlement entity” means Pacific Gas and Electric Company or its subsidiary that is making the settlement payment to a qualified taxpayer.",
    "(c) The settlement entity shall provide, upon request by the Franchise Tax Board, documentation of the settlement payments in the form and manner requested by the Franchise Tax Board.",
    "(d) (1) For the purpose of complying with Section 41 in regards to the exclusion provided by this section and Section 24309.7, the Legislature finds and declares that the specific goal, purpose, and objective of the tax exclusion is to provide essential relief to individuals who have suffered injury, loss, inconvenience, and expenses resulting from the devastating 2020 Zogg Fire.",
    "(2) (A) On December 1, 2028, the Legislative Analyst’s Office shall deliver to the Legislature a written report that includes both of the following:",
    "(i) To the extent feasible, the estimated number of qualified taxpayers that excluded qualified amounts from gross income, as those terms are used in this section and Section 24309.7, as a result of the exclusion.",
    "(ii) The estimated aggregate amount of those settlement payments arising out of the 2020 Zogg Fire.",
    "(B) The report required by this paragraph shall be delivered to the Legislature in compliance with Section 9795 of the Government Code.",
    "(e) This section shall remain in effect only until December 1, 2028, and as of that date is repealed."]
  -- CA:17140.5@RTC17140.5.20043882
  | .sec17140_5 =>
    ["(a) Pursuant to Section 206 of the Servicemembers Civil Relief Act (50 U.S.C. Appen. Sec. 526), the period of a servicemember’s military service may not be included in computing any period limited by law, regulation, or order for the bringing of any action or proceeding under this part, Part 10.2 (commencing with Section 18401), or Part 11 (commencing with Section 23001), by or against the servicemember or the servicemember’s heirs, executors, administrators, or assigns.",
    "(b) Section 19521 is modified to provide that, pursuant to Section 207 of the Servicemembers Civil Relief Act (50 U.S.C. Appen. Sec. 527), the maximum rate of interest on any underpayment incurred by a servicemember, or the servicemember and the servicemember’s spouse jointly, before the servicemember enters military service may not bear interest at a rate in excess of 6 percent per year during the period of military service.",
    "(c) Pursuant to Section 511 of the Servicemembers Civil Relief Act (50 U.S.C. Appen. Sec. 571):",
    "(1) A servicemember not domiciled in this state does not become a resident of this state by reason of being present in this state solely in compliance with military orders.",
    "(2) Compensation for military service of a servicemember not domiciled in this state is not income for services performed or from sources within this state.",
    "(3) The military compensation of a servicemember not domiciled in this state may not be used to increase the tax liability imposed on other income of that servicemember or that servicemember’s spouse.",
    "(4) A Native American servicemember whose legal residence or domicile is a federal Indian reservation shall be treated as living on the federal Indian reservation and the compensation of that servicemember for military service shall be deemed to be income derived wholly from federal Indian reservation sources.",
    "(d) For purposes of this part and Part 10.2 (commencing with Section 18401), in the case of a servicemember not domiciled in this state, all of the following shall apply:",
    "(1) Compensation for military service shall not be included in any of the following:",
    "(A) Gross income of that servicemember or the spouse of that servicemember.",
    "(B) “Entire taxable income” for purposes of computing the tax imposed under subdivision (b) or (d) of Section 17041.",
    "(C) “Alternative minimum taxable income” for purposes of computing tax imposed under subparagraph (B) of paragraph (3) of subdivision (b) of Section 17062.",
    "(2) Paragraph (2) of subdivision (h) of Section 17024.5 is modified to provide that references to “adjusted gross income” for purposes of computing limitations based upon adjusted gross income, shall mean the amount required to be shown as adjusted gross income on the federal tax return for the same taxable year reduced by the amount of the compensation for military service for that taxable year of a servicemember not domiciled in this state.",
    "(e) (1) “Federal Indian reservation,” “servicemember,” “military service,” “period of military service,” and “compensation for military service” shall have the same meanings as applicable for purposes of the Servicemembers Civil Relief Act (50 U.S.C. Appen. Sec. 501 et seq.).",
    "(2) “Native American” has the same meaning as the term “Indian” for purposes of applying Section 511(e) of the Servicemembers Civil Relief Act (50 U.S.C. Appen. Sec. 571(e)) for federal purposes.",
    "(f) The amendments made to this section by the act adding this subdivision shall apply to any taxable year for which the period for making assessments or allowing a claim for refund or credit has not expired as of December 19, 2003."]
  -- CA:17142.5@RTC17142.5.199998724
  | .sec17142_5 =>
    ["(a) For purposes of the following provisions of the Internal Revenue Code, a qualified hazardous duty area shall be treated in the same manner as if it were a combat zone (as determined under Section 112 of the Internal Revenue Code):",
    "(1) Section 2 (a)(3) (relating to a special rule where a deceased spouse was in missing status).",
    "(2) Section 112 (relating to certain combat zone compensation of members of the Armed Forces).",
    "(3) Section 692 (relating to income taxes of members of Armed Forces upon death).",
    "(4) Section 7508 (relating to time for performing certain acts postponed by reason of service in combat zone).",
    "(b) “Qualified hazardous duty area” means Bosnia and Herzegovina, Croatia, or Macedonia, if, as of March 20, 1996, any member of the Armed Forces of the United States is entitled to special pay under Section 310 of Title 37 of the United States Code (relating to special pay; duty subject to hostile fire or imminent danger) for services performed in that country. “Qualified hazardous duty area” includes any country only during the period that entitlement is in effect. Solely for purposes of applying Section 7508 of the Internal Revenue Code, in the case of an individual who is performing services as part of Operation Joint Endeavor outside the United States while deployed away from the individual’s permanent duty station, the term “qualified hazardous duty area” includes, during the period for which that entitlement is in effect, any area in which those services are performed."]
  -- US:112
  | .secUS_112 =>
    ["Gross income does not include compensation received for active service as a member below the grade of commissioned officer in the Armed Forces of the United States for any month during any part of which such member—",
    "served in a combat zone, or",
    "was hospitalized as a result of wounds, disease, or injury incurred while serving in a combat zone; but this paragraph shall not apply for any month beginning more than 2 years after the date of the termination of combatant activities in such zone.",
    "With respect to service in the combat zone designated for purposes of the Vietnam conflict, paragraph (2) shall not apply to any month after January 1978.",
    "Gross income does not include so much of the compensation as does not exceed the maximum enlisted amount received for active service as a commissioned officer in the Armed Forces of the United States for any month during any part of which such officer—",
    "served in a combat zone, or",
    "was hospitalized as a result of wounds, disease, or injury incurred while serving in a combat zone; but this paragraph shall not apply for any month beginning more than 2 years after the date of the termination of combatant activities in such zone.",
    "With respect to service in the combat zone designated for purposes of the Vietnam conflict, paragraph (2) shall not apply to any month after January 1978.",
    "For purposes of this section—",
    "The term “commissioned officer” does not include a commissioned warrant officer.",
    "The term “combat zone” means any area which the President of the United States by Executive Order designates, for purposes of this section or corresponding provisions of prior income tax laws, as an area in which Armed Forces of the United States are or have engaged in combat.",
    "Service is performed in a combat zone only if performed on or after the date designated by the President by Executive Order as the date of the commencing of combatant activities in such zone, and on or before the date designated by the President by Executive Order as the date of the termination of combatant activities in such zone.",
    "The term “compensation” does not include pensions and retirement pay.",
    "The term “maximum enlisted amount” means, for any month, the sum of—",
    "the highest rate of basic pay payable for such month to any enlisted member of the Armed Forces of the United States at the highest pay grade applicable to enlisted members, and",
    "in the case of an officer entitled to special pay under section 310, or paragraph (1) or (3) of section 351(a), of title 37, United States Code, for such month, the amount of such special pay payable to such officer for such month.",
    "Gross income does not include compensation received for active service as a member of the Armed Forces of the United States for any month during any part of which such member is in a missing status (as defined in section 551(2) of title 37 , United States Code) during the Vietnam conflict as a result of such conflict, other than a period with respect to which it is officially determined under section 552(c) of such title 37 that he is officially absent from his post of duty without authority.",
    "Gross income does not include compensation received for active service as an employee for any month during any part of which such employee is in a missing status during the Vietnam conflict as a result of such conflict. For purposes of this paragraph, the terms “active service”, “employee”, and “missing status” have the respective meanings given to such terms by section 5561 of title 5 of the United States Code.",
    "For purposes of this subsection, the Vietnam conflict began February 28, 1961 , and ends on the date designated by the President by Executive order as the date of the termination of combatant activities in Vietnam. For purposes of this subsection, an individual is in a missing status as a result of the Vietnam conflict if immediately before such status began he was performing service in Vietnam or was performing service in Southeast Asia in direct support of military operations in Vietnam."]
  -- US:134
  | .secUS_134 =>
    ["Gross income shall not include any qualified military benefit.",
    "For purposes of this section—",
    "The term “qualified military benefit” means any allowance or in-kind benefit (other than personal use of a vehicle) which—",
    "is received by any member or former member of the uniformed services of the United States or any dependent of such member by reason of such member’s status or service as a member of such uniformed services, and",
    "was excludable from gross income on September 9, 1986 , under any provision of law, regulation, or administrative practice which was in effect on such date (other than a provision of this title).",
    "Notwithstanding any other provision of law, no benefit shall be treated as a qualified military benefit unless such benefit—",
    "is a benefit described in paragraph (1), or",
    "is excludable from gross income under this title without regard to any provision of law which is not contained in this title and which is not contained in a revenue Act.",
    "Except as provided in subparagraphs (B) and (C) and paragraphs (4) and (5), no modification or adjustment of any qualified military benefit after September 9, 1986 , shall be taken into account.",
    "Subparagraph (A) shall not apply to any adjustment to any qualified military benefit payable in cash which—",
    "is pursuant to a provision of law or regulation (as in effect on September 9, 1986 ), and",
    "is determined by reference to any fluctuation in cost, price, currency, or other similar index.",
    "Subparagraph (A) shall not apply to any adjustment to the amount of death gratuity payable under chapter 75 of title 10, United States Code, which is pursuant to a provision of law enacted after September 9, 1986 .",
    "For purposes of paragraph (1), such term includes any dependent care assistance program (as in effect on the date of the enactment of this paragraph) for any individual described in paragraph (1)(A).",
    "The term “qualified military benefit” includes a travel benefit provided under section 2613 of title 10 , United States Code (as in effect on the date of the enactment of this paragraph).",
    "The term “qualified military benefit” includes any bonus payment by a State or political subdivision thereof to any member or former member of the uniformed services of the United States or any dependent of such member only by reason of such member’s service in a combat zone (as defined in section 112(c)(2), determined without regard to the parenthetical)."]
  -- CA:17144@RTC17144.201535910
  | .sec17144 =>
    ["(a) Section 108(b)(2)(B) of the Internal Revenue Code, relating to general business credit, is modified by substituting “this part” in lieu of “Section 38 (relating to general business credit).”",
    "(b) Section 108(b)(2)(G) of the Internal Revenue Code, relating to foreign tax credit carryovers, shall not apply.",
    "(c) Section 108(b)(3)(B) of the Internal Revenue Code, relating to credit carryover reduction, is modified by substituting “11.1 cents” in lieu of “331/3 cents” in each place in which it appears. In the case where more than one credit is allowable under this part, the credits shall be reduced on a pro rata basis.",
    "(d) Section 108(g)(3)(B) of the Internal Revenue Code, relating to adjusted tax attributes, is modified by substituting “($9)” in lieu of “($3).”",
    "(e) (1) If a taxpayer makes an election for federal income tax purposes under Section 108(c) of the Internal Revenue Code, relating to treatment of discharge of qualified real property business indebtedness, a separate election shall not be allowed under paragraph (3) of subdivision (e) of Section 17024.5 and the federal election shall be binding for purposes of this part.",
    "(2) If a taxpayer has not made an election for federal income tax purposes under Section 108(c) of the Internal Revenue Code, relating to treatment of discharge of qualified real property business indebtedness, then the taxpayer shall not be allowed to make that election for purposes of this part.",
    "(f) Section 108(i) of the Internal Revenue Code, relating to deferral and ratable inclusion of income arising from business indebtedness discharged by the reacquisition of a debt instrument, shall not apply."]
  -- CA:17144.5@RTC17144.5.202523121
  | .sec17144_5 =>
    ["(a) (1) Section 108(a)(1)(E) of the Internal Revenue Code is modified to provide that the amount excluded from gross income shall not exceed five hundred thousand dollars ($500,000) (two hundred fifty thousand dollars ($250,000) in the case of a married individual filing a separate return).",
    "(2) Section 108(a)(1)(E) of the Internal Revenue Code is modified by substituting “before January 1, 2015,” in lieu of clauses (i) and (ii).",
    "(b) Section 108(h)(2) of the Internal Revenue Code is modified by substituting the phrase “(within the meaning of section 163(h)(3)(B), applied by substituting ‘$800,000 ($400,000’ for ‘$1,000,000 ($500,000’ in clause (ii) thereof)” for the phrase “(within the meaning of section 163(h)(3)(B), applied by substituting ‘$2,000,000 ($1,000,000’ for ‘$1,000,000 ($500,000’ in clause (ii) thereof)” contained therein.",
    "(c) This section shall apply to discharges of indebtedness occurring on or after January 1, 2007, and, notwithstanding any other law to the contrary, no penalties or interest shall be due with respect to the discharge of qualified principal residence indebtedness during the 2007 or 2009 taxable year regardless of whether or not the taxpayer reports the discharge on their return for the 2007 or 2009 taxable year.",
    "(d) The amendments made by Section 202 of the American Taxpayer Relief Act of 2012 (Public Law 112-240) to Section 108 of the Internal Revenue Code shall apply.",
    "(e) The changes made to this section by Section 1 of Chapter 152 of the Statutes of 2014 shall apply to discharges of indebtedness that occur on or after January 1, 2013, and before January 1, 2014, and, notwithstanding any other law, no penalties or interest shall be due with respect to the discharge of qualified principal residence indebtedness during the 2013 taxable year, regardless of whether the taxpayer reports the discharge on their income tax return for the 2013 taxable year."]
  -- CA:17144.8@RTC17144.8.202480120
  | .sec17144_8 =>
    ["(a) Section 108(f)(5) of the Internal Revenue Code, relating to discharges on account of death or disability, as added by Section 11031(a) of the federal Tax Cuts and Jobs Act (Public Law 115-97), shall apply except as otherwise provided.",
    "(b) Section 108(f)(5)(A) of the Internal Revenue Code, as added by Section 11031(a) of the federal Tax Cuts and Jobs Act (Public Law 115-97), is modified by substituting the phrase “after December 31, 2018,” in lieu of the phrase “after December 31, 2017, and before January 1, 2026.”",
    "(c) (1) For taxable years beginning on or after January 1, 2021, and before January 1, 2026, the amendments made by Section 9675(a) of the American Rescue Plan Act of 2021 (Public Law 117-2) to Section 108(f)(5) of the Internal Revenue Code, relating to the special rule for discharges in 2021 through 2025, shall apply.",
    "(2) (A) For purposes of complying with Section 41, as it pertains to this subdivision, the Legislature finds and declares as follows:",
    "(i) The specific goal, purpose, and objective of the exclusion is to provide financial relief to taxpayers with discharges of student loan debt.",
    "(ii) The performance indicators for the Legislature to use in determining if the exclusion has achieved this goal shall be the number of taxpayers excluding discharge of indebtedness income based on this subdivision, and the total dollar value of income so excluded.",
    "(B) The Legislative Analyst’s Office shall, no later than October 1, 2026, submit a report to the Legislature, in accordance with Section 9795 of the Government Code, that estimates the number of taxpayers with discharged student loan debt excluded from income, and estimates the total dollar value of the debt discharged, to the extent data is available."]
  -- CA:17145@RTC17145.20114902
  | .sec17145 =>
    ["(a) A regulated investment company, as defined in Section 851 of the Internal Revenue Code, relating to definition of regulated investment company, or series thereof, is qualified to pay exempt-interest dividends to its shareholders if, at the close of each quarter of its taxable year, at least 50 percent of the value of its total assets consists of obligations which, when held by an individual, the interest therefrom is exempt from taxation by this state.",
    "(b) For purposes of this section:",
    "(1) “Aggregate reported amount” means the aggregate amount of dividends reported by the company under paragraph (4) as exempt-interest dividends for the taxable year (including exempt-interest dividends paid after the close of the taxable year described in Section 855 of the Internal Revenue Code).",
    "(2) “Excess reported amount” means the excess of the aggregate reported amount over the exempt interest of the company for the taxable year.",
    "(3) “Exempt interest” means, with respect to any regulated investment company, the excess of the amount of interest received by it during its taxable year on obligations, interest on which, if held by an individual, is exempt from taxation by this state, over the amounts that, if it were treated as an individual, would be disallowed as deductions under Section 17280 of this part or Section 171(a)(2) of the Internal Revenue Code.",
    "(4) (A) Except as provided in subparagraph (B), “exempt-interest dividend” means any dividend or part thereof (other than a capital gain dividend) paid by a regulated investment company or series thereof and reported by the company as an exempt-interest dividend in written statements furnished to its shareholders.",
    "(B) If the aggregate reported amount with respect to the company for any taxable year exceeds the exempt interest of the company for such taxable year, an exempt-interest dividend is the excess of the reported exempt-interest dividend amount over the excess reported amount which is allocable to such reported exempt-interest dividend amount.",
    "(C) (i) Except as provided in clause (ii), the excess reported amount (if any) which is allocable to the reported exempt-interest dividend amount is that portion of the excess reported amount which bears the same ratio to the excess reported amount as the reported exempt-interest dividend amount bears to the aggregate reported amount.",
    "(ii) In the case of a taxable year which does not begin and end in the same calendar year, if the post-December reported amount equals or exceeds the excess reported amount for such taxable year, clause (i) shall be applied by substituting “post-December reported amount” for “aggregate reported amount” and no excess reported amount shall be allocated to any dividend paid on or before December 31 of such taxable year.",
    "(5) “Post-December reported amount” means the aggregate reported amount determined by taking into account only dividends paid after December 31 of the taxable year.",
    "(6) “Reported exempt-interest dividend amount” means the amount reported to its shareholders under paragraph (4) as an exempt-interest dividend.",
    "(7) “Series” means a segregated portfolio of assets, the beneficial interest in which is owned by the holders of a class or series of stock of the regulated investment company that is preferred over all other classes or series with respect to that portfolio of assets.",
    "(8) “Value” means, with respect to securities (other than those of majority-owned subsidiaries) for which market quotations are readily available, the market value of those securities; and with respect to other securities and assets, fair market value as determined in good faith by the board of directors or trustees, except that in the case of securities of majority-owned subsidiaries that are investment companies, as defined in the Investment Company Act of 1940, that fair value shall not exceed market value or asset value, whichever is higher.",
    "(c) An exempt-interest dividend shall be treated by recipients thereof as an item of interest excludable from income.",
    "(d) In the case of a qualified fund of funds, as defined in Section 852(g)(2) of the Internal Revenue Code, relating to fund of funds, that fund shall be qualified to pay tax-exempt dividends to its shareholders without regard to whether that fund satisfies the requirements of subdivision (a).",
    "(e) The amendments made to this section by the act adding this subdivision shall apply to taxable years beginning on or after December 23, 2010."]
  -- CA:17149@RTC17149.19946223
  | .sec17149 =>
    ["(a) Gross income does not include compensation or the fair market value of any other benefit, except salary or wages, received by an employee from an employer for participation in any ridesharing arrangement in California, including those specified in subdivision (b).",
    "(b) For purposes of this section, compensation or the fair market value of any other benefit received for participation in a ridesharing arrangement in California includes compensation or other benefit received for:",
    "(1) Commuting in a vanpool.",
    "(2) Commuting in a private commuter bus or buspool.",
    "(3) A transit pass for use by the employee or his or her dependents, other than transit passes for use by elementary and secondary school students who are dependents of the employee.",
    "(4) Commuting in a subscription taxipool.",
    "(5) Commuting in a carpool.",
    "(6) Free or subsidized parking.",
    "(7) An employee’s bicycling to or from his or her place of employment.",
    "(8) Commuting by ferry.",
    "(9) The use of an alternative transportation method, other than a method otherwise specified in this subdivision, that reduces the use of a motor vehicle by a single occupant to travel to or from that individual’s place of employment.",
    "(10) Travel to or from a telecommuting facility.",
    "(c) For purposes of this section:",
    "(1) “Vanpool” means seven or more persons commuting on a daily basis to and from work by means of a vehicle with a seating arrangement designed to carry 7 to 15 adults, including the driver, that is used to transport those persons who commute to and from work on a regular basis.",
    "(2) “Transit pass” means any purchase of transit rides that entitles the holder to any number of transit rides to and from the workplace, whether at a discount rate or the base fare rate.",
    "(3) “Transit” means transportation service for use by the general public that utilizes buses, railcars, or ferries with a seating capacity of 16 or more persons.",
    "(4) “Subscription taxipool” means a type of service in which employers or groups of employees contract with a public or private taxi operator to provide daily commuter service for a group of preassembled subscribers on a prepaid or daily fare basis following a relatively fixed route and schedule tailored to meet the needs of the subscribers.",
    "(5) “Ridesharing arrangement” means the transportation of persons in a motor vehicle where that transportation is incidental to another purpose of the driver. The term includes ridesharing arrangements known as carpools, vanpools, and buspools.",
    "(6) “Carpool” means two or more persons commuting on a daily basis to and from work by means of a vehicle with a seating arrangement designed to carry less than seven adults, including the driver.",
    "(7) “Buspool” means 16 or more persons commuting on a daily basis to and from work by means of a vehicle with a seating arrangement designed to carry more than 15 adult passengers.",
    "(8) “Private commuter bus” means a highway vehicle which meets all of the following criteria:",
    "(A) Has a seating capacity of at least seven adults, including the driver.",
    "(B) At least 50 percent of the mileage of which can be reasonably expected to be used for the purpose of transporting employees to and from work.",
    "(C) Is acquired by the taxpayer on or after the date of enactment of this section.",
    "(D) With respect to which the taxpayer makes an election under this paragraph on his or her return for the taxable year in which the vehicle is placed in service.",
    "(9) “Free or subsidized parking” means the benefit received from an employer for parking while participating in a ridesharing arrangement within California.",
    "(10) “Alternative commute program” means any alternative transportation method or program the purpose of which is to reduce the use of a motor vehicle by a single occupant to travel to and from that individual’s place of employment."]
  -- CA:17151@RTC17151.20001076
  | .sec17151 =>
    ["(a) Gross income of an employee does not include any amounts, not exceeding an aggregate amount of five thousand two hundred fifty dollars ($5,250) per calendar year, that is paid or incurred by the employer for educational assistance to the employee pursuant to an educational assistance program.",
    "(b) For purposes of this section, the following definitions shall apply:",
    "(1) “Educational assistance” means the payment by an employer of expenses incurred by or on behalf of an employee for the employee’s education, and includes, but is not limited to, payments for books, supplies, equipment, tuition, and fees, and similar payments. “Educational assistance” includes the provision by an employer of courses of instruction for an employee, including the provision of books, supplies, and equipment. “Educational assistance” does not include any payment for, or the provision of, any of the following:",
    "(A) Any tools or supplies that may be retained by the employee after completion of a course of instruction.",
    "(B) Any meals, lodging, or transportation.",
    "(C) Any course or education involving sports, games, or hobbies.",
    "(D) Any course or education taken at the graduate level of a kind normally taken by an individual pursuing a program leading to a law, business, medical, or other advanced academic or professional degree. This subparagraph applies only to any course or education taken at the graduate level beginning after June 30, 1996, and before January 1, 2000.",
    "(2) “Educational assistance program” means a separate written plan of an employer for the exclusive benefit of his or her employees to provide those employees with educational assistance. The program shall meet the following requirements:",
    "(A) The program benefits employees who qualify under a classification established by the employer and found by the Franchise Tax Board not to be discriminatory in favor of employees who are highly compensated employees (within the meaning of Section 414(q) of the Internal Revenue Code) or their dependents. For purposes of this subparagraph, there shall be excluded from consideration employees who are not included in the program and who are included in a unit of employees covered by an agreement that the Franchise Tax Board finds to be a collective bargaining agreement between employee representatives and one or more employers, if there is evidence that educational assistance benefits were the subject of good faith bargaining between the employee representatives and the employer or employers.",
    "(B) Not more than 5 percent of the amounts paid or incurred by the employer for educational assistance during the year may be provided for the class of individuals who are owners (or their spouses or dependents), each of whom, on any day of the year, owns more than 5 percent of the capital or profits interest in the employer.",
    "(C) The program does not provide eligible employees with a choice between educational assistance and other remuneration includable in gross income. For purposes of this section, the business practices of the employer, as well as the written program, shall be taken into account.",
    "(D) The program need not be funded.",
    "(E) Reasonable notification of the availability and terms of the program is provided to eligible employees.",
    "(3) “Employee” includes self-employed individuals within the meaning of Section 401(c)(1) of the Internal Revenue Code.",
    "(c) For purposes of this section:",
    "(1) Any individual who owns the entire interest in an unincorporated trade or business shall be treated as his or her own employee.",
    "(2) A partnership shall be treated as the employer of each partner who is an employee within the meaning of paragraph (3) of subdivision (b).",
    "(3) (A) An educational assistance program shall not be considered to fail to meet any of the requirements of paragraph (2) of subdivision (b) on the sole basis of either of the following:",
    "(i) Different utilization rates for the different types of educational assistance made available under the program.",
    "(ii) Successful completion or attainment of a particular course grade is required for or considered in determining reimbursement under the program.",
    "(B) This section shall not be construed to affect the deduction or inclusion in income of amounts that are paid or incurred or received as reimbursement for educational expenses under Section 117, 162, or 212 of the Internal Revenue Code.",
    "(d) No deduction or credit shall be allowed to the employee with respect to any amount that the employee excludes from income pursuant to this section.",
    "(e) Section 127 of the Internal Revenue Code shall not apply.",
    "(f) This section shall apply with respect to expenses relating to courses beginning after June 30, 1996."]
  -- US:127
  | .secUS_127 =>
    ["Gross income of an employee does not include amounts paid or expenses incurred by the employer for educational assistance to the employee if the assistance is furnished pursuant to a program which is described in subsection (b).",
    "If, but for this paragraph, this section would exclude from gross income more than $5,250 of educational assistance furnished to an individual during a calendar year, this section shall apply only to the first $5,250 of such assistance so furnished.",
    "For purposes of this section an educational assistance program is a separate written plan of an employer for the exclusive benefit of his employees to provide such employees with educational assistance. The program must meet the requirements of paragraphs (2) through (6) of this subsection.",
    "The program shall benefit employees who qualify under a classification set up by the employer and found by the Secretary not to be discriminatory in favor of employees who are highly compensated employees (within the meaning of section 414(q)) or their dependents. For purposes of this paragraph, there shall be excluded from consideration employees not included in the program who are included in a unit of employees covered by an agreement which the Secretary of Labor finds to be a collective bargaining agreement between employee representatives and one or more employers, if there is evidence that educational assistance benefits were the subject of good faith bargaining between such employee representatives and such employer or employers.",
    "Not more than 5 percent of the amounts paid or incurred by the employer for educational assistance during the year may be provided for the class of individuals who are shareholders or owners (or their spouses or dependents), each of whom (on any day of the year) owns more than 5 percent of the stock or of the capital or profits interest in the employer.",
    "A program must not provide eligible employees with a choice between educational assistance and other remuneration includible in gross income. For purposes of this section, the business practices of the employer (as well as the written program) will be taken into account.",
    "A program referred to in paragraph (1) is not required to be funded.",
    "Reasonable notification of the availability and terms of the program must be provided to eligible employees.",
    "For purposes of this section—",
    "The term “educational assistance” means—",
    "the payment, by an employer, of expenses incurred by or on behalf of an employee for education of the employee (including, but not limited to, tuition, fees, and similar payments, books, supplies, and equipment),",
    "the payment by an employer, whether paid to the employee or to a lender, of principal or interest on any qualified education loan (as defined in section 221(d)(1)) incurred by the employee for education of the employee, and",
    "the provision, by an employer, of courses of instruction for such employee (including books, supplies, and equipment),",
    "but does not include payment for, or the provision of, tools or supplies which may be retained by the employee after completion of a course of instruction, or meals, lodging, or transportation. The term “educational assistance” also does not include any payment for, or the provision of any benefits with respect to, any course or other education involving sports, games, or hobbies.",
    "The term “employee” includes, for any year, an individual who is an employee within the meaning of section 401(c)(1) (relating to self-employed individuals).",
    "An individual who owns the entire interest in an unincorporated trade or business shall be treated as his own employer. A partnership shall be treated as the employer of each partner who is an employee within the meaning of paragraph (2).",
    "Ownership of stock in a corporation shall be determined in accordance with the rules provided under subsections (d) and (e) of section 1563 (without regard to section 1563(e)(3)(C)).",
    "The interest of an employee in a trade or business which is not incorporated shall be determined in accordance with regulations prescribed by the Secretary, which shall be based on principles similar to the principles which apply in the case of subparagraph (A).",
    "An educational assistance program shall not be held or considered to fail to meet any requirements of subsection (b) merely because—",
    "of utilization rates for the different types of educational assistance made available under the program; or",
    "successful completion, or attaining a particular course grade, is required for or considered in determining reimbursement under the program.",
    "This section shall not be construed to affect the deduction or inclusion in income of amounts (not within the exclusion under this section) which are paid or incurred, or received as reimbursement, for educational expenses under section 117, 162 or 212.",
    "No deduction or credit shall be allowed to the employee under any other section of this chapter for any amount excluded from income by reason of this section.",
    "In the case of any taxable year beginning after 2026, both of the $5,250 amounts in subsection (a)(2) shall each be increased by an amount equal to—",
    "such dollar amount, multiplied by",
    "the cost-of-living adjustment determined under section 1(f)(3) for the calendar year in which the taxable year begins, determined by substituting “calendar year 2025” for “calendar year 2016” in subparagraph (A)(ii) thereof.",
    "If any increase under paragraph (1) is not a multiple of $50, such increase shall be rounded to the nearest multiple of $50.",
    "For reporting and recordkeeping requirements, see section 6039D."]
  -- US:117
  | .secUS_117 =>
    ["Gross income does not include any amount received as a qualified scholarship by an individual who is a candidate for a degree at an educational organization described in section 170(b)(1)(A)(ii).",
    "For purposes of this section—",
    "The term “qualified scholarship” means any amount received by an individual as a scholarship or fellowship grant to the extent the individual establishes that, in accordance with the conditions of the grant, such amount was used for qualified tuition and related expenses.",
    "For purposes of paragraph (1), the term “qualified tuition and related expenses” means—",
    "tuition and fees required for the enrollment or attendance of a student at an educational organization described in section 170(b)(1)(A)(ii), and",
    "fees, books, supplies, and equipment required for courses of instruction at such an educational organization.",
    "Except as provided in paragraph (2), subsections (a) and (d) shall not apply to that portion of any amount received which represents payment for teaching, research, or other services by the student required as a condition for receiving the qualified scholarship or qualified tuition reduction.",
    "Paragraph (1) shall not apply to any amount received by an individual under—",
    "the National Health Service Corps Scholarship Program under section 338A(g)(1)(A) of the Public Health Service Act,",
    "the Armed Forces Health Professions Scholarship and Financial Assistance program under subchapter I of chapter 105 of title 10, United States Code, or",
    "a comprehensive student work-learning-service program (as defined in section 448(e) of the Higher Education Act of 1965) operated by a work college (as defined in such section).",
    "Gross income shall not include any qualified tuition reduction.",
    "For purposes of this subsection, the term “qualified tuition reduction” means the amount of any reduction in tuition provided to an employee of an organization described in section 170(b)(1)(A)(ii) for the education (below the graduate level) at such organization (or another organization described in section 170(b)(1)(A)(ii)) of—",
    "such employee, or",
    "any person treated as an employee (or whose use is treated as an employee use) under the rules of section 132(h).",
    "Paragraph (1) shall apply with respect to any qualified tuition reduction provided with respect to any highly compensated employee only if such reduction is available on substantially the same terms to each member of a group of employees which is defined under a reasonable classification set up by the employer which does not discriminate in favor of highly compensated employees (within the meaning of section 414(q)). For purposes of this paragraph, the term “highly compensated employee” has the meaning given such term by section 414(q).",
    "",
    "In the case of the education of an individual who is a graduate student at an educational organization described in section 170(b)(1)(A)(ii) and who is engaged in teaching or research activities for such organization, paragraph (2) shall be applied as if it did not contain the phrase “(below the graduate level)”."]
  -- US:84
  | .secUS_84 =>
    ["If—",
    "any person transfers property to a political organization, and",
    "the fair market value of such property exceeds its adjusted basis,",
    "then for purposes of this chapter the transferor shall be treated as having sold such property to the political organization on the date of the transfer, and the transferor shall be treated as having realized an amount equal to the fair market value of such property on such date.",
    "In the case of a transfer of property to a political organization to which subsection (a) applies, the basis of such property in the hands of the political organization shall be the same as it would be in the hands of the transferor, increased by the amount of gain recognized to the transferor by reason of such transfer.",
    "For purposes of this section, the term “political organization” has the meaning given to such term by section 527(e)(1)."]
  -- US:121
  | .secUS_121 =>
    ["Gross income shall not include gain from the sale or exchange of property if, during the 5-year period ending on the date of the sale or exchange, such property has been owned and used by the taxpayer as the taxpayer’s principal residence for periods aggregating 2 years or more.",
    "The amount of gain excluded from gross income under subsection (a) with respect to any sale or exchange shall not exceed $250,000.",
    "In the case of a husband and wife who make a joint return for the taxable year of the sale or exchange of the property—",
    "Paragraph (1) shall be applied by substituting “$500,000” for “$250,000” if—",
    "either spouse meets the ownership requirements of subsection (a) with respect to such property;",
    "both spouses meet the use requirements of subsection (a) with respect to such property; and",
    "neither spouse is ineligible for the benefits of subsection (a) with respect to such property by reason of paragraph (3).",
    "If such spouses do not meet the requirements of subparagraph (A), the limitation under paragraph (1) shall be the sum of the limitations under paragraph (1) to which each spouse would be entitled if such spouses had not been married. For purposes of the preceding sentence, each spouse shall be treated as owning the property during the period that either spouse owned the property.",
    "Subsection (a) shall not apply to any sale or exchange by the taxpayer if, during the 2-year period ending on the date of such sale or exchange, there was any other sale or exchange by the taxpayer to which subsection (a) applied.",
    "In the case of a sale or exchange of property by an unmarried individual whose spouse is deceased on the date of such sale, paragraph (1) shall be applied by substituting “$500,000” for “$250,000” if such sale occurs not later than 2 years after the date of death of such spouse and the requirements of paragraph (2)(A) were met immediately before such date of death.",
    "Subsection (a) shall not apply to so much of the gain from the sale or exchange of property as is allocated to periods of nonqualified use.",
    "For purposes of subparagraph (A), gain shall be allocated to periods of nonqualified use based on the ratio which—",
    "the aggregate periods of nonqualified use during the period such property was owned by the taxpayer, bears to",
    "the period such property was owned by the taxpayer.",
    "For purposes of this paragraph—",
    "The term “period of nonqualified use” means any period (other than the portion of any period preceding January 1, 2009 ) during which the property is not used as the principal residence of the taxpayer or the taxpayer’s spouse or former spouse.",
    "The term “period of nonqualified use” does not include—",
    "any portion of the 5-year period described in subsection (a) which is after the last date that such property is used as the principal residence of the taxpayer or the taxpayer’s spouse,",
    "any period (not to exceed an aggregate period of 10 years) during which the taxpayer or the taxpayer’s spouse is serving on qualified official extended duty (as defined in subsection (d)(9)(C)) described in clause (i), (ii), or (iii) of subsection (d)(9)(A), and",
    "any other period of temporary absence (not to exceed an aggregate period of 2 years) due to change of employment, health conditions, or such other unforeseen circumstances as may be specified by the Secretary.",
    "For purposes of this paragraph—",
    "subparagraph (A) shall be applied after the application of subsection (d)(6), and",
    "subparagraph (B) shall be applied without regard to any gain to which subsection (d)(6) applies.",
    "In the case of a sale or exchange to which this subsection applies, the ownership and use requirements of subsection (a), and subsection (b)(3), shall not apply; but the dollar limitation under paragraph (1) or (2) of subsection (b), whichever is applicable, shall be equal to—",
    "the amount which bears the same ratio to such limitation (determined without regard to this paragraph) as",
    "the shorter of—",
    "the aggregate periods, during the 5-year period ending on the date of such sale or exchange, such property has been owned and used by the taxpayer as the taxpayer’s principal residence; or",
    "the period after the date of the most recent prior sale or exchange by the taxpayer to which subsection (a) applied and before the date of such sale or exchange, bears to",
    "2 years.",
    "This subsection shall apply to any sale or exchange if—",
    "subsection (a) would not (but for this subsection) apply to such sale or exchange by reason of—",
    "a failure to meet the ownership and use requirements of subsection (a), or",
    "subsection (b)(3), and",
    "such sale or exchange is by reason of a change in place of employment, health, or, to the extent provided in regulations, unforeseen circumstances.",
    "If a husband and wife make a joint return for the taxable year of the sale or exchange of the property, subsections (a) and (c) shall apply if either spouse meets the ownership and use requirements of subsection (a) with respect to such property.",
    "For purposes of this section, in the case of an unmarried individual whose spouse is deceased on the date of the sale or exchange of property, the period such unmarried individual owned and used such property shall include the period such deceased spouse owned and used such property before death.",
    "For purposes of this section—",
    "In the case of an individual holding property transferred to such individual in a transaction described in section 1041(a), the period such individual owns such property shall include the period the transferor owned the property.",
    "Solely for purposes of this section, an individual shall be treated as using property as such individual’s principal residence during any period of ownership while such individual’s spouse or former spouse is granted use of the property under a divorce or separation instrument.",
    "For purposes of this paragraph, the term “divorce or separation instrument” means—",
    "a decree of divorce or separate maintenance or a written instrument incident to such a decree,",
    "a written separation agreement, or",
    "a decree (not described in clause (i)) requiring a spouse to make payments for the support or maintenance of the other spouse.",
    "For purposes of this section, if the taxpayer holds stock as a tenant-stockholder (as defined in section 216) in a cooperative housing corporation (as defined in such section), then—",
    "the holding requirements of subsection (a) shall be applied to the holding of such stock, and",
    "the use requirements of subsection (a) shall be applied to the house or apartment which the taxpayer was entitled to occupy as such stockholder.",
    "For purposes of this section, the destruction, theft, seizure, requisition, or condemnation of property shall be treated as the sale of such property.",
    "In applying section 1033 (relating to involuntary conversions), the amount realized from the sale or exchange of property shall be treated as being the amount determined without regard to this section, reduced by the amount of gain not included in gross income pursuant to this section.",
    "If the basis of the property sold or exchanged is determined (in whole or in part) under section 1033(b) (relating to basis of property acquired through involuntary conversion), then the holding and use by the taxpayer of the converted property shall be treated as holding and use by the taxpayer of the property sold or exchanged.",
    "Subsection (a) shall not apply to so much of the gain from the sale of any property as does not exceed the portion of the depreciation adjustments (as defined in section 1250(b)(3)) attributable to periods after May 6, 1997 , in respect of such property.",
    "In the case of a taxpayer who—",
    "becomes physically or mentally incapable of self-care, and",
    "owns property and uses such property as the taxpayer’s principal residence during the 5-year period described in subsection (a) for periods aggregating at least 1 year,",
    "then the taxpayer shall be treated as using such property as the taxpayer’s principal residence during any time during such 5-year period in which the taxpayer owns the property and resides in any facility (including a nursing home) licensed by a State or political subdivision to care for an individual in the taxpayer’s condition.",
    "For purposes of this section—",
    "At the election of the taxpayer, this section shall not fail to apply to the sale or exchange of an interest in a principal residence by reason of such interest being a remainder interest in such residence, but this section shall not apply to any other interest in such residence which is sold or exchanged separately.",
    "Subparagraph (A) shall not apply to any sale to, or exchange with, any person who bears a relationship to the taxpayer which is described in section 267(b) or 707(b).",
    "At the election of an individual with respect to a property, the running of the 5-year period described in subsections (a) and (c)(1)(B) and paragraph (7) of this subsection with respect to such property shall be suspended during any period that such individual or such individual’s spouse is serving on qualified official extended duty—",
    "as a member of the uniformed services,",
    "as a member of the Foreign Service of the United States, or",
    "as an employee of the intelligence community.",
    "The 5-year period described in subsection (a) shall not be extended more than 10 years by reason of subparagraph (A).",
    "For purposes of this paragraph—",
    "The term “qualified official extended duty” means any extended duty while serving at a duty station which is at least 50 miles from such property or while residing under Government orders in Government quarters.",
    "The term “uniformed services” has the meaning given such term by section 101(a)(5) of title 10 , United States Code, as in effect on the date of the enactment of this paragraph.",
    "The term “member of the Foreign Service of the United States” has the meaning given the term “member of the Service” by paragraph (1), (2), (3), (4), or (5) of section 103 of the Foreign Service Act of 1980, as in effect on the date of the enactment of this paragraph.",
    "The term “employee of the intelligence community” means an employee (as defined by section 2105 of title 5 , United States Code) of—",
    "the Office of the Director of National Intelligence,",
    "the Central Intelligence Agency,",
    "the National Security Agency,",
    "the Defense Intelligence Agency,",
    "the National Geospatial-Intelligence Agency,",
    "the National Reconnaissance Office,",
    "any other office within the Department of Defense for the collection of specialized national intelligence through reconnaissance programs,",
    "any of the intelligence elements of the Army, the Navy, the Air Force, the Marine Corps, the Federal Bureau of Investigation, the Department of Treasury, the Department of Energy, and the Coast Guard,",
    "the Bureau of Intelligence and Research of the Department of State, or",
    "any of the elements of the Department of Homeland Security concerned with the analyses of foreign intelligence information.",
    "The term “extended duty” means any period of active duty pursuant to a call or order to such duty for a period in excess of 90 days or for an indefinite period.",
    "An election under subparagraph (A) with respect to any property may not be made if such an election is in effect with respect to any other property.",
    "An election under subparagraph (A) may be revoked at any time.",
    "If a taxpayer acquires property in an exchange with respect to which gain is not recognized (in whole or in part) to the taxpayer under subsection (a) or (b) of section 1031, subsection (a) shall not apply to the sale or exchange of such property by such taxpayer (or by any person whose basis in such property is determined, in whole or in part, by reference to the basis in the hands of such taxpayer) during the 5-year period beginning with the date of such acquisition.",
    "",
    "At the election of an individual with respect to a property, the running of the 5-year period described in subsections (a) and (c)(1)(B) and paragraph (7) of this subsection with respect to such property shall be suspended during any period that such individual or such individual’s spouse is serving outside the United States—",
    "on qualified official extended duty (as defined in paragraph (9)(C)) as an employee of the Peace Corps, or",
    "as an enrolled volunteer or volunteer leader under section 5 or 6 (as the case may be) of the Peace Corps Act ( 22 U.S.C. 2504 , 2505).",
    "For purposes of subparagraph (A), rules similar to the rules of subparagraphs (B) and (D) of paragraph (9) shall apply.",
    "This section shall not apply to any sale or exchange by an individual if the treatment provided by section 877(a)(1) applies to such individual.",
    "This section shall not apply to any sale or exchange with respect to which the taxpayer elects not to have this section apply.",
    "For purposes of this section, in the case of property the acquisition of which by the taxpayer resulted under section 1034 1 1 See References in Text note below. (as in effect on the day before the date of the enactment of this section) in the nonrecognition of any part of the gain realized on the sale or exchange of another residence, in determining the period for which the taxpayer has owned and used such property as the taxpayer’s principal residence, there shall be included the aggregate periods for which such other residence (and each prior residence taken into account under section 1223(6) 1 in determining the holding period of such property) had been so owned and used."]
  -- CA:17152@RTC17152.20101415
  | .sec17152 =>
    ["Section 121 of the Internal Revenue Code, relating to exclusion of gain from sale of principal residence, is modified as follows:",
    "(a) The two-year period in Section 121(a) of the Internal Revenue Code shall be reduced by the period of the taxpayer’s service, not to exceed 18 months, in the Peace Corps during the five-year period ending on the date of the sale or exchange.",
    "(b) If the taxpayer is prohibited from filing a joint return pursuant to Section 18521, Section 121(b)(2)(A) of the Internal Revenue Code shall nevertheless be treated as being satisfied if the taxpayer files a joint return for federal income tax purposes for the same taxable year. However, in no instance shall the total amount excludable from gross income under Section 121(a) of the Internal Revenue Code with respect to any sale or exchange exceed the maximum amount allowed by Section 121(b) of the Internal Revenue Code.",
    "(c) (1) If a taxpayer has, at any time, made an election for federal purposes under Section 121(f) of the Internal Revenue Code not to have Section 121 of the Internal Revenue Code apply to a sale or exchange, Section 121 of the Internal Revenue Code shall not apply to that sale or exchange for state purposes, a separate election for state purposes shall not be allowed under paragraph (3) of subdivision (e) of Section 17024.5, the federal election shall be binding for purposes of this part, and that election shall be treated as an election to include in gross income for purposes of this part all the gain from the sale or exchange of that property, including that amount which, but for that election, would have been excluded from income under Section 121(a) of the Internal Revenue Code for state purposes.",
    "(2) If a taxpayer fails to make an election for federal purposes under Section 121(f) of the Internal Revenue Code to not have Section 121 of the Internal Revenue Code apply to a sale or exchange, no election under Section 121(f) of the Internal Revenue Code shall be allowed for state purposes, Section 121 of the Internal Revenue Code shall apply to that sale or exchange for state purposes, and a separate election for state purposes shall not be allowed under paragraph (3) of subdivision (e) of Section 17024.5.",
    "(d) (1) If a taxpayer has, at any time, made an election for federal purposes under Section 312(d)(2) of the Taxpayer Relief Act of 1997 (Public Law 105-34), relating to sales before date of enactment, or Section 312(d)(4) of that act, relating to binding contracts, to not have the amendments made by Section 312 of the Taxpayer Relief Act of 1997 (Public Law 105-34) apply to a sale or exchange, the amendments made by the act adding this subdivision shall not apply to that sale or exchange, Sections 1, 4, and 6 of Chapter 610 of the Statutes of 1997 shall not apply to that sale or exchange, a separate election for state purposes shall not be allowed under paragraph (3) of subdivision (e) of Section 17024.5, and the federal election shall be binding for purposes of this part.",
    "(2) If a taxpayer fails to make an election for federal purposes under Section 312(d)(2) of the Taxpayer Relief Act of 1997 (Public Law 105-34), relating to sales before date of enactment, or Section 312(d)(4) of that act, relating to binding contracts, to not have the amendments made by Section 312 of the Taxpayer Relief Act of 1997 (Public Law 105-34) apply to a sale or exchange, an election under Section 312(d)(2) of the Taxpayer Relief Act of 1997 (Public Law 105-34), relating to sales before date of enactment, or Section 312(d)(4) of that act, relating to binding contracts, shall not be allowed for state purposes, the amendments made by the act adding this subdivision shall apply to that sale or exchange, Sections 1, 4, and 6 of Chapter 610 of the Statutes of 1997 shall apply to that sale or exchange, and a separate election for state purposes shall not be allowed under paragraph (3) of subdivision (e) of Section 17024.5.",
    "(e) (1) If a taxpayer has, at any time, made or revoked an election for federal purposes under Section 121(d)(9) of the Internal Revenue Code to suspend the running of the five-year period described in Sections 121(a), 121(c)(1)(B), and 121(d)(7) of the Internal Revenue Code, that election or revocation of election to suspend the five-year period under Section 121(d)(9) of the Internal Revenue Code shall be applicable for state purposes, a separate election or revocation of election for purposes of Section 121(d)(9) of the Internal Revenue Code may not be allowed under paragraph (3) of subdivision (e) of Section 17024.5, and the federal election or revocation of election shall be binding for purposes of this part.",
    "(2) If a taxpayer fails to make an election for federal purposes under Section 121(d)(9) of the Internal Revenue Code to suspend the running of the five-year period described in Sections 121(a), 121(c)(1)(B), and 121(d)(7) of the Internal Revenue Code, that five-year period may not be suspended under Section 121(d)(9) of the Internal Revenue Code for state purposes, and a separate election for state purposes shall not be allowed under paragraph (3) of subdivision (e) of Section 17024.5.",
    "(f) Section 121(d)(11) of the Internal Revenue Code, relating to property acquired from a decedent, shall not apply.",
    "(g) The amendments made by Section 417 of the Tax Relief and Health Care Act of 2006 (Public Law 109-432) to Section 121(d)(9) of the Internal Revenue Code, relating to uniformed services, foreign service, and intelligence community, shall apply to sales or exchanges that occur on or after January 1, 2010.",
    "(h) The amendments made by subdivision (a) of Section 7 of the Mortgage Forgiveness Debt Relief Act of 2007 (Public Law 110-142) to Section 121 of the Internal Revenue Code, relating to exclusion of gain from sale of principal residence, shall apply to sales or exchanges that occur on or after January 1, 2010."]
  -- CA:17201.3@RTC17201.3.20262369
  | .sec17201_3 =>
    ["(a) Section 215 of the Internal Revenue Code, relating to alimony, etc., payments, as it read on January 1, 2015, shall apply, except as otherwise provided.",
    "(b) Subdivision (a) shall not apply for any divorce or separation instrument executed after December 31, 2025, or for any divorce or separation instrument executed on or before December 31, 2025, and modified after that date, if the modification expressly provides that the amendments made by this subdivision apply to such modification."]
  -- CA:17203@RTC17203.19964731
  | .sec17203 =>
    ["For purposes of applying limitations on the deductions described in this section, any reference to “compensation” or “earned income” shall be a reference to the amount required to be used for purposes of limiting the deduction in computing federal income tax for the same taxable year.",
    "(a) The deduction allowed by Section 219 of the Internal Revenue Code.",
    "(b) The deductions allowed by Sections 162(l) and 404 of the Internal Revenue Code in the case of an individual who is an employee within the meaning of Section 401(c)(1) of the Internal Revenue Code."]
  -- CA:17204@RTC17204.202523130
  | .sec17204 =>
    ["(a) Section 165(h)(3) of the Internal Revenue Code, relating to special rules for losses in federally declared disasters, shall not apply.",
    "(b) Section 165(h)(5) of the Internal Revenue Code, relating to limitation for taxable years 2018 to 2025, shall not apply.",
    "(c) The amendments by Section 11028(c) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) to Section 165 of the Internal Revenue Code, relating to special rules for personal casualty losses related to 2016 major disaster, shall not apply.",
    "(d) The amendments made by Section 304 of Division EE of Title III of the Consolidated Appropriations Act, 2021 (Public Law 116-260) to Section 165(h) of the Internal Revenue Code, relating to qualified disaster-related personal casualty losses, shall not apply.",
    "(e) Section 2 of the Federal Disaster Tax Relief Act of 2023 (Public Law 118-148), relating to extension of rules for treatment of certain disaster-related personal casualty losses, shall not apply."]
  -- CA:17206@RTC17206.20101417
  | .sec17206 =>
    ["(a) For purposes of Section 17201, Section 170 of the Internal Revenue Code, relating to charitable, etc., contributions and gifts, shall be applied to allow a taxpayer to elect to treat any contribution described in subdivision (b) made in January 2005, as if that contribution was made on December 31, 2004, and not in January 2005.",
    "(b) A contribution is described in this subdivision if that contribution is a cash contribution made for the relief of victims in areas affected by the December 26, 2004, Indian Ocean tsunami for which a charitable contribution deduction is allowable under Section 17201."]
  -- CA:17207.14@RTC17207.14.20232851
  | .sec17207_14 =>
    ["(a) For taxable years beginning on or after January 1, 2014, and before January 1, 2029, Section 165(i) of the Internal Revenue Code, relating to disaster losses, shall be applicable to any loss sustained as a result of any disaster occurring in any city, county, or city and county in this state that is proclaimed by the Governor to be in a state of emergency.",
    "(b) (1) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code, relating to disaster losses, may be made on a return or amended return filed on or before the due date of the return, determined with regard to any extension of time for filing the return, for the taxable year in which the disaster occurred.",
    "(2) Notwithstanding Section 18572, this subdivision shall apply to any loss described in subdivision (a).",
    "(c) Unless specifically provided otherwise, any law, other than Section 17276, that suspends, defers, reduces, or otherwise diminishes the deduction of a net operating loss shall not apply to a net operating loss attributable to the loss described in subdivision (a).",
    "(d) (1) For purposes of complying with Section 41, as it applies to the deduction allowed by this section and Section 24347.14, the Legislature finds and declares as follows:",
    "(A) The specific goal, purpose, and objective of the deduction is to support taxpayers whose business or personal property is completely or partially destroyed due to a disaster.",
    "(B) The performance indicator for the Legislature to use in determining if the deduction achieves its stated purpose is the number of taxpayers allowed a deduction pursuant to this section or Section 24347.14.",
    "(2) (A) By May 1, 2025, and annually thereafter, the Franchise Tax Board shall submit a report to the Legislature, in accordance with Section 9795 of the Government Code, detailing the number of taxpayers allowed a deduction pursuant to this section and Section 24347.14.",
    "(B) The disclosure provisions of this paragraph shall be treated as an exception to Section 19542.",
    "(e) This section shall remain in effect only until December 1, 2029, and as of that date is repealed."]
  -- CA:17208.1@RTC17208.1.200152
  | .sec17208_1 =>
    ["(a) There shall be allowed as a deduction the amount of interest paid or incurred by a taxpayer during the taxable year on any loan or financed indebtedness obtained from a publicly owned utility company for the purpose of acquiring and installing any energy efficient product or equipment to a qualified residence located in this state.",
    "(b) For purposes of this section:",
    "(1) “Energy efficient product or equipment” means any product or equipment certified by a publicly owned utility company that will improve the energy efficiency, as defined by paragraph (2) of subdivision (a) of Section 399.4 of the Public Utilities Code, of a qualified residence on which the product or equipment is installed or applied.",
    "(2) “Energy efficient product or equipment” shall include, but not be limited to, heating, ventilation, air-conditioning, lighting, solar, advanced metering of energy usage, windows, insulation, zone heating products, and weatherization systems.",
    "(3) “Zone heating products” mean gas room heaters certified by the California Energy Commission or wood fueled stoves certified by the federal Environmental Protection Agency.",
    "(4) “Publicly owned utility company” has the same meaning as set forth in subdivision (d) of Section 9604 of the Public Utilities Code.",
    "(5) “Qualified residence” has the same meaning as set forth in Section 163(h)(4)(A) of the Internal Revenue Code.",
    "(6) “Publicly owned utility company loan or financial indebtedness” means any amount borrowed from a publicly owned utility company to finance the acquisition and installation of energy efficient products and equipment installed or applied to a qualified residence located in this state.",
    "(c) Any interest amount that is allowed as a deduction pursuant to this section (and the application of Section 17072) may not otherwise be allowed as a deduction for purposes of this part.",
    "(d) The publicly owned utility company shall issue a federal income tax Form 1098, or similar form, for the purpose of notifying the taxpayer of his or her eligibility for the deduction allowed by this section.",
    "(e) The deduction allowed by this section shall be in lieu of any credit allowed by this part for interest paid or incurred by the taxpayer in connection with the purchase of energy efficient equipment.",
    "(f) The Legislature finds and declares that many taxpayers may be unaware that they may deduct interest paid or incurred pursuant to this section. The Legislature further finds that it is important to inform taxpayers of this deduction. Therefore, it is the intent of the Legislature to encourage all publicly owned utility companies to inform their customers in writing that they may deduct interest paid or incurred pursuant to this section. It is the further intent of the Legislature to encourage all publicly owned utility companies that are unable to offer customer financing to acquire or install energy efficient products and equipment to inform their customers in writing that interest on a home equity or home improvement loan used to purchase energy efficient products and equipment may also be tax deductible.",
    "(g) It is the intent of the Legislature to inquire with the Internal Revenue Service as to whether the loan program administered by the Sacramento Municipal Utility District qualifies for an interest deduction in compliance with the Internal Revenue Code and the regulations thereunder."]
  -- CA:17209@RTC17209.20243419
  | .sec17209 =>
    ["(a) For each taxable year beginning on or after January 1, 2020, and before January 1, 2030, Section 280E of the Internal Revenue Code, relating to expenditures in connection with the illegal sale of drugs, shall not apply to the carrying on of any trade or business that is commercial cannabis activity by a licensee.",
    "(b) For purposes of this section, “commercial cannabis activity” and “licensee” shall have the same meanings as set forth in Division 10 (commencing with Section 26000) of the Business and Professions Code.",
    "(c) This section shall remain in effect only until December 1, 2030, and as of that date is repealed."]
  -- CA:17215@RTC17215.201535912
  | .sec17215 =>
    ["(a) Section 220(a) of the Internal Revenue Code, relating to deduction allowed, is modified to provide that the amount allowed as a deduction shall be an amount equal to the amount allowed to that individual as a deduction under Section 220 of the Internal Revenue Code, relating to medical savings accounts, on the federal income tax return filed for the same taxable year by that individual.",
    "(b) Section 220(f)(4) of the Internal Revenue Code, relating to additional tax on distributions not used for qualified medical expenses, is modified by substituting “12.5 percent” in lieu of “20 percent.”",
    "(c) The amendments made to this section by the act adding this subdivision shall apply to disbursements made during taxable years beginning on or after January 1, 2016."]
  -- CA:17225@RTC17225.202623610
  | .sec17225 =>
    ["(a) Section 163(h)(3)(E) of the Internal Revenue Code, relating to mortgage insurance premiums treated as interest, shall not apply.",
    "(b) Section 163(h)(3)(F) of the Internal Revenue Code, relating to special rules for taxable years 2018 to 2025, shall not apply.",
    "(c) Section 163(j) of the Internal Revenue Code, relating to limitation on business interest, shall not apply."]
  -- CA:17260@RTC17260.202623613
  | .sec17260 =>
    ["(a) No deduction, other than depreciation, shall be allowed for expenditures for tertiary injectants as provided by Section 193 of the Internal Revenue Code, relating to tertiary injectants.",
    "(b) Section 263(c) of the Internal Revenue Code, relating to intangible drilling and development costs in the case of oil and gas wells and geothermal wells, shall not apply to intangible drilling and development costs, in the case of oil and gas wells, paid or incurred on or after January 1, 2024."]
  -- CA:17270@RTC17270.202523140
  | .sec17270 =>
    ["(a) For purposes of Section 162(a)(2) of the Internal Revenue Code, relating to travel expenses, all of the following shall apply:",
    "(1) The place of residence of a member of the Legislature within the district represented shall be considered the tax home.",
    "(2) The provisions of Section 162(h) of the Internal Revenue Code, relating to state legislators’ travel expenses away from home, shall not be applied.",
    "(b) The provisions of Section 280C(a) of the Internal Revenue Code (relating to rule for employment credits) shall not apply.",
    "(c) The amendments made by Section 13206(d)(2)(A) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) to Section 280C(c) of the Internal Revenue Code, relating to credit for increasing research activities, shall not apply, except as otherwise provided.",
    "(d) Section 280C(c)(2)(B) of the Internal Revenue Code, as enacted pursuant to Section 13206(d)(2)(A) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97), is modified to refer to Section 17041 in lieu of Section 11(b) of the Internal Revenue Code."]
  -- CA:17271@RTC17271.202523141
  | .sec17271 =>
    ["(a) The amendments made to Section 162(m) of the Internal Revenue Code by Section 13601(e)(2) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97), relating to exception for binding contracts, shall apply, and is modified by substituting “March 31, 2019” for “November 2, 2017.”",
    "(b) Section 162(m)(3)(C) of the Internal Revenue Code, relating to covered employee, shall not apply."]
  -- CA:17275@RTC17275.198348829
  | .sec17275 =>
    ["In computing taxable income, no deduction shall be allowed for any of the following:",
    "(a) Abandonment fees paid under Section 51061 or 51093 of the Government Code.",
    "(b) Tax recoupment fees paid under Section 51142 of the Government Code."]
  -- CA:17276.21@RTC17276.21.202623619
  | .sec17276_21 =>
    ["(a) Notwithstanding Sections 17276.2, 17276.5, and 17276.6, as those sections read on November 30, 2014, and Sections 17276, 17276.1, 17276.4, and 17276.7, as well as Section 172 of the Internal Revenue Code, relating to net operating loss deduction, no net operating loss deduction shall be allowed for any taxable year beginning on or after January 1, 2008, and before January 1, 2012.",
    "(b) For any net operating loss or carryover of a net operating loss for which a deduction is denied by subdivision (a), the carryover period under Section 172 of the Internal Revenue Code shall be extended as follows:",
    "(1) By one year, for losses incurred in taxable years beginning on or after January 1, 2010, and before January 1, 2011.",
    "(2) By two years, for losses incurred in taxable years beginning on or after January 1, 2009, and before January 1, 2010.",
    "(3) By three years, for losses incurred in taxable years beginning on or after January 1, 2008, and before January 1, 2009.",
    "(4) By four years, for losses incurred in taxable years beginning before January 1, 2008.",
    "(c) Notwithstanding subdivision (a), a net operating loss deduction shall be allowed for carryback of a net operating loss attributable to a taxable year beginning on or after January 1, 2013, and before January 1, 2019.",
    "(d) The provisions of this section do not apply to the following taxpayers:",
    "(1) For a taxable year beginning on or after January 1, 2008, and before January 1, 2010, this section does not apply to a taxpayer with net business income of less than five hundred thousand dollars ($500,000) for the taxable year. For purposes of this paragraph, business income means:",
    "(A) Income from a trade or business, whether conducted by the taxpayer or by a passthrough entity owned directly or indirectly by the taxpayer. For purposes of this paragraph, the term “passthrough entity” means a partnership or an “S” corporation.",
    "(B) Income from rental activity.",
    "(C) Income attributable to a farming business.",
    "(2) For a taxable year beginning on or after January 1, 2010, and before January 1, 2012, this section does not apply to a taxpayer with modified adjusted gross income of less than three hundred thousand dollars ($300,000) for the taxable year. For purposes of this paragraph, “modified adjusted gross income” means the amount described in paragraph (2) of subdivision (h) of Section 17024.5, determined without regard to the deduction allowed under Section 172 of the Internal Revenue Code, relating to net operating loss deduction."]
  -- CA:17276.23@RTC17276.23.2022313
  | .sec17276_23 =>
    ["(a) Notwithstanding Sections 17276, 17276.1, 17276.4, 17276.7, and 17276.22, former Sections 17276.2, 17276.5, 17276.6, and 17276.20, and Section 172 of the Internal Revenue Code, a net operating loss deduction shall not be allowed for any taxable year beginning on or after January 1, 2020, and before January 1, 2022.",
    "(b) For any net operating loss or carryover of a net operating loss for which a deduction is denied by subdivision (a), the carryover period under Section 172 of the Internal Revenue Code shall be extended as follows:",
    "(1) By one year, for losses incurred in taxable years beginning on or after January 1, 2021, and before January 1, 2022.",
    "(2) By two years, for losses incurred in taxable years beginning on or after January 1, 2020, and before January 1, 2021.",
    "(3) By three years, for losses incurred in taxable years beginning before January 1, 2020.",
    "(c) This section shall not apply as follows:",
    "(1) For a taxable year beginning on or after January 1, 2020, and before January 1, 2022, this section shall not apply to a taxpayer with a net business income of less than one million dollars ($1,000,000) for the taxable year.",
    "(2) For a taxable year beginning on or after January 1, 2020, and before January 1, 2022, this section shall not apply to a taxpayer with a modified adjusted gross income of less than one million dollars ($1,000,000) for the taxable year.",
    "(d) For purposes of this section:",
    "(1) “Business income” means any of the following:",
    "(A) Income from a trade or business, whether conducted by the taxpayer or by a passthrough entity owned directly or indirectly by the taxpayer.",
    "(B) Income from rental activity.",
    "(C) Income attributable to a farming business.",
    "(2) “Modified adjusted gross income” means the amount described in paragraph (2) of subdivision (h) of Section 17024.5, determined without regard to the deduction allowed under Section 172 of the Internal Revenue Code, relating to net operating loss deduction.",
    "(3) “Passthrough entity” means a partnership or an S corporation.",
    "(e) The amendments made to this section by the act adding this subdivision shall be operative for taxable years beginning on or after January 1, 2022."]
  -- CA:17276.24@RTC17276.24.202623621
  | .sec17276_24 =>
    ["(a) Notwithstanding Sections 17276.2, 17276.5, and 17276.6, as those sections read on November 30, 2014, Section 17276.20, as that section read on December 31, 2015, Sections 17276, 17276.1, 17276.4, 17276.7, and 17276.22, and Section 172 of the Internal Revenue Code, relating to net operating loss deduction, a net operating loss deduction shall not be allowed for any taxable year beginning on or after January 1, 2024, and before January 1, 2027.",
    "(b) For any net operating loss or carryover of a net operating loss for which a deduction is denied by subdivision (a), the carryover period under Section 172 of the Internal Revenue Code shall be extended as follows:",
    "(1) By one year, for losses incurred in taxable years beginning on or after January 1, 2025, and before January 1, 2026.",
    "(2) By two years, for losses incurred in taxable years beginning on or after January 1, 2024, and before January 1, 2025.",
    "(3) By three years, for losses incurred in taxable years beginning before January 1, 2024.",
    "(c) For a taxable year beginning on or after January 1, 2024, and before January 1, 2027, this section shall not apply to a taxpayer that has either of the following:",
    "(1) Net business income of less than one million dollars ($1,000,000) for the taxable year.",
    "(2) Modified adjusted gross income of less than one million dollars ($1,000,000) for the taxable year.",
    "(d) For purposes of this section:",
    "(1) “Business income” means any of the following:",
    "(A) Income from a trade or business, whether conducted by the taxpayer or by a passthrough entity owned directly or indirectly by the taxpayer.",
    "(B) Income from rental activity.",
    "(C) Income attributable to a farming business.",
    "(2) “Modified adjusted gross income” means the amount described in paragraph (2) of subdivision (h) of Section 17024.5, determined without regard to the deduction allowed under Section 172 of the Internal Revenue Code, relating to net operating loss deduction.",
    "(3) “Passthrough entity” means a partnership or an “S” corporation.",
    "(e) (1) For taxable years beginning on or after January 1, 2025, and before January 1, 2026, this section shall not apply if, by May 14, 2025, the Director of Finance determines that General Fund money over the multiyear forecast is sufficient without the revenue impact of the net operating loss suspension and credit limitation, and pursuant to legislation in the annual Budget Act to not apply this section of law.",
    "(2) For taxable years beginning on or after January 1, 2026, and before January 1, 2027, this section shall not apply if, by May 14, 2026, the Director of Finance determines that General Fund money over the multiyear forecast is sufficient without the revenue impact of the net operating loss suspension and credit limitation, and pursuant to legislation in the annual Budget Act to not apply this section of law."]
  -- CA:17280@RTC17280.19889701
  | .sec17280 =>
    ["(a) No deduction shall be denied as provided by Section 265 of the Internal Revenue Code, relating to expenses and interest relating to tax-exempt income.",
    "(b) No deduction shall be allowed for any of the following:",
    "(1) Any amount otherwise allowable as a deduction which is allocable to one or more classes of income other than interest (whether or not any amount of income of that class or classes is received or accrued) wholly exempt from the taxes imposed by this part, or any amount otherwise allowable under Section 212 of the Internal Revenue Code (relating to expenses for production of income) which is allocable to interest (whether or not any amount of such interest is received or accrued) wholly exempt from the taxes imposed by this part.",
    "(2) Interest on indebtedness incurred or continued to purchase or carry obligations the interest on which is wholly exempt from the taxes imposed by this part. The proper apportionment and allocation of the deduction with respect to taxable and nontaxable income shall be determined under rules and regulations prescribed by the Franchise Tax Board.",
    "(3) Interest on indebtedness incurred or continued to purchase or carry shares of stock of a management company or series thereof which during the taxable year of the holder thereof distributes exempt-interest dividends.",
    "(c) For purposes of paragraph (2) of subdivision (b):",
    "(1) “Interest” includes any amount paid or incurred—",
    "(A) By any person making a short sale in connection with personal property used in that short sale, or",
    "(B) By any other person for the use of any collateral with respect to that short sale.",
    "(2) If—",
    "(A) The taxpayer provides cash as collateral for any short sale, and",
    "(B) The taxpayer receives no material earnings on that cash during the period of the sale,",
    "subparagraph (A) of paragraph (1) shall not apply to that short sale.",
    "(d) No deduction shall be denied under this section for interest on a mortgage on, or real property taxes on, the home of the taxpayer by reason of the receipt of an amount as either of the following:",
    "(1) A military housing allowance.",
    "(2) A parsonage allowance excludable from gross income under Section 107 of the Internal Revenue Code."]
  -- CA:17301.3@RTC17301.3.2004133
  | .sec17301_3 =>
    ["For purposes of this part, in the case of a nonresident or part-year resident, the term “California adjusted gross income” includes each of the following:",
    "(a) For any part of the taxable year during which the taxpayer was a resident of this state (as defined by Section 17014), all items of adjusted gross income, regardless of source.",
    "(b) For any part of the taxable year during which the taxpayer was not a resident of this state, adjusted gross income derived from sources within this state, determined in accordance with Article 9 (commencing with Section 17301) of Chapter 3 and Chapter 11 (commencing with Section 17951)."]
  -- CA:17302@RTC17302.202623623
  | .sec17302 =>
    ["(a) In the case of a nonresident or part-year resident, the deduction provided by Section 215 of the Internal Revenue Code, relating to alimony, etc., payments, as it read on January 1, 2015, shall be allowed in computing “taxable income of a nonresident or part-year resident” in the same ratio (not to exceed 1.00) that California adjusted gross income (as defined in Section 17301.3), computed without regard to the alimony deduction, bears to total adjusted gross income (as defined in Section 17301.4), computed without regard to the alimony deduction.",
    "(b) Subdivision (a) shall not apply for any divorce or separation instrument executed after December 31, 2025, or for any divorce or separation instrument executed on or before December 31, 2025, and modified after that date, if the modification expressly provides that the amendments made by this subdivision apply to such modification."]
  -- CA:17307@RTC17307.200192013
  | .sec17307 =>
    ["In the case of a nonresident or part-year resident, in computing “taxable income of a nonresident or part-year resident” under paragraph (1) of subdivision (i) of Section 17041, for purposes of computing limitations on the deductions described in this section, any reference to “compensation” or “earned income” shall be a reference to the amount of “compensation” or “earned income” required to be included in computing “California adjusted gross income” (as defined in Section 17301.3) for the same taxable year without regard to the limitation used pursuant to Section 17203 in computing “total adjusted gross income” (as defined in Section 17301.4) for that taxable year.",
    "(a) The deduction allowed by Section 219 of the Internal Revenue Code.",
    "(b) The deductions allowed by Sections 162(1) and 404 of the Internal Revenue Code in the case of an individual who is an employee within the meaning of Section 401(c)(1) of the Internal Revenue Code."]
  -- CA:17250@RTC17250.202623612
  | .sec17250 =>
    ["(a) Section 168 of the Internal Revenue Code, relating to accelerated cost recovery system, is modified as follows:",
    "(1) Any reference to “tax imposed by this chapter” in Section 168 of the Internal Revenue Code, relating to accelerated cost recovery system, means “net tax,” as defined in Section 17039.",
    "(2) Section 168(b)(3)(G) of the Internal Revenue Code shall not apply.",
    "(3) (A) Section 168(e)(3) of the Internal Revenue Code, relating to classification of certain property, is modified to provide that any grapevine, replaced in a vineyard in California in any taxable year beginning on or after January 1, 1992, as a direct result of a phylloxera infestation in that vineyard, or replaced in a vineyard in California in any taxable year beginning on or after January 1, 1997, as a direct result of Pierce’s disease in that vineyard, shall be “five-year property,” rather than “10-year property.”",
    "(B) Section 168(g)(3) of the Internal Revenue Code, relating to special rules for determining class life, is modified to provide that any grapevine, replaced in a vineyard in California in any taxable year beginning on or after January 1, 1992, as a direct result of a phylloxera infestation in that vineyard, or replaced in a vineyard in California in any taxable year beginning on or after January 1, 1997, as a direct result of Pierce’s disease in that vineyard, shall have a class life of 10 years.",
    "(C) Every taxpayer claiming a depreciation deduction with respect to grapevines as described in this paragraph shall obtain a written certification from an independent state-certified integrated pest management adviser, or a state agricultural commissioner or adviser, that specifies that the replanting was necessary to restore a vineyard infested with phylloxera or Pierce’s disease. The taxpayer shall retain the certification for future audit purposes.",
    "(4) Section 168(e)(3)(B)(vii) of the Internal Revenue Code shall not apply.",
    "(5) Section 168(e)(3)(B)(viii) of the Internal Revenue Code, shall not apply.",
    "(6) Section 168(e)(3)(E)(vii) of the Internal Revenue Code shall not apply.",
    "(7) Section 168(e)(6) of the Internal Revenue Code, relating to qualified improvement property, shall not apply.",
    "(8) Section 168(g) of the Internal Revenue Code, relating to alternative depreciation system for certain property, is modified as follows:",
    "(A) Section 168(g)(1)(F) of the Internal Revenue Code shall not apply.",
    "(B) Section 168(g)(1)(G) of the Internal Revenue Code shall not apply.",
    "(C) The amendments made by Section 13204(a) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) to Sections 168(g)(2)(C) and 168(g)(3)(B) of the Internal Revenue Code shall not apply.",
    "(D) Section 168(g)(8) of the Internal Revenue Code, relating to electing real property trade or business, shall not apply.",
    "(9) Section 168(i)(15)(D) of the Internal Revenue Code, relating to termination, is modified by substituting the phrase “December 31, 2007” for the phrase “December 31, 2025.”",
    "(10) Section 168(j) of the Internal Revenue Code, relating to property on Indian reservations, shall not apply.",
    "(11) Section 168(k) of the Internal Revenue Code, relating to special allowance for certain property, shall not apply.",
    "(12) Section 168(l) of the Internal Revenue Code, relating to qualified second-generation biofuel plant property, shall not apply.",
    "(13) Section 168(m) of the Internal Revenue Code, relating to special allowance for certain reuse and recycling property, shall not apply.",
    "(b) Section 169 of the Internal Revenue Code, relating to amortization of pollution control facilities, is modified as follows:",
    "(1) The deduction allowed by Section 169 of the Internal Revenue Code shall be allowed only with respect to facilities located in this state.",
    "(2) The “state certifying authority,” as defined in Section 169(d)(2) of the Internal Revenue Code, means the State Air Resources Board, in the case of air pollution, and the State Water Resources Control Board, in the case of water pollution."]
  -- CA:17250.5@RTC17250.5.20101420
  | .sec17250_5 =>
    ["(a) Section 167(g) of the Internal Revenue Code, relating to depreciation under income forecast method, shall be modified as follows:",
    "(1) Section 167(g)(2)(C) of the Internal Revenue Code is modified by substituting “Section 19521” for “Section 460(b)(7)” of the Internal Revenue Code.",
    "(2) Section 167(g)(5)(D) of the Internal Revenue Code is modified by substituting “Part 10.2 (commencing with Section 18401) (other than Section 19136)” for “Subtitle F (other than Sections 6654 and 6655).”",
    "(3) Section 167(g)(5)(E) of the Internal Revenue Code, relating to treatment of distribution costs, shall not apply.",
    "(4) Section 167(g)(7) of the Internal Revenue Code, relating to treatment of participations and residuals, shall not apply.",
    "(b) Section 167(h) of the Internal Revenue Code, relating to amortization of geological and geophysical expenditures, shall not apply."]
  -- CA:17255@RTC17255.202523139
  | .sec17255 =>
    ["(a) Section 179(b)(1) of the Internal Revenue Code, relating to dollar limitation, shall not apply and in lieu thereof, the aggregate cost which may be taken into account under Section 179(a) of the Internal Revenue Code for any taxable year shall not exceed twenty-five thousand dollars ($25,000).",
    "(b) Section 179(b)(2) of the Internal Revenue Code, relating to reduction in limitation, does not apply and in lieu thereof, the limitation under subdivision (a) for any taxable year shall be reduced, but not to below zero, by the amount by which the cost of Section 179 property, as defined in Section 179(d)(1) of the Internal Revenue Code, except as otherwise provided, placed in service during the taxable year exceeds two hundred thousand dollars ($200,000).",
    "(c) Section 179 of the Internal Revenue Code is modified to provide that the “aggregate amount disallowed” referred to in Section 179(b)(3)(B) of the Internal Revenue Code shall be computed under this part as it read on the date the property generating the amount disallowed was placed in service.",
    "(d) Section 179(c)(2) of the Internal Revenue Code, relating to elections, shall not apply.",
    "(e) Section 179(d)(1)(A)(ii) of the Internal Revenue Code does not apply.",
    "(f) Section 179(e) of the Internal Revenue Code, relating to special rules for qualified disaster assistance property, shall not apply.",
    "(g) The amendments made by Section 124 of the Consolidated Appropriations Act, 2016 (Public Law 114-113) to Section 179 of the Internal Revenue Code, relating to elections to expense certain depreciable business assets, shall not apply.",
    "(h) The amendments made by Section 13101 of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) to Section 179 of the Internal Revenue Code, relating to elections to expense certain depreciable business assets, shall not apply."]
  -- US:169
  | .secUS_169 =>
    ["Every person, at his election, shall be entitled to a deduction with respect to the amortization of the amortizable basis of any certified pollution control facility (as defined in subsection (d)), based on a period of 60 months. Such amortization deduction shall be an amount, with respect to each month of such period within the taxable year, equal to the amortizable basis of the pollution control facility at the end of such month divided by the number of months (including the month for which the deduction is computed) remaining in the period. Such amortizable basis at the end of the month shall be computed without regard to the amortization deduction for such month. The amortization deduction provided by this section with respect to any month shall be in lieu of the depreciation deduction with respect to such pollution control facility for such month provided by section 167. The 60-month period shall begin, as to any pollution control facility, at the election of the taxpayer, with the month following the month in which such facility was completed or acquired, or with the succeeding taxable year.",
    "The election of the taxpayer to take the amortization deduction and to begin the 60-month period with the month following the month in which the facility is completed or acquired, or with the taxable year succeeding the taxable year in which such facility is completed or acquired, shall be made by filing with the Secretary, in such manner, in such form, and within such time, as the Secretary may by regulations prescribe, a statement of such election.",
    "A taxpayer which has elected under subsection (b) to take the amortization deduction provided in subsection (a) may, at any time after making such election, discontinue the amortization deduction with respect to the remainder of the amortization period, such discontinuance to begin as of the beginning of any month specified by the taxpayer in a notice in writing filed with the Secretary before the beginning of such month. The depreciation deduction provided under section 167 shall be allowed, beginning with the first month as to which the amortization deduction does not apply, and the taxpayer shall not be entitled to any further amortization deduction under this section with respect to such pollution control facility.",
    "For purposes of this section—",
    "The term “certified pollution control facility” means a new identifiable treatment facility which is used, in connection with a plant or other property in operation before January 1, 1976 , to abate or control water or atmospheric pollution or contamination by removing, altering, disposing, storing, or preventing the creation or emission of pollutants, contaminants, wastes, or heat and which—",
    "the State certifying authority having jurisdiction with respect to such facility has certified to the Federal certifying authority as having been constructed, reconstructed, erected, or acquired in conformity with the State program or requirements for abatement or control of water or atmospheric pollution or contamination;",
    "the Federal certifying authority has certified to the Secretary (i) as being in compliance with the applicable regulations of Federal agencies and (ii) as being in furtherance of the general policy of the United States for cooperation with the States in the prevention and abatement of water pollution under the Federal Water Pollution Control Act, as amended ( 33 U.S.C. 466 et seq.), or in the prevention and abatement of atmospheric pollution and contamination under the Clean Air Act, as amended ( 42 U.S.C. 1857 et seq.); and",
    "does not significantly—",
    "increase the output or capacity, extend the useful life, or reduce the total operating costs of such plant or other property (or any unit thereof), or",
    "alter the nature of the manufacturing or production process or facility.",
    "The term “State certifying authority” means, in the case of water pollution, the State water pollution control agency as defined in section 13(a) of the Federal Water Pollution Control Act and, in the case of air pollution, the air pollution control agency as defined in section 302(b) of the Clean Air Act. The term “State certifying authority” includes any interstate agency authorized to act in place of a certifying authority of the State.",
    "The term “Federal certifying authority” means, in the case of water pollution, the Secretary of the Interior and, in the case of air pollution, the Secretary of Health and Human Services.",
    "For purposes of paragraph (1), the term “new identifiable treatment facility” includes only tangible property (not including a building and its structural components, other than a building which is exclusively a treatment facility) which is of a character subject to the allowance for depreciation provided in section 167, which is identifiable as a treatment facility, and which is property—",
    "the construction, reconstruction, or erection of which is completed by the taxpayer after December 31, 1968 , or",
    "acquired after December 31, 1968 , if the original use of the property commences with the taxpayer and commences after such date.",
    "In applying this section in the case of property described in clause (i) there shall be taken into account only that portion of the basis which is properly attributable to construction, reconstruction, or erection after December 31, 1968 .",
    "In the case of any facility described in paragraph (1) solely by reason of paragraph (5), subparagraph (A) shall be applied by substituting “ April 11, 2005 ” for “ December 31, 1968 ” each place it appears therein.",
    "In the case of any atmospheric pollution control facility which is placed in service after April 11, 2005 , and used in connection with an electric generation plant or other property which is primarily coal fired—",
    "paragraph (1) shall be applied without regard to the phrase “in operation before January 1, 1976 ”, and",
    "in the case of a facility placed in service in connection with a plant or other property placed in operation after December 31, 1975 , this section shall be applied by substituting “84” for “60” each place it appears in subsections (a) and (b).",
    "The Federal certifying authority shall not certify any property under subsection (d)(1)(B) to the extent it appears that by reason of profits derived through the recovery of wastes or otherwise in the operation of such property, its costs will be recovered over its actual useful life.",
    "For purposes of this section, the term “amortizable basis” means that portion of the adjusted basis (for determining gain) of a certified pollution control facility which may be amortized under this section.",
    "If a certified pollution control facility has a useful life (determined as of the first day of the first month for which a deduction is allowable under this section) in excess of 15 years, the amortizable basis of such facility shall be equal to an amount which bears the same ratio to the portion of the adjusted basis of such facility, which would be eligible for amortization but for the application of this subparagraph, as 15 bears to the number of years of useful life of such facility.",
    "The amortizable basis of a certified pollution control facility with respect to which an election under this section is in effect shall not be increased, for purposes of this section, for additions or improvements after the amortization period has begun.",
    "The depreciation deduction provided by section 167 shall, despite the provisions of subsection (a), be allowed with respect to the portion of the adjusted basis which is not the amortizable basis.",
    "",
    "In the case of property held by one person for life with remainder to another person, the deduction under this section shall be computed as if the life tenant were the absolute owner of the property and shall be allowable to the life tenant.",
    "For special rule with respect to certain gain derived from the disposition of property the adjusted basis of which is determined with regard to this section, see section 1245."]
  -- US:179
  | .secUS_179 =>
    ["A taxpayer may elect to treat the cost of any section 179 property as an expense which is not chargeable to capital account. Any cost so treated shall be allowed as a deduction for the taxable year in which the section 179 property is placed in service.",
    "The aggregate cost which may be taken into account under subsection (a) for any taxable year shall not exceed $2,500,000.",
    "The limitation under paragraph (1) for any taxable year shall be reduced (but not below zero) by the amount by which the cost of section 179 property placed in service during such taxable year exceeds $4,000,000.",
    "The amount allowed as a deduction under subsection (a) for any taxable year (determined after the application of paragraphs (1) and (2)) shall not exceed the aggregate amount of taxable income of the taxpayer for such taxable year which is derived from the active conduct by the taxpayer of any trade or business during such taxable year.",
    "The amount allowable as a deduction under subsection (a) for any taxable year shall be increased by the lesser of—",
    "the aggregate amount disallowed under subparagraph (A) for all prior taxable years (to the extent not previously allowed as a deduction by reason of this subparagraph), or",
    "the excess (if any) of—",
    "the limitation of paragraphs (1) and (2) (or if lesser, the aggregate amount of taxable income referred to in subparagraph (A)), over",
    "the amount allowable as a deduction under subsection (a) for such taxable year without regard to this subparagraph.",
    "For purposes of this paragraph, taxable income derived from the conduct of a trade or business shall be computed without regard to the deduction allowable under this section.",
    "In the case of a husband and wife filing separate returns for the taxable year—",
    "such individuals shall be treated as 1 taxpayer for purposes of paragraphs (1) and (2), and",
    "unless such individuals elect otherwise, 50 percent of the cost which may be taken into account under subsection (a) for such taxable year (before application of paragraph (3)) shall be allocated to each such individual.",
    "The cost of any sport utility vehicle for any taxable year which may be taken into account under this section shall not exceed $25,000.",
    "For purposes of subparagraph (A)—",
    "The term “sport utility vehicle” means any 4-wheeled vehicle—",
    "which is primarily designed or which can be used to carry passengers over public streets, roads, or highways (except any vehicle operated exclusively on a rail or rails),",
    "which is not subject to section 280F, and",
    "which is rated at not more than 14,000 pounds gross vehicle weight.",
    "Such term does not include any vehicle which—",
    "is designed to have a seating capacity of more than 9 persons behind the driver’s seat,",
    "is equipped with a cargo area of at least 6 feet in interior length which is an open area or is designed for use as an open area but is enclosed by a cap and is not readily accessible directly from the passenger compartment, or",
    "has an integral enclosure, fully enclosing the driver compartment and load carrying device, does not have seating rearward of the driver’s seat, and has no body section protruding more than 30 inches ahead of the leading edge of the windshield.",
    "In the case of any taxable year beginning after 2018 (2025 in the case of the dollar amounts in paragraphs (1) and (2)), the dollar amounts in paragraphs (1), (2), and (5)(A) shall each be increased by an amount equal to—",
    "such dollar amount, multiplied by",
    "the cost-of-living adjustment determined under section 1(f)(3) for the calendar year in which the taxable year begins, determined by substituting in subparagraph (A)(ii) thereof—",
    "in the case of amounts in paragraphs (1) and (2), “calendar year 2024” for “calendar year 2016”, and",
    "in the case of the amount in paragraph (5)(A), “calendar year 2017” for “calendar year 2016”.",
    "The amount of any increase under subparagraph (A) shall be rounded to the nearest multiple of $10,000 ($100 in the case of any increase in the amount under paragraph (5)(A)).",
    "An election under this section for any taxable year shall—",
    "specify the items of section 179 property to which the election applies and the portion of the cost of each of such items which is to be taken into account under subsection (a), and",
    "be made on the taxpayer’s return of the tax imposed by this chapter for the taxable year.",
    "Such election shall be made in such manner as the Secretary may by regulations prescribe.",
    "Any election made under this section, and any specification contained in any such election, may be revoked by the taxpayer with respect to any property, and such revocation, once made, shall be irrevocable.",
    "For purposes of this section, the term “section 179 property” means property—",
    "which is—",
    "tangible property (to which section 168 applies), or",
    "computer software (as defined in section 197(e)(3)(B)) which is described in section 197(e)(3)(A)(i) and to which section 167 applies,",
    "which is—",
    "section 1245 property (as defined in section 1245(a)(3)), or",
    "at the election of the taxpayer, qualified real property (as defined in subsection (e)), and",
    "which is acquired by purchase for use in the active conduct of a trade or business.",
    "Such term shall not include any property described in section 50(b) (other than paragraph (2) thereof).",
    "For purposes of paragraph (1), the term “purchase” means any acquisition of property, but only if—",
    "the property is not acquired from a person whose relationship to the person acquiring it would result in the disallowance of losses under section 267 or 707(b) (but, in applying section 267(b) and (c) for purposes of this section, paragraph (4) of section 267(c) shall be treated as providing that the family of an individual shall include only his spouse, ancestors, and lineal descendants),",
    "the property is not acquired by one component member of a controlled group from another component member of the same controlled group, and",
    "the basis of the property in the hands of the person acquiring it is not determined—",
    "in whole or in part by reference to the adjusted basis of such property in the hands of the person from whom acquired, or",
    "under section 1014(a) (relating to property acquired from a decedent).",
    "For purposes of this section, the cost of property does not include so much of the basis of such property as is determined by reference to the basis of other property held at any time by the person acquiring such property.",
    "This section shall not apply to estates and trusts.",
    "This section shall not apply to any section 179 property which is purchased by a person who is not a corporation and with respect to which such person is the lessor unless—",
    "the property subject to the lease has been manufactured or produced by the lessor, or",
    "the term of the lease (taking into account options to renew) is less than 50 percent of the class life of the property (as defined in section 168(i)(1)), and for the period consisting of the first 12 months after the date on which the property is transferred to the lessee the sum of the deductions with respect to such property which are allowable to the lessor solely by reason of section 162 (other than rents and reimbursed amounts with respect to such property) exceeds 15 percent of the rental income produced by such property.",
    "For purposes of subsection (b) of this section—",
    "all component members of a controlled group shall be treated as one taxpayer, and",
    "the Secretary shall apportion the dollar limitation contained in subsection (b)(1) among the component members of such controlled group in such manner as he shall by regulations prescribe.",
    "For purposes of paragraphs (2) and (6), the term “controlled group” has the meaning assigned to it by section 1563(a), except that, for such purposes, the phrase “more than 50 percent” shall be substituted for the phrase “at least 80 percent” each place it appears in section 1563(a)(1).",
    "In the case of a partnership, the limitations of subsection (b) shall apply with respect to the partnership and with respect to each partner. A similar rule shall apply in the case of an S corporation and its shareholders.",
    "No credit shall be allowed under section 38 with respect to any amount for which a deduction is allowed under subsection (a).",
    "The Secretary shall, by regulations, provide for recapturing the benefit under any deduction allowable under subsection (a) with respect to any property which is not used predominantly in a trade or business at any time.",
    "For purposes of this section, the term “qualified real property” means—",
    "any qualified improvement property described in section 168(e)(6), and",
    "any of the following improvements to nonresidential real property placed in service after the date such property was first placed in service:",
    "Roofs.",
    "Heating, ventilation, and air-conditioning property.",
    "Fire protection and alarm systems.",
    "Security systems."]
end TaxLaw.IncomeDeductionsTransferEventsLaw
