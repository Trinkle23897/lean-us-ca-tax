import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.IncomeDeductionsUnifiedEstateLaw
open Lean

inductive Code where
  | decedent2001
  | unused2010
  | value2051
  | file6018
  | due6075
  | gifts13301
  | pickup13302
  | mandate13303
  | multi13303
  | credit13304
  | earlier2012
  | deaths2013
  | country2014
  | residual2015
  | refund2016
  | title20501
  | cross20502
  | claimant20503
  | claimant20504
  | claimant20505
  | claimant20506
  | claimant20507
  | home20508
  | boat20508
  | occupy20509
  | payment20510
  | family20511
  | accrued20512
  | partial20513
  | threshold20514
  | both20541
  | who20542
  | owners20543
  | tenants20544
  | offset20561
  | waiver20562
  | time20563
  | priority20564
  | post20581
  | post20582
  | post20583
  | post20584
  | post20585
  | post20586
  | post20601
  | post20602
  | post20603
  | post20605
  | post20621
  | post20622
  | post20625
  | post20626
  | post20627
  | post20628
  | post20629
  | post20630
  | post20630_5
  | post20632
  | post20634
  | post20635
  | post20636
  | post20637
  | post20638
  | post20639
  | post20639_1
  | post20639_2
  | post20639_4
  | post20639_5
  | post20639_6
  | post20639_7
  | post20639_8
  | post20639_9
  | post20639_10
  | post20639_11
  | post20639_12
  | post20639_13
  | post20640
  | post20640_1
  | post20640_2
  | post20640_3
  | post20640_4
  | post20640_5
  | post20640_6
  | post20640_7
  | post20640_8
  | post20640_9
  | post20640_10
  | post20640_11
  | post20640_12
  | post20641
  | post20641_5
  | post20642
  | post20643
  | post20644
  | post20644_5
  | post20645
  | post20645_1
  | post20645_5
  | post20645_6
  | post20645_7
  | post20645_9
  | post20646
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .decedent2001 => "US:2001"
  | .unused2010 => "US:2010"
  | .value2051 => "US:2051"
  | .file6018 => "US:6018"
  | .due6075 => "US:6075"
  | .gifts13301 => "13301"
  | .pickup13302 => "13302"
  | .mandate13303 => "CA:13303@RTC13303.1982"
  | .multi13303 => "CA:13303@RTC13303.1982153515"
  | .credit13304 => "13304"
  | .earlier2012 => "US:2012"
  | .deaths2013 => "US:2013"
  | .country2014 => "US:2014"
  | .residual2015 => "US:2015"
  | .refund2016 => "US:2016"
  | .title20501 => "20501"
  | .cross20502 => "20502"
  | .claimant20503 => "20503"
  | .claimant20504 => "20504"
  | .claimant20505 => "20505"
  | .claimant20506 => "20506"
  | .claimant20507 => "20507"
  | .home20508 => "20508"
  | .boat20508 => "20508.1"
  | .occupy20509 => "20509"
  | .payment20510 => "20510"
  | .family20511 => "20511"
  | .accrued20512 => "20512"
  | .partial20513 => "20513"
  | .threshold20514 => "20514"
  | .both20541 => "20541"
  | .who20542 => "20542"
  | .owners20543 => "20543"
  | .tenants20544 => "20544"
  | .offset20561 => "20561"
  | .waiver20562 => "20562"
  | .time20563 => "20563"
  | .priority20564 => "20564"
  | .post20581 => "20581"
  | .post20582 => "20582"
  | .post20583 => "20583"
  | .post20584 => "20584"
  | .post20585 => "20585"
  | .post20586 => "20586"
  | .post20601 => "20601"
  | .post20602 => "20602"
  | .post20603 => "20603"
  | .post20605 => "20605"
  | .post20621 => "20621"
  | .post20622 => "20622"
  | .post20625 => "20625"
  | .post20626 => "20626"
  | .post20627 => "20627"
  | .post20628 => "20628"
  | .post20629 => "20629"
  | .post20630 => "20630"
  | .post20630_5 => "20630.5"
  | .post20632 => "20632"
  | .post20634 => "20634"
  | .post20635 => "20635"
  | .post20636 => "20636"
  | .post20637 => "20637"
  | .post20638 => "20638"
  | .post20639 => "20639"
  | .post20639_1 => "20639.1"
  | .post20639_2 => "20639.2"
  | .post20639_4 => "20639.4"
  | .post20639_5 => "20639.5"
  | .post20639_6 => "20639.6"
  | .post20639_7 => "20639.7"
  | .post20639_8 => "20639.8"
  | .post20639_9 => "20639.9"
  | .post20639_10 => "20639.10"
  | .post20639_11 => "20639.11"
  | .post20639_12 => "20639.12"
  | .post20639_13 => "20639.13"
  | .post20640 => "20640"
  | .post20640_1 => "20640.1"
  | .post20640_2 => "20640.2"
  | .post20640_3 => "20640.3"
  | .post20640_4 => "20640.4"
  | .post20640_5 => "20640.5"
  | .post20640_6 => "20640.6"
  | .post20640_7 => "20640.7"
  | .post20640_8 => "20640.8"
  | .post20640_9 => "20640.9"
  | .post20640_10 => "20640.10"
  | .post20640_11 => "20640.11"
  | .post20640_12 => "20640.12"
  | .post20641 => "20641"
  | .post20641_5 => "20641.5"
  | .post20642 => "20642"
  | .post20643 => "20643"
  | .post20644 => "20644"
  | .post20644_5 => "20644.5"
  | .post20645 => "20645"
  | .post20645_1 => "20645.1"
  | .post20645_5 => "20645.5"
  | .post20645_6 => "20645.6"
  | .post20645_7 => "20645.7"
  | .post20645_9 => "20645.9"
  | .post20646 => "20646"

def Code.words : Code → List String
  -- US:2001
  | .decedent2001 =>
    ["A tax is hereby imposed on the transfer of the taxable estate of every decedent who is a citizen or resident of the United States.",
    "The tax imposed by this section shall be the amount equal to the excess (if any) of—",
    "a tentative tax computed under subsection (c) on the sum of—",
    "the amount of the taxable estate, and",
    "the amount of the adjusted taxable gifts, over",
    "the aggregate amount of tax which would have been payable under chapter 12 with respect to gifts made by the decedent after December 31, 1976 , if the modifications described in subsection (g) had been applicable at the time of such gifts.",
    "For purposes of paragraph (1)(B), the term “adjusted taxable gifts” means the total amount of the taxable gifts (within the meaning of section 2503) made by the decedent after December 31, 1976 , other than gifts which are includible in the gross estate of the decedent.",
    "If the amount with respect to which the tentative tax to be computed is: The tentative tax is: Not over $10,000 18 percent of such amount. Over $10,000 but not over $20,000 $1,800, plus 20 percent of the excess of such amount over $10,000. Over $20,000 but not over $40,000 $3,800, plus 22 percent of the excess of such amount over $20,000. Over $40,000 but not over $60,000 $8,200 plus 24 percent of the excess of such amount over $40,000. Over $60,000 but not over $80,000 $13,000, plus 26 percent of the excess of such amount over $60,000. Over $80,000 but not over $100,000 $18,200, plus 28 percent of the excess of such amount over $80,000. Over $100,000 but not over $150,000 $23,800, plus 30 percent of the excess of such amount over $100,000. Over $150,000 but not over $250,000 $38,800, plus 32 percent of the excess of such amount over $150,000. Over $250,000 but not over $500,000 $70,800, plus 34 percent of the excess of such amount over $250,000. Over $500,000 but not over $750,000 $155,800, plus 37 percent of the excess of such amount over $500,000. Over $750,000 but not over $1,000,000 $248,300, plus 39 percent of the excess of such amount over $750,000. Over $1,000,000 $345,800, plus 40 percent of the excess of such amount over $1,000,000.",
    "For purposes of subsection (b)(2), if—",
    "the decedent was the donor of any gift one-half of which was considered under section 2513 as made by the decedent’s spouse, and",
    "the amount of such gift is includible in the gross estate of the decedent,",
    "any tax payable by the spouse under chapter 12 on such gift (as determined under section 2012(d)) shall be treated as a tax payable with respect to a gift made by the decedent.",
    "If—",
    "the decedent’s spouse was the donor of any gift one-half of which was considered under section 2513 as made by the decedent, and",
    "the amount of such gift is includible in the gross estate of the decedent’s spouse by reason of section 2035,",
    "such gift shall not be included in the adjusted taxable gifts of the decedent for purposes of subsection (b)(1)(B), and the aggregate amount determined under subsection (b)(2) shall be reduced by the amount (if any) determined under subsection (d) which was treated as a tax payable by the decedent’s spouse with respect to such gift.",
    "If the time has expired under section 6501 within which a tax may be assessed under chapter 12 (or under corresponding provisions of prior laws) on—",
    "the transfer of property by gift made during a preceding calendar period (as defined in section 2502(b)); or",
    "an increase in taxable gifts required under section 2701(d),",
    "the value thereof shall, for purposes of computing the tax under this chapter, be the value as finally determined for purposes of chapter 12.",
    "For purposes of paragraph (1), a value shall be treated as finally determined for purposes of chapter 12 if—",
    "the value is shown on a return under such chapter and such value is not contested by the Secretary before the expiration of the time referred to in paragraph (1) with respect to such return;",
    "in a case not described in subparagraph (A), the value is specified by the Secretary and such value is not timely contested by the taxpayer; or",
    "the value is determined by a court or pursuant to a settlement agreement with the Secretary.",
    "For purposes of subparagraph (A), the value of an item shall be treated as shown on a return if the item is disclosed in the return, or in a statement attached to the return, in a manner adequate to apprise the Secretary of the nature of such item.",
    "For purposes of applying subsection (b)(2) with respect to 1 or more gifts, the rates of tax under subsection (c) in effect at the decedent’s death shall, in lieu of the rates of tax in effect at the time of such gifts, be used both to compute—",
    "the tax imposed by chapter 12 with respect to such gifts, and",
    "the credit allowed against such tax under section 2505, including in computing—",
    "the applicable credit amount under section 2505(a)(1), and",
    "the sum of the amounts allowed as a credit for all preceding periods under section 2505(a)(2).",
    "The Secretary shall prescribe such regulations as may be necessary or appropriate to carry out this section with respect to any difference between—",
    "the basic exclusion amount under section 2010(c)(3) applicable at the time of the decedent’s death, and",
    "the basic exclusion amount under such section applicable with respect to any gifts made by the decedent."]
  -- US:2010
  | .unused2010 =>
    ["A credit of the applicable credit amount shall be allowed to the estate of every decedent against the tax imposed by section 2001.",
    "The amount of the credit allowable under subsection (a) shall be reduced by an amount equal to 20 percent of the aggregate amount allowed as a specific exemption under section 2521 (as in effect before its repeal by the Tax Reform Act of 1976) with respect to gifts made by the decedent after September 8, 1976 .",
    "For purposes of this section, the applicable credit amount is the amount of the tentative tax which would be determined under section 2001(c) if the amount with respect to which such tentative tax is to be computed were equal to the applicable exclusion amount.",
    "For purposes of this subsection, the applicable exclusion amount is the sum of—",
    "the basic exclusion amount, and",
    "in the case of a surviving spouse, the deceased spousal unused exclusion amount.",
    "For purposes of this subsection, the basic exclusion amount is $15,000,000.",
    "In the case of any decedent dying in a calendar year after 2026, the dollar amount in subparagraph (A) shall be increased by an amount equal to—",
    "such dollar amount, multiplied by",
    "the cost-of-living adjustment determined under section 1(f)(3) for such calendar year by substituting “calendar year 2025” for “calendar year 2016” in subparagraph (A)(ii) thereof.",
    "If any amount as adjusted under the preceding sentence is not a multiple of $10,000, such amount shall be rounded to the nearest multiple of $10,000.",
    "For purposes of this subsection, with respect to a surviving spouse of a deceased spouse dying after December 31, 2010 , the term “deceased spousal unused exclusion amount” means the lesser of—",
    "the basic exclusion amount, or",
    "the excess of—",
    "the applicable exclusion amount of the last such deceased spouse of such surviving spouse, over",
    "the amount with respect to which the tentative tax is determined under section 2001(b)(1) on the estate of such deceased spouse.",
    "A deceased spousal unused exclusion amount may not be taken into account by a surviving spouse under paragraph (2) unless the executor of the estate of the deceased spouse files an estate tax return on which such amount is computed and makes an election on such return that such amount may be so taken into account. Such election, once made, shall be irrevocable. No election may be made under this subparagraph if such return is filed after the time prescribed by law (including extensions) for filing such return.",
    "Notwithstanding any period of limitation in section 6501, after the time has expired under section 6501 within which a tax may be assessed under chapter 11 or 12 with respect to a deceased spousal unused exclusion amount, the Secretary may examine a return of the deceased spouse to make determinations with respect to such amount for purposes of carrying out this subsection.",
    "The Secretary shall prescribe such regulations as may be necessary or appropriate to carry out this subsection.",
    "The amount of the credit allowed by subsection (a) shall not exceed the amount of the tax imposed by section 2001."]
  -- US:2051
  | .value2051 =>
    ["For purposes of the tax imposed by section 2001, the value of the taxable estate shall be determined by deducting from the value of the gross estate the deductions provided for in this part."]
  -- US:6018
  | .file6018 =>
    ["In all cases where the gross estate at the death of a citizen or resident exceeds the basic exclusion amount in effect under section 2010(c) for the calendar year which includes the date of death, the executor shall make a return with respect to the estate tax imposed by subtitle B.",
    "In the case of the estate of every nonresident not a citizen of the United States if that part of the gross estate which is situated in the United States exceeds $60,000, the executor shall make a return with respect to the estate tax imposed by subtitle B.",
    "The amount applicable under paragraph (1) and the amount set forth in paragraph (2) shall each be reduced (but not below zero) by the sum of—",
    "the amount of the adjusted taxable gifts (within the meaning of section 2001(b)) made by the decedent after December 31, 1976 , plus",
    "the aggregate amount allowed as a specific exemption under section 2521 (as in effect before its repeal by the Tax Reform Act of 1976) with respect to gifts made by the decedent after September 8, 1976 .",
    "If the executor is unable to make a complete return as to any part of the gross estate of the decedent, he shall include in his return a description of such part and the name of every person holding a legal or beneficial interest therein. Upon notice from the Secretary such person shall in like manner make a return as to such part of the gross estate."]
  -- US:6075
  | .due6075 =>
    ["Returns made under section 6018(a) (relating to estate taxes) shall be filed within 9 months after the date of the decedent’s death.",
    "Returns made under section 6019 (relating to gift taxes) shall be filed on or before the 15th day of April following the close of the calendar year.",
    "Any extension of time granted the taxpayer for filing the return of income taxes imposed by subtitle A for any taxable year which is a calendar year shall be deemed to be also an extension of time granted the taxpayer for filing the return under section 6019 for such calendar year.",
    "Notwithstanding paragraphs (1) and (2), the time for filing the return made under section 6019 for the calendar year which includes the date of death of the donor shall not be later than the time (including extensions) for filing the return made under section 6018 (relating to estate tax returns) with respect to such donor."]
  -- CA:13301@RTC13301.1982
  | .gifts13301 =>
    ["Neither the state nor any political subdivision of the state shall impose any gift, inheritance, succession, legacy, income, or estate tax, or any other tax, on gifts or on the estate or inheritance of any person or on or by reason of any transfer occurring by reason of a death."]
  -- CA:13302@RTC13302.1982
  | .pickup13302 =>
    ["Notwithstanding the provisions of Section 13301, whenever a federal estate tax is payable to the United States, there is hereby imposed a California estate tax equal to the portion, if any, of the maximum allowable amount of the Credit for State Death Taxes, allowable under the applicable federal estate tax law, which is attributable to property located in the State of California. However, in no event shall the estate tax hereby imposed result in a total death tax liability to the State of California and the United States in excess of the death tax liability to the United States which would result if this section were not in effect."]
  -- CA:13303@RTC13303.1982
  | .mandate13303 =>
    ["The Legislature shall provide for the collection and administration of the tax imposed by Section 13302."]
  -- CA:13303@RTC13303.1982153515
  | .multi13303 =>
    ["In a case where a decedent leaves property having a situs in this state, and leaves other property having a situs in another state, or other states, the portion of the maximum state death tax credit allowable against the federal estate tax on the total estate by the federal estate tax law which is attributable to the property having a situs in California shall be determined in the following manner:",
    "(a) For the purpose of apportioning the maximum state death tax credit, the gross value of the property shall be that value finally determined for federal estate tax purposes.",
    "(b) The maximum state death tax credit allowable shall be multiplied by the percentage which the gross value of property having a situs in California bears to the gross value of the entire estate subject to federal estate tax.",
    "(c) The product determined pursuant to subdivision (b) shall be the portion of the maximum state death tax credit allowable which is attributable to property having a situs in California."]
  -- CA:13304@RTC13304.20003632
  | .credit13304 =>
    ["In a case where the gross estate of a decedent includes property having a situs in this state, and includes other property having a situs in another state, or other states, the portion of the maximum state death tax credit allowable against the federal estate tax on the total estate by the federal estate tax law that is attributable to the property having a situs in California shall be determined in the following manner:",
    "(a) For the purpose of apportioning the maximum state death tax credit, the gross value of the property shall be that value finally determined for federal estate tax purposes.",
    "(b) The maximum state death tax credit allowable shall be multiplied by the percentage which the gross value of property having a situs in California bears to the gross value of the entire estate subject to federal estate tax.",
    "(c) The product determined pursuant to subdivision (b) shall be the portion of the maximum state death tax credit allowable that is attributable to property having a situs in California."]
  -- US:2012
  | .earlier2012 =>
    ["If a tax on a gift has been paid under chapter 12 (sec. 2501 and following), or under corresponding provisions of prior laws, and thereafter on the death of the donor any amount in respect of such gift is required to be included in the value of the gross estate of the decedent for purposes of this chapter, then there shall be credited against the tax imposed by section 2001 the amount of the tax paid on a gift under chapter 12, or under corresponding provisions of prior laws, with respect to so much of the property which constituted the gift as is included in the gross estate, except that the amount of such credit shall not exceed an amount which bears the same ratio to the tax imposed by section 2001 (after deducting from such tax the unified credit provided by section 2010) as the value (at the time of the gift or at the time of the death, whichever is lower) of so much of the property which constituted the gift as is included in the gross estate bears to the value of the entire gross estate reduced by the aggregate amount of the charitable and marital deductions allowed under sections 2055, 2056, and 2106(a)(2).",
    "In applying, with respect to any gift, the ratio stated in subsection (a), the value at the time of the gift or at the time of the death, referred to in such ratio, shall be reduced—",
    "by such amount as will properly reflect the amount of such gift which was excluded in determining (for purposes of section 2503(a)), or of corresponding provisions of prior laws, the total amount of gifts made during the calendar quarter (or calendar year if the gift was made before January 1, 1971 ) in which the gift was made;",
    "if a deduction with respect to such gift is allowed under section 2056(a) (relating to marital deduction), then by the amount of such value, reduced as provided in paragraph (1); and",
    "if a deduction with respect to such gift is allowed under sections 2055 or 2106(a)(2) (relating to charitable deduction), then by the amount of such value, reduced as provided in paragraph (1) of this subsection.",
    "Where the decedent was the donor of the gift but, under the provisions of section 2513, or corresponding provisions of prior laws, the gift was considered as made one-half by his spouse—",
    "the term “the amount of the tax paid on a gift under chapter 12”, as used in subsection (a), includes the amounts paid with respect to each half of such gift, the amount paid with respect to each being computed in the manner provided in subsection (d); and",
    "in applying, with respect to such gift, the ratio stated in subsection (a), the value at the time of the gift or at the time of the death, referred to in such ratio, includes such value with respect to each half of such gift, each such value being reduced as provided in paragraph (1) of subsection (b).",
    "For purposes of subsection (a), the amount of tax paid on a gift under chapter 12, or under corresponding provisions of prior laws, with respect to any gift shall be an amount which bears the same ratio to the total tax paid for the calendar quarter (or calendar year if the gift was made before January 1, 1971 ) in which the gift was made as the amount of such gift bears to the total amount of taxable gifts (computed without deduction of the specific exemption) for such quarter or year.",
    "For purposes of paragraph (1), the “amount of such gift” shall be the amount included with respect to such gift in determining (for the purposes of section 2503(a), or of corresponding provisions of prior laws) the total amount of gifts made during such quarter or year, reduced by the amount of any deduction allowed with respect to such gift under section 2522, or under corresponding provisions of prior laws (relating to charitable deduction), or under section 2523 (relating to marital deduction).",
    "No credit shall be allowed under this section with respect to the amount of any tax paid under chapter 12 on any gift made after December 31, 1976 ."]
  -- US:2013
  | .deaths2013 =>
    ["The tax imposed by section 2001 shall be credited with all or a part of the amount of the Federal estate tax paid with respect to the transfer of property (including property passing as a result of the exercise or non-exercise of a power of appointment) to the decedent by or from a person (herein designated as a “transferor”) who died within 10 years before, or within 2 years after, the decedent’s death. If the transferor died within 2 years of the death of the decedent, the credit shall be the amount determined under subsections (b) and (c). If the transferor predeceased the decedent by more than 2 years, the credit shall be the following percentage of the amount so determined—",
    "80 percent, if within the third or fourth years preceding the decedent’s death;",
    "60 percent, if within the fifth or sixth years preceding the decedent’s death;",
    "40 percent, if within the seventh or eighth years preceding the decedent’s death; and",
    "20 percent, if within the ninth or tenth years preceding the decedent’s death.",
    "Subject to the limitation prescribed in subsection (c), the credit provided by this section shall be an amount which bears the same ratio to the estate tax paid (adjusted as indicated hereinafter) with respect to the estate of the transferor as the value of the property transferred bears to the taxable estate of the transferor (determined for purposes of the estate tax) decreased by any death taxes paid with respect to such estate. For purposes of the preceding sentence, the estate tax paid shall be the Federal estate tax paid increased by any credits allowed against such estate tax under section 2012, or corresponding provisions of prior laws, on account of gift tax, and for any credits allowed against such estate tax under this section on account of prior transfers where the transferor acquired property from a person who died within 10 years before the death of the decedent.",
    "The credit provided in this section shall not exceed the amount by which—",
    "the estate tax imposed by section 2001 or section 2101 (after deducting the credits provided for in sections 2010, 2012, and 2014) computed without regard to this section, exceeds",
    "such tax computed by excluding from the decedent’s gross estate the value of such property transferred and, if applicable, by making the adjustment hereinafter indicated.",
    "If any deduction is otherwise allowable under section 2055 or section 2106(a)(2) (relating to charitable deduction) then, for the purpose of the computation indicated in subparagraph (B), the amount of such deduction shall be reduced by that part of such deduction which the value of such property transferred bears to the decedent’s entire gross estate reduced by the deductions allowed under sections 2053 and 2054, or section 2106(a)(1) (relating to deduction for expenses, losses, etc.). For purposes of this section, the value of such property transferred shall be the value as provided for in subsection (d) of this section.",
    "If the credit provided in this section relates to property received from 2 or more transferors, the limitation provided in paragraph (1) of this subsection shall be computed by aggregating the value of the property so transferred to the decedent. The aggregate limitation so determined shall be apportioned in accordance with the value of the property transferred to the decedent by each transferor.",
    "The value of property transferred to the decedent shall be the value used for the purpose of determining the Federal estate tax liability of the estate of the transferor but—",
    "there shall be taken into account the effect of the tax imposed by section 2001 or 2101, or any estate, succession, legacy, or inheritance tax, on the net value to the decedent of such property;",
    "where such property is encumbered in any manner, or where the decedent incurs any obligation imposed by the transferor with respect to such property, such encumbrance or obligation shall be taken into account in the same manner as if the amount of a gift to the decedent of such property was being determined; and",
    "if the decedent was the spouse of the transferor at the time of the transferor’s death, the net value of the property transferred to the decedent shall be reduced by the amount allowed under section 2056 (relating to marital deductions), as a deduction from the gross estate of the transferor.",
    "For purposes of this section, the term “property” includes any beneficial interest in property, including a general power of appointment (as defined in section 2041).",
    "If section 2032A applies to any property included in the gross estate of the transferor and an additional tax is imposed with respect to such property under section 2032A(c) before the date which is 2 years after the date of the decedent’s death, for purposes of this section—",
    "the additional tax imposed by section 2032A(c) shall be treated as a Federal estate tax payable with respect to the estate of the transferor; and",
    "the value of such property and the amount of the taxable estate of the transferor shall be determined as if section 2032A did not apply with respect to such property."]
  -- US:2014
  | .country2014 =>
    ["The tax imposed by section 2001 shall be credited with the amount of any estate, inheritance, legacy, or succession taxes actually paid to any foreign country in respect of any property situated within such foreign country and included in the gross estate (not including any such taxes paid with respect to the estate of a person other than the decedent). The determination of the country within which property is situated shall be made in accordance with the rules applicable under subchapter B (sec. 2101 and following) in determining whether property is situated within or without the United States.",
    "The credit provided in this section with respect to such taxes paid to any foreign country—",
    "shall not, with respect to any such tax, exceed an amount which bears the same ratio to the amount of such tax actually paid to such foreign country as the value of property which is—",
    "situated within such foreign country,",
    "subjected to such tax, and",
    "included in the gross estate",
    "bears to the value of all property subjected to such tax; and",
    "shall not, with respect to all such taxes, exceed an amount which bears the same ratio to the tax imposed by section 2001 (after deducting from such tax the credits provided by sections 2010 and 2012) as the value of property which is—",
    "situated within such foreign country,",
    "subjected to the taxes of such foreign country, and",
    "included in the gross estate",
    "bears to the value of the entire gross estate reduced by the aggregate amount of the deductions allowed under sections 2055 and 2056.",
    "The values referred to in the ratio stated in subsection (b)(1) are the values determined for purposes of the tax imposed by such foreign country.",
    "The values referred to in the ratio stated in subsection (b)(2) are the values determined under this chapter; but, in applying such ratio, the value of any property described in subparagraphs (A), (B), and (C) thereof shall be reduced by such amount as will properly reflect, in accordance with regulations prescribed by the Secretary, the deductions allowed in respect of such property under sections 2055 and 2056 (relating to charitable and marital deductions).",
    "The credit provided in this section shall be allowed only if the taxpayer establishes to the satisfaction of the Secretary—",
    "the amount of taxes actually paid to the foreign country,",
    "the amount and date of each payment thereof,",
    "the description and value of the property in respect of which such taxes are imposed, and",
    "all other information necessary for the verification and computation of the credit.",
    "The credit provided in this section shall be allowed only for such taxes as were actually paid and credit therefor claimed within 4 years after the filing of the return required by section 6018, except that—",
    "If a petition for redetermination of a deficiency has been filed with the Tax Court within the time prescribed in section 6213(a), then within such 4-year period or before the expiration of 60 days after the decision of the Tax Court becomes final.",
    "If, under section 6161, an extension of time has been granted for payment of the tax shown on the return, or of a deficiency, then within such 4-year period or before the date of the expiration of the period of the extension.",
    "Refund based on such credit may (despite the provisions of sections 6511 and 6512) be made if claim therefor is filed within the period above provided. Any such refund shall be made without interest.",
    "In any case where a deduction is allowed under section 2053(d) for an estate, succession, legacy, or inheritance tax imposed by and actually paid to any foreign country upon a transfer by the decedent for public, charitable, or religious uses described in section 2055, the property described in subparagraphs (A), (B), and (C) of paragraphs (1) and (2) of subsection (b) of this section shall not include any property in respect of which such deduction is allowed under section 2053(d).",
    "For purposes of the credits authorized by this section, each possession of the United States shall be deemed to be a foreign country.",
    "Whenever the President finds that—",
    "a foreign country, in imposing estate, inheritance, legacy, or succession taxes, does not allow to citizens of the United States resident in such foreign country at the time of death a credit similar to the credit allowed under subsection (a),",
    "such foreign country, when requested by the United States to do so has not acted to provide such a similar credit in the case of citizens of the United States resident in such foreign country at the time of death, and",
    "it is in the public interest to allow the credit under subsection (a) in the case of citizens or subjects of such foreign country only if it allows such a similar credit in the case of citizens of the United States resident in such foreign country at the time of death,",
    "the President shall proclaim that, in the case of citizens or subjects of such foreign country dying while the proclamation remains in effect, the credit under subsection (a) shall be allowed only if such foreign country allows such a similar credit in the case of citizens of the United States resident in such foreign country at the time of death."]
  -- US:2015
  | .residual2015 =>
    ["Where an election is made under section 6163(a) to postpone payment of the tax imposed by section 2001, or 2101, such part of any estate, inheritance, legacy, or succession taxes allowable as a credit under section 2014, as is attributable to a reversionary or remainder interest may be allowed as a credit against the tax attributable to such interest, subject to the limitations on the amount of the credit contained in such sections, if such part is paid, and credit therefor claimed, at any time before the expiration of the time for payment of the tax imposed by section 2001 or 2101 as postponed and extended under section 6163."]
  -- US:2016
  | .refund2016 =>
    ["If any tax claimed as a credit under section 2014 is recovered from any foreign country, the executor, or any other person or persons recovering such amount, shall give notice of such recovery to the Secretary at such time and in such manner as may be required by regulations prescribed by him, and the Secretary shall (despite the provisions of section 6501) redetermine the amount of the tax under this chapter and the amount, if any, of the tax due on such redetermination, shall be paid by the executor or such person or persons, as the case may be, on notice and demand. No interest shall be assessed or collected on any amount of tax due on any redetermination by the Secretary resulting from a refund to the executor of tax claimed as a credit under section 2014, for any period before the receipt of such refund, except to the extent interest was paid by the foreign country on such refund."]
  -- CA:20501@RTC20501.197843
  | .title20501 =>
    ["This chapter shall be known and may be cited as the “Gonsalves-Deukmejian-Petris Senior Citizens Property Tax Assistance Law.”"]
  -- CA:20502@RTC20502.19771242
  | .cross20502 =>
    ["Unless the context otherwise requires, the definitions given in this chapter shall govern construction of this part."]
  -- CA:20503@RTC20503.201889610
  | .claimant20503 =>
    ["(a) “Income” means adjusted gross income as defined in Section 17072 plus all of the following cash items:",
    "(1) Public assistance and relief.",
    "(2) Nontaxable amount of pensions and annuities.",
    "(3) Social security benefits (except Medicare).",
    "(4) Railroad retirement benefits.",
    "(5) Unemployment insurance payments.",
    "(6) Veterans’ benefits.",
    "(7) Exempt interest received from any source.",
    "(8) Gifts and inheritances in excess of three hundred dollars ($300), other than transfers between members of the household. Gifts and inheritances include noncash items.",
    "(9) Amounts contributed on behalf of the contributor to a tax-sheltered retirement plan or deferred compensation plan.",
    "(10) Temporary workers’ compensation payments.",
    "(11) Sick leave payments.",
    "(12) Nontaxable military compensation as defined in Section 112 of the Internal Revenue Code.",
    "(13) Nontaxable scholarship and fellowship grants as defined in Section 117 of the Internal Revenue Code.",
    "(14) Nontaxable gain from the sale of a residence as defined in Section 121 of the Internal Revenue Code.",
    "(15) Life insurance proceeds to the extent that the proceeds exceed the expenses incurred for the last illness and funeral of the deceased spouse of the claimant. “Expenses incurred for the last illness” includes unreimbursed expenses paid or incurred during the income calendar year and any expenses paid or incurred thereafter up until the date the claim is filed. For purposes of this paragraph, funeral expenses shall not exceed five thousand dollars ($5,000).",
    "(16) If an alternative minimum tax is required to be paid pursuant to Chapter 2.1 (commencing with Section 17062) of Part 10, the amount of alternative minimum taxable income (whether or not cash) in excess of the regular taxable income.",
    "(17) Annual winnings from the California Lottery in excess of six hundred dollars ($600) for the current year.",
    "(b) For purposes of this chapter, total income shall be determined for the calendar year (or approved fiscal year ending within that calendar year) which ends within the fiscal year for which assistance is claimed.",
    "(c) For purposes of Chapter 2 (commencing with Section 20581), Chapter 3 (commencing with Section 20625), Chapter 3.3 (commencing with Section 20639), and Chapter 3.5 (commencing with Section 20640), all losses and nonexpenses shall be converted to zero for the purpose of determining whether the homeowner meets the Property Tax Postponement requirement.",
    "(d) For purposes of Chapter 2 (commencing with Section 20581), Chapter 3 (commencing with Section 20625), Chapter 3.3 (commencing with Section 20639), and Chapter 3.5 (commencing with Section 20640), total income shall be determined for the calendar year ending immediately prior to the commencement of the fiscal year for which postponement is claimed."]
  -- CA:20504@RTC20504.19771242
  | .claimant20504 =>
    ["“Household income” means all income received by all persons of a household while members of such household. In the case of a nonresident claimant, “household income” also includes all income of the claimant during the year without regard to source."]
  -- CA:20505@RTC20505.201889611
  | .claimant20505 =>
    ["“Claimant” means an individual who:",
    "(a) For purposes of this chapter was either (1) 62 years of age or older on the last day of the calendar year or approved fiscal year designated in subdivision (b) or (c) of Section 20503, whichever is applicable, or (2) blind or disabled, as defined in Section 12050 of the Welfare and Institutions Code on the last day of the calendar year or approved fiscal year designated in subdivision (b) of Section 20503, who was a member of the household, and who was either: (1) the owner and occupier of a residential dwelling on the last day of the year designated in subdivision (b) or (c) of Section 20503, or (2) the renter of a rented residence on or before the last day of the year designated in subdivision (b) of Section 20503. An individual who qualifies as an owner-claimant may not qualify as a renter-claimant for the same year.",
    "(b) For purposes of Chapter 2 (commencing with Section 20581), Chapter 3 (commencing with Section 20625), Chapter 3.3 (commencing with Section 20639), and Chapter 3.5 (commencing with Section 20640) was a member of the household and either an owner-occupant, or a tenant stockholder occupant, or a possessory interestholder occupant, or a manufactured home owner-occupant, as the case may be, of the residential dwelling as to which postponement is claimed on the last day of the year designated in subdivision (d) of Section 20503, and who was (1) 62 years of age or older by December 31 of the fiscal year for which postponement is claimed, or (2) blind or disabled, as defined in Section 12050 of the Welfare and Institutions Code, at the time of application or on February 10 of the fiscal year for which postponement is claimed."]
  -- CA:20506@RTC20506.199147220
  | .claimant20506 =>
    ["In the case of an owner-claimant, “household” includes the claimant and all other persons, except bona fide renters, minors, or students (as defined by Section 151(c)(4) of the Internal Revenue Code), whose principal place of residence is the residential dwelling of the claimant. In the case of a renter-claimant, “household” includes the claimant, his or her spouse, and all other persons who reside on the premises, except renters, minors, or students (as defined by Section 151(c)(4) of the Internal Revenue Code), and owners of the same principal place of residence."]
  -- CA:20507@RTC20507.19771242
  | .claimant20507 =>
    ["(a) A claimant shall not lose his or her eligibility for purposes of this part if he or she is temporarily confined to a hospital or medical institution for medical reasons where the residential dwelling was the principal place of residence of the claimant immediately prior to such confinement.",
    "(b) For purposes of this section, “medical institution” means a facility operated by, or licensed by, the United States, one of the several states, a political subdivision of a state, the State Department of Health, or exempt from such licensure pursuant to subdivision (c) of Section 1312 of the Health and Safety Code."]
  -- CA:20508@RTC20508.198348889
  | .home20508 =>
    ["“Residential dwelling” means a dwelling occupied by the claimant as the principal place of residence, and so much of the land surrounding it as is reasonably necessary for use of the dwelling as a home, owned by the claimant, the claimant and his spouse, or by the claimant and some other individual, and located in this state. It shall also include a residential unit in a cooperative housing corporation (as defined in Section 216(b) of the Internal Revenue Code) occupied by the owner of shares or a membership interest in such corporation as his or her principal residence, mobilehomes which are assessed as realty for local property tax purposes and the land on which situated, houseboats, and other similar living accommodations, as well as a part of a multidwelling or multipurpose building and a part of the land upon which it is built. It shall also include premises occupied by reason of the claimant’s ownership of a dwelling located on land owned by a nonprofit incorporated association, of which the claimant is a member, when such association requires the claimant to pay a pro rata share of the property taxes levied against the association’s land. It shall also include premises occupied by a claimant wherein he is required by law to pay a property tax by reason of his ownership (including a possessory interest) in the dwelling, the land, or both. It shall also include a dwelling unit which is a mobilehome owned by a claimant, subject to property taxation pursuant to Part 13 (commencing with Section 5800), and located on land which is owned or rented by such claimant. (Owned includes the interest of a vendee in possession under a land sale contract but not the interest of the vendor, the interest of the holder of a life estate interest, but not the interest of a remainderman, and of one or more joint tenants or tenants in common. Except in the case of an unrecorded land sale contract, ownership must be evidenced by a duly recorded document.)"]
  -- CA:20508.1@RTC20508.1.19999281
  | .boat20508 =>
    ["For purposes of Section 20508, “residential dwelling” includes floating homes."]
  -- CA:20509@RTC20509.198028511.6
  | .occupy20509 =>
    ["“Rented residence” means premises rented and occupied by the claimant as his or her principal place of residence during the calendar year for which assistance is claimed. The term “rented residence” shall not include:",
    "(a) Premises which are exempt from property taxation, except those premises on which the owner pays possessory interest taxes, or makes payments in lieu of property taxes which are substantially equivalent to property taxes paid on properties of comparable market value.",
    "(b) Premises which are not located in this state.",
    "For the purposes of this section, the term “premises” means a house or a dwelling unit used to provide living accommodations in a building or structure and the land incidental thereto, but does not include land only, except in the case where the dwelling unit is a mobilehome subject to the license fee imposed by Part 5 (commencing with Section 10701) of this division. “Rented residence” includes a dwelling unit which is a mobilehome subject to the license fee imposed by Part 5 (commencing with Section 10701) of this division owned by the claimant and located on land which is owned or rented by such claimant."]
  -- CA:20510@RTC20510.198042620
  | .payment20510 =>
    ["“Rent” means amount paid at arms length solely for the right of occupancy of a residence and utility payments required to be paid by the rental agreement. At least fifty dollars ($50) per month must be paid by each renter claimant."]
  -- CA:20511@RTC20511.19771242
  | .family20511 =>
    ["“Property tax” shall mean only those property taxes for the fiscal year in which application for assistance is made pursuant to Section 20541.",
    "When a residential dwelling is owned by two or more individuals as joint tenants or tenants in common and one or more of such persons is not a member of the claimant’s household, the term “property tax” shall include only that part of the taxes levied which reflects the ownership of the claimant and other members of the household.",
    "The property tax proration required by the preceding sentence shall not apply to the extent of the ownership interest of the claimant and one or more of the following:",
    "(a) The claimant’s spouse.",
    "(b) The parents, children (natural or adopted), or grandchildren of either the claimant or the claimant’s spouse, or",
    "(c) The spouse of any person enumerated in subdivision (b) of this section."]
  -- CA:20512@RTC20512.19791199
  | .accrued20512 =>
    ["(a) “Property taxes accrued” means current property taxes (exclusive of interest, penalties, principal payments on improvement bonds and charges for service) levied against a claimant’s residential dwelling by any taxing agency (as defined in Section 121) for any fiscal year ending on or after June 30, 1977. If the owner of a dwelling unit which is a mobilehome located on land owned or rented by such owner pursuant to Section 20541 elects to claim assistance under Section 20543, such assistance shall be based on the appropriate percentage of the motor vehicle license fee tax, not including the registration fee, paid with regard to such mobilehome.",
    "(b) Whenever a residential dwelling is an integral part of a large unit such as a farm, or a multipurpose or multidwelling building, “property taxes accrued” shall be that percentage of the total property taxes accrued as the value of the residential dwelling is of the total value.",
    "(c) Where a claimant is purchasing the residential dwelling under an unrecorded contract of sale, the Franchise Tax Board may require a copy of the contract or other evidence to establish such fact.",
    "(d) Where the residential dwelling is a dwelling owned by the claimant on land owned by a nonprofit incorporated association, the Franchise Tax Board may require an affidavit under penalty of perjury containing sufficient evidence to establish such fact and that the nonprofit incorporated association requires that the claimant pay a pro rata share of the property tax levied against the association’s land.",
    "(e) Where the residential dwelling consists of premises occupied by reason of the claimant’s possessory interest in such premises, the Franchise Tax Board may require an affidavit under penalty of perjury stating that the premises are occupied by reason of ownership of a possessory interest in a dwelling that is otherwise exempt from property taxation."]
  -- CA:20513@RTC20513.19771242
  | .partial20513 =>
    ["When a “rented residence,” as defined in Section 20509, is rented and occupied by the claimant as his principal place of residence for less than 12 months during the calendar year for which assistance is claimed, the amount of assistance as provided in Section 20544 shall be prorated pursuant to rules provided by the Franchise Tax Board."]
  -- CA:20514@RTC20514.200237410
  | .threshold20514 =>
    ["(a) Assistance shall not be allowed under this chapter if gross household income, after allowance for actual cash expenditures that are reasonable, ordinary, and necessary to realize income, exceeds thirty-five thousand two hundred fifty-one dollars ($35,251).",
    "(b) With respect to assistance that is provided by the Franchise Tax Board pursuant to this chapter for the 2002 calendar year and each calendar year thereafter, the gross household income figure that applies to assistance provided by the Franchise Tax Board during that period shall be the gross household income figure that applied to assistance provided by the Franchise Tax Board in the same period in the immediately preceding year, multiplied by an inflation adjustment factor calculated as follows:",
    "(1) On or before February 1 of each year, the Department of Industrial Relations shall transmit to the Franchise Tax Board the percentage change in the California Consumer Price Index for all items from June of the second preceding calendar year to June of the immediately preceding calendar year.",
    "(2) The Franchise Tax Board shall add 100 percent to the percentage change figure that is furnished pursuant to paragraph (1) and divide the result by 100.",
    "(3) The Franchise Tax Board shall multiply the gross household income figure that applies in the immediately preceding year by the inflation adjustment factor determined in paragraph (2), and round off the resulting product to the nearest one dollar ($1)."]
  -- CA:20541@RTC20541.198012521
  | .both20541 =>
    ["(a) Subject to the limitations provided in this chapter a claimant may, to the extent provided in Section 20543 or 20544, whichever is applicable, file with the Franchise Tax Board, pursuant to Article 3 (commencing with Section 20561) of this chapter, a claim for assistance from the State of California of a sum equal to a percentage of the property taxes accrued and paid by the claimant on his residential dwelling or a sum equal to the percentage of the applicable statutory property tax equivalent under Section 20544 with respect to a claimant renting his residence.",
    "(b) The owner of a dwelling unit which is a mobilehome subject to the license fee imposed by Part 5 (commencing with Section 10701) of this division which is located on land which is owned or rented by such owner may elect to file under subdivision (a) for assistance provided in either Section 20543 or 20544."]
  -- CA:20542@RTC20542.201650112
  | .who20542 =>
    ["(a) The Franchise Tax Board, pursuant to the provisions of Article 3 (commencing with Section 20561), of this chapter, shall provide assistance to the claimant based on a percentage of the property tax accrued and paid by the claimant on the residential dwelling as provided in Section 20543 or the statutory property tax equivalent pursuant to Section 20544. In case of an owner-claimant, the assistance shall be equal to the applicable percentage of property taxes paid on the full value of the residential dwelling up to, and including, thirty-four thousand dollars ($34,000). No assistance shall be allowed for property taxes paid on that portion of full value of a residential dwelling exceeding thirty-four thousand dollars ($34,000). No assistance shall be provided if the amount of the assistance claim is five dollars ($5) or less.",
    "(b) For purposes of allowing assistance provided for by this section:",
    "(1) (A) Only one owner-claimant from one household each year shall be entitled to assistance under this chapter. When two or more individuals of a household are able to meet the qualifications for an owner-claimant, they may determine who the owner-claimant shall be. If they are unable to agree, the matter shall be referred to the Franchise Tax Board and its decision shall be final.",
    "(B) When two or more individuals pay rent for the same premises and each individual meets the qualifications for a renter-claimant, each qualified individual shall be entitled to assistance under this part.",
    "For the purposes of this subparagraph, spouses residing in the same premises shall be presumed to be one renter.",
    "(2) Except as provided in paragraph (3), the right to file a claim shall be personal to the claimant and shall not survive his or her death; however, when a claimant dies after having filed a timely claim, the amount thereof may be disbursed to the surviving spouse and, if no surviving spouse, to any other member of the household who is a qualified claimant. If there is no surviving spouse or otherwise qualified claimant, the claim shall be disbursed to any other member of the household. In the event two or more individuals qualify for payment as either an otherwise qualified claimant or a member of the household, they may determine which of them will be paid. If they are unable to agree, the matter shall be referred to the Franchise Tax Board and its decision shall be final.",
    "(3) If, after January 1 of the property tax fiscal year for which a claim may be filed, a claimant dies without filing a timely claim, a claim on behalf of such claimant may be filed by the surviving spouse within the filing period prescribed in subdivision (a) or (b) of Section 20563.",
    "(4) If an individual postponed taxes for any given property tax fiscal year under Chapter 2 (commencing with Section 20581), Chapter 3 (commencing with Section 20625), Chapter 3.3 (commencing with Section 20639), or Chapter 3.5 (commencing with Section 20640), then any claim for assistance under this chapter for the same property tax fiscal year shall be filed by such individual (assuming all other eligibility requirements in this chapter are satisfied) and not an otherwise qualified member of the individual’s household."]
  -- CA:20543@RTC20543.2002664206
  | .owners20543 =>
    ["(a) (1) The amount of assistance for a claimant owning his or her residential dwelling shall be based on the claimant’s household income for the period set forth in Section 20503.",
    "(2) For claims filed with respect to the 2001 calendar year and each calendar year thereafter, the percentage of assistance for which each claimant owning his or her residential dwelling shall be eligible based on the following scale:",
    "If the total household income (as defined in this part) is not more than: | The percentage of tax on the first $34,000 of full value (as determined for tax purposes) used to provide assistance is: $8,812 | 139% 9,400 | 136 9,987 | 133 10,575 | 131 11,163 | 128 11,750 | 125 12,337 | 122 12,925 | 119 13,513 | 116 14,101 | 113 14,688 | 110 15,275 | 106 15,863 | 100 16,451 | 94 17,038 | 88 17,626 | 83 18,213 | 77 18,800 | 71 19,389 | 65 19,976 | 59 20,564 | 54 21,151 | 49 21,738 | 45 22,327 | 41 22,914 | 36 23,500 | 32 24,088 | 29 24,675 | 26 25,263 | 23 25,851 | 20 26,438 | 17 27,908 | 15 29,376 | 12 30,846 | 10 32,314 | 9 33,783 | 7 35,251 | 6",
    "(b) With respect to assistance that is provided by the Franchise Tax Board pursuant to this chapter for the 2002 calendar year and each year thereafter, the household income figures that apply to assistance provided by the Franchise Tax Board during that period shall be the household income figures that applied to assistance provided by the Franchise Tax Board in the same period in the immediately preceding year, multiplied by an inflation factor calculated as follows:",
    "(1) On or before February 1 of each year, the Department of Industrial Relations shall transmit to the Franchise Tax Board the percentage change in the California Consumer Price Index for all items from June of the second preceding calendar year to June of the immediately preceding calendar year.",
    "(2) The Franchise Tax Board shall add 100 percent to the percentage change figure that is furnished pursuant to paragraph (1) and divide the result by 100.",
    "(3) The Franchise Tax Board shall multiply the immediately preceding household income figure by the inflation adjustment factor determined in paragraph (2), and round off the resulting product to the nearest one dollar ($1)."]
  -- CA:20544@RTC20544.20012663
  | .tenants20544 =>
    ["(a) (1) The amount of assistance for a claimant renting his or her residence shall be based on the claimant’s household income for the time period set forth in Section 20503.",
    "(2) For claims filed with respect to the 2001 calendar year, and each calendar year thereafter, the percentage of assistance for which each claimant renting his or her residence shall be eligible shall be based on the following scale:",
    "| | The percentage of the If the total household | The statutory | statutory property tax income (as defined in this | property tax | equivalent used to part) is not more than: | equivalent is: | provide assistance is:",
    "$8,812 | $250 | 139% 9,400 | 250 | 136 9,987 | 250 | 133 10,575 | 250 | 131 11,163 | 250 | 128 11,750 | 250 | 125 12,337 | 250 | 122 12,925 | 250 | 119 13,513 | 250 | 116 14,101 | 250 | 113 14,688 | 250 | 110 15,275 | 250 | 106 15,863 | 250 | 100 16,451 | 250 | 94 17,038 | 250 | 88 17,626 | 250 | 83 18,213 | 250 | 77 18,800 | 250 | 71 19,389 | 250 | 65 19,976 | 250 | 59 20,564 | 250 | 54 21,151 | 250 | 49 21,738 | 250 | 45 22,327 | 250 | 41 22,914 | 250 | 36 23,500 | 250 | 32 24,088 | 250 | 29 24,675 | 250 | 26 25,263 | 250 | 23 25,851 | 250 | 20 26,438 | 250 | 17 27,908 | 250 | 15 29,376 | 250 | 12 30,846 | 250 | 10 32,314 | 250 | 9 33,783 | 250 | 7 35,251 | 250 | 6",
    "(b) With respect to assistance that is provided by the Franchise Tax Board pursuant to this chapter for the 2002 calendar year and each year thereafter, the household income figures that apply to assistance provided by the Franchise Tax Board during that period shall be the household income figures that applied to assistance provided by the Franchise Tax Board in the same period in the immediately preceding year, multiplied by an inflation factor calculated as follows:",
    "(1) On or before February 1 of each year, the Department of Industrial Relations shall transmit to the Franchise Tax Board the percentage change in the California Consumer Price Index for all items from June of the second preceding calendar year to June of the immediately preceding calendar year.",
    "(2) The Franchise Tax Board shall add 100 percent to the percentage change figure that is furnished pursuant to paragraph (1) and divide the result by 100.",
    "(3) The Franchise Tax Board shall multiply the immediately preceding household income figure by the inflation adjustment factor determined in paragraph (2), and round off the resulting product to the nearest one dollar ($1)."]
  -- CA:20561@RTC20561.20023991
  | .offset20561 =>
    ["(a) Each individual applying for assistance under Article 2 (commencing with Section 20541) of this chapter shall file a claim under penalty of perjury with the Franchise Tax Board on a form supplied by the board. The claim shall include information in the form and manner prescribed by the Franchise Tax Board that establishes that the individual was a claimant (as defined in Section 20505) eligible for assistance under this chapter.",
    "(b) If a claimant submits a claim that satisfies the requirements of this section, the Franchise Tax Board shall compute the amount of assistance and authorize payment. The amount of any assistance otherwise payable under this part may be applied by the Franchise Tax Board against any liability due from the claimant (or the claimant’s spouse if a joint return is filed) under any law administered by the Franchise Tax Board.",
    "(c) The Franchise Tax Board is authorized to prescribe, by regulation, the information necessary to constitute a valid claim under this section."]
  -- CA:20562@RTC20562.19771242
  | .waiver20562 =>
    ["For the purposes of this chapter, the requirement that property taxes be paid before assistance can be granted may be waived if the taxes were not paid for reasonable cause and the claimant declares under penalty of perjury that the assistance granted will be promptly applied to pay delinquent property taxes on the residential dwelling to the extent reasonably feasible under the circumstances."]
  -- CA:20563@RTC20563.200362290
  | .time20563 =>
    ["(a) The claim on which the assistance is based shall be filed after June 30 of the fiscal year for which assistance is claimed but on or before October 15 of the fiscal year succeeding the fiscal year for which assistance is claimed. The Franchise Tax Board may thereafter accept claims through June 30 of the fiscal year succeeding the fiscal year for which assistance is claimed.",
    "(b) The state shall assist the claimant after July 15 and before November 15 of the calendar year in which the claim is filed, except that if the claim is defective, assistance shall be made as promptly as is practicable after the claim has been perfected.",
    "(c) A claimant who, because of a medical incapacity, is prevented from filing a timely claim, may file a claim within six months after the end of his or her medical incapacity or three years succeeding the end of the fiscal year for which assistance is claimed, whichever date is earlier."]
  -- CA:20564@RTC20564.1983105117
  | .priority20564 =>
    ["(a) If a lien for the assistance fiscal year has been acquired against the property, or, in the case of a mobilehome, against the certificate of title, of the claimant by reason of the claimant’s use of a certificate of eligibility which was paid pursuant to Chapter 6 (commencing with Section 16180) of Part 1 of Division 4 of Title 2 of the Government Code, the net payment otherwise due such claimant shall first be applied by the Controller to reduce the obligation secured by such lien.",
    "(b) If a lien has been reduced as provided in subdivision (a) and the Franchise Tax Board subsequently determines that the assistance allowed for such year was erroneous, the Franchise Tax Board shall notify the Controller who will make an appropriate adjustment to the lien."]
  -- CA:20581@RTC20581.198415782
  | .post20581 =>
    ["This chapter shall be known and may be cited as the “Senior Citizens and Disabled Citizens Property Tax Postponement Law.”"]
  -- CA:20582@RTC20582.19771242
  | .post20582 =>
    ["Unless the context otherwise requires, the definitions given in Chapter 1 (commencing with Section 20501) of this part and in this article shall govern the construction of this chapter."]
  -- CA:20583@RTC20583.201889612
  | .post20583 =>
    ["(a) “Residential dwelling” means a dwelling occupied as the principal place of residence of the claimant and so much of the land surrounding it as is reasonably necessary for use of the dwelling as a home, owned by the claimant, the claimant and spouse, or by the claimant and either another individual eligible for postponement under this chapter or an individual described in subdivision (a), (b), or (c) of Section 20511 and located in this state. It shall include condominiums and manufactured homes that are assessed as realty for local property tax purposes. It also includes part of a multidwelling or multipurpose building and a part of the land upon which it is built.",
    "(b) As used in this chapter in reference to ownership interests in residential dwellings, “owned” includes (1) the interest of a vendee in possession under a land sale contract provided that the contract or memorandum thereof is recorded and only from the date of recordation of the contract or memorandum thereof in the office of the county recorder where the residential dwelling is located, (2) the interest of the holder of a life estate provided that the instrument creating the life estate is recorded and only from the date of recordation of the instrument creating the life estate in the office of the county recorder where the residential dwelling is located, but “owned” does not include the interest of the holder of any remainder interest or the holder of a reversionary interest in the residential dwelling, (3) the interest of a joint tenant or a tenant in common in the residential dwelling or the interest of a tenant where title is held in tenancy by the entirety or a community property interest where title is held as community property, and (4) the interest, including the interest of a beneficiary of a special needs trust, in the residential dwelling in which the title is held in trust, as described in subdivision (d) of Section 62, provided that the Controller determines that the state’s interest is adequately protected.",
    "(c) For purposes of this chapter, the registered owner of a manufactured home shall be deemed to be the owner of the manufactured home.",
    "(d) Except as provided in subdivision (c), and Chapter 3 (commencing with Section 20625), ownership must be evidenced by an instrument duly recorded in the office of the county where the residential dwelling is located.",
    "(e) “Residential dwelling” does not include any of the following:",
    "(1) Any residential dwelling in which the owners do not have an equity of at least 40 percent of the full value of the property as determined for purposes of property taxation or at least 40 percent of the fair market value as determined by the Controller and where the Controller determines that the state’s interest is adequately protected. The 40-percent equity requirement shall be met each time the claimant or authorized agent files a postponement claim.",
    "(2) Any residential dwelling in which the claimant’s interest is held pursuant to a contract of sale or under a life estate, unless the claimant obtains the written consent of the vendor under the contract of sale, or the holder of the reversionary interest upon termination of the life estate, for the postponement of taxes and the creation of a lien on the real property in favor of the state for amounts postponed pursuant to this act.",
    "(3) Any residential dwelling on which the claimant does not receive a secured tax bill.",
    "(4) Any residential dwelling in which the claimant’s interest is held as a possessory interest, except as provided in Chapter 3.5 (commencing with Section 20640)."]
  -- CA:20584@RTC20584.201470329
  | .post20584 =>
    ["(a) “Property taxes” means all ad valorem property taxes, special assessments, and other charges or user fees which are attributable to the residential dwelling on the county tax bill and the ad valorem property taxes, special assessments, or other charges or user fees appearing on the tax bill of any chartered city which levies and collects its own property taxes.",
    "(b) Whenever a residential dwelling is an integral part of a larger tax unit, such as a duplex, farm or a multipurpose building, “property taxes” shall be the percentage of the total property taxes as the value of the residential dwelling is of the value of the total tax unit.",
    "(c) “Property taxes” means property taxes for current fiscal years for which the claim is made and excludes delinquent taxes for prior fiscal years."]
  -- CA:20585@RTC20585.20197942
  | .post20585 =>
    ["(a) Postponement shall not be allowed under this chapter, Chapter 3 (commencing with Section 20625), Chapter 3.3 (commencing with Section 20639), or Chapter 3.5 (commencing with Section 20640) if household income exceeds the following:",
    "(1) Beginning July 1, 2016, to June 30, 2020, inclusive, thirty-five thousand five hundred dollars ($35,500).",
    "(2) Beginning July 1, 2020, forty-five thousand dollars ($45,000).",
    "(b) (1) Beginning January 1, 2021, and for each assessment year thereafter, the household income limit shall be compounded annually by an inflation factor that is the percentages of increase in the California Consumer Price Index for all Urban Consumers and in the California Consumer Price Index for Urban Wage Earners and Clerical Workers of December of the prior calendar year over December of the preceding calendar year, as determined by the Department of Industrial Relations.",
    "(2) The Controller shall compute an inflation adjustment factor by adding 100 percent to the larger of the California Consumer Price Index percentage increases furnished pursuant to paragraph (1)."]
  -- CA:20586@RTC20586.201889614
  | .post20586 =>
    ["For the purposes of Chapter 2 (commencing with Section 20581), Chapter 3 (commencing with Section 20625), Chapter 3.3 (commencing with Section 20639), and Chapter 3.5 (commencing with Section 20640), only one claimant per household each year shall be entitled to postponement. When two or more individuals in a household are qualified as claimants, they may determine who the claimant shall be. Such decision is irrevocable. If the individuals are unable to agree, the matter shall be determined by the Controller and his or her decision shall be final."]
  -- CA:20601@RTC20601.201539110
  | .post20601 =>
    ["Subject to the limitations provided in this chapter, a claimant may file with the Controller, pursuant to Article 3 (commencing with Section 20621) of this chapter, a claim for postponement from the State of California of a sum equal to, but not exceeding, the amount of property taxes, as defined in Section 20584, due on the residential dwelling for the fiscal year for which the claim is made."]
  -- CA:20602@RTC20602.201539111
  | .post20602 =>
    ["Upon approval of a claim described in Section 20601, the Controller shall make payments directly to a county tax collector for the property taxes owed on behalf of a qualified claimant. Payments may, upon appropriation by the Legislature, be made out of the amounts appropriated pursuant to Section 16180 of the Government Code that are secured by a secured tax lien and obligation as specified by Article 1 (commencing with Section 16180) of Chapter 5 of Division 4 of the Government Code."]
  -- CA:20603@RTC20603.201539112
  | .post20603 =>
    ["The Controller shall prescribe the manner in which a claimant eligible under this chapter, who for any reason is incapacitated, may appoint his or her spouse or an authorized agent, or have any such person appointed for such claimant, for all purposes of claiming and receiving postponement of property taxes."]
  -- CA:20605@RTC20605.1979373
  | .post20605 =>
    ["(a) The postponement of property taxes pursuant to this chapter shall not affect the obligation of a borrower to continue to make payments to a lender with respect to an impound, trust, or other type of account described in Section 2954 of the Civil Code which was established prior to the effective date of subdivision (b).",
    "(b) Except where required by federal law or regulation and notwithstanding Sections 7153.2 and 7153.8 of the Financial Code, or in the case of a loan which is made, guaranteed, or insured by a federal government lending or insuring agency requiring the borrower to make payments to a lender with respect to an impound, trust, or other type of account described in Section 2954 of the Civil Code, or where this subdivision would impair the obligations of a loan agreement executed prior to the effective date of this subdivision, no lender shall require a borrower to maintain an impound, trust or other type of account with regard to taxes once such borrower has elected to postpone such taxes pursuant to this chapter and has first submitted to such lender evidence of tax postponement. Any payments made by such borrower, prior to the time of submission of such evidence of tax postponement, to such an impound, trust or other type of account with regard to taxes for any such period, if not previously used in payment or partial payment of such taxes, shall be refunded to such borrower within thirty days thereafter."]
  -- CA:20621@RTC20621.201738725
  | .post20621 =>
    ["Each claimant applying for postponement under Article 2 (commencing with Section 20601) shall file a claim under penalty of perjury with the Controller on a form supplied by the Controller. The claim shall contain all of the following:",
    "(a) Evidence acceptable to the Controller that the person (1) is 62 years of age or older on or before December 31 of the fiscal year for which the postponement is claimed or (2) blind or disabled, as defined in Section 12050 of the Welfare and Institutions Code, at the time of application or on February 10 of the fiscal year for which the postponement is claimed.",
    "(b) A statement showing the household income for the period set forth in Section 20503.",
    "(c) A statement describing the residential dwelling in a manner that the Controller may prescribe.",
    "(d) The name of the county in which the residential dwelling is located and the address of the residential dwelling.",
    "(e) The county assessor’s parcel number applicable to the property for which the claimant is applying for the postponement of property taxes.",
    "(f) (1) Documentation evidencing the current existence of any abstract of judgment, federal tax lien, or state tax lien filed or recorded against the applicant, and any recorded mortgage or deed of trust that affects the subject residential dwelling, for the purpose of determining that the claimant possesses a 40-percent equity in the subject residential dwelling as required by paragraph (1) of subdivision (b) of Section 20583.",
    "(2) Actual costs, not in excess of fifty dollars ($50), paid by the claimant to obtain the documentation shall reduce the amount of the lien for the year, but not the face amount of the payment prescribed in Section 16180 of the Government Code.",
    "(g) Other information required by the Controller to establish eligibility."]
  -- CA:20622@RTC20622.201539114
  | .post20622 =>
    ["The claim for postponement shall be filed after October 1 of the fiscal year in which the postponement is claimed and on or before February 10 of that fiscal year; if February 10th falls on Saturday, Sunday, or a legal holiday, the date is extended to the next business day."]
  -- CA:20625@RTC20625.197843
  | .post20625 =>
    ["This chapter shall be known and may be cited as the “Senior Citizens Tenant-Stockholder Property Tax Postponement Law”."]
  -- CA:20626@RTC20626.197843
  | .post20626 =>
    ["Unless the context otherwise requires or unless otherwise provided in this chapter, the definitions given in Chapter 1 (commencing with Section 20501) and Chapter 2 (commencing with Section 20581) shall govern the construction of this chapter."]
  -- CA:20627@RTC20627.201738726
  | .post20627 =>
    ["A tenant-stockholder claimant (hereinafter referred to as “claimant”) is an individual who, on the last day of the calendar year ending immediately prior to the commencement of the fiscal year for which postponement is claimed is: (a) a tenant-stockholder in a cooperative housing corporation (as defined in Section 216(b) of the Internal Revenue Code) and (b) occupies, as a principal place of residence, a residential unit in the cooperative housing corporation (notwithstanding Section 216(b) of the Internal Revenue Code). For the purposes of this chapter, a claimant must be (1) 62 years of age or older on or before December 31 of the fiscal year for which postponement is claimed or (2) blind or disabled, as defined in Section 12050 of the Welfare and Institutions Code, at the time of application or on February 10 of the fiscal year for which the postponement is claimed."]
  -- CA:20628@RTC20628.197843
  | .post20628 =>
    ["Residential unit means an apartment or similar dwelling in a cooperative housing corporation, located in this state."]
  -- CA:20629@RTC20629.198348890.5
  | .post20629 =>
    ["Property taxes means the amount representing the claimant’s proportionate share of real estate taxes for the fiscal year for which postponement is claimed, determined in accord with the method prescribed in Section 216(b) of the Internal Revenue Code."]
  -- CA:20630@RTC20630.201738727
  | .post20630 =>
    ["(a) A claimant may file with the Controller, a claim for postponement from the State of California of a sum equal to, but not exceeding the amount of property taxes, as defined in Section 20629, for the fiscal year for which the claim is made.",
    "(b) Upon verification of the eligibility requirements set forth in Section 20630.5, the Controller shall mail the claimant a Notice of Election to Postpone which shall be in the form and contain such information as the Controller may prescribe. Accompanying the notice shall be a statement explaining that in order for the claimant to postpone all or part of the property taxes, the Notice of Election to Postpone must be mailed to the Controller with the following:",
    "(1) A statement signed by an authorized officer of the cooperative housing corporation indicating the amount of the claimant’s proportionate share of property taxes and the method used to compute such amount.",
    "(2) A recognition agreement signed by the claimant and executed by an officer of the corporation which acknowledges the assignment of the proprietary lease and the pledging of the claimant’s shares in the corporation as security for postponement, and sets forth the rights and duties of the state, the corporation and the claimant with respect to such stock and the proprietary lease. The recognition agreement shall be in such form and contain such provisions as the Controller shall prescribe.",
    "(3) Any other additional security interest, created and perfected with respect to the rights of third persons in the manner provided by law for such type of security interest, which the Controller deems necessary to protect the interest of the state with regard to the repayment of postponed amounts by the claimant or a deceased claimant’s estate.",
    "(c) When the Controller approves the Notice of Election to Postpone, the Controller shall issue payment to a county tax collector or other appropriate payee as determined by the Controller for the property taxes owed by the claimant. Payments may, upon appropriation by the Legislature, be made out of the amounts appropriated pursuant to Section 16180 of the Government Code that are secured by a secured tax lien and obligation as specified by Article 1 (commencing with Section 16180) of Chapter 5 of Division 4 of the Government Code."]
  -- CA:20630.5@RTC20630.5.201539117
  | .post20630_5 =>
    ["Claims made under this chapter shall be filed with the Controller after October 1 of the fiscal year in which postponement is claimed and on or before February 10 of such fiscal year. If February 10th falls on Saturday, Sunday or a legal holiday, the date is extended to the next business day. The claim shall be on a form supplied by the Controller and shall contain:",
    "(a) Evidence acceptable to the Controller that the individual was an eligible claimant.",
    "(b) A statement showing the household income for the period set forth in Section 20503.",
    "(c) A statement describing the residential dwelling.",
    "(d) Any other information necessary for the Controller to determine eligibility under this chapter."]
  -- CA:20632@RTC20632.197843
  | .post20632 =>
    ["The Controller shall maintain a record of all persons who have received postponement amounts pursuant to this chapter. Such record shall include the name and address of the claimant, the name and address of the cooperative housing corporation and any other information deemed necessary by the Controller for administration purposes."]
  -- CA:20634@RTC20634.197843
  | .post20634 =>
    ["All amounts postponed pursuant to this chapter shall be due if any of the following occurs:",
    "(a) The claimant ceases to occupy the cooperative residential unit, or sells or otherwise disposes of shares in the cooperative housing corporation.",
    "(b) The claimant dies. However, if the surviving spouse or another person eligible to postpone pursuant to this chapter continues to occupy the cooperative residential unit, then the postponed amounts shall not be due unless such person dies, ceases to occupy the residential unit, or the shares are sold, or otherwise transferred.",
    "(c) The failure of the claimant or the cooperative housing corporation to perform those acts specified in the recognition agreement, or the failure of the claimant to perform those acts required by a security interest holder which is senior to the state’s security interest for postponed amounts.",
    "(d) Postponement was erroneously allowed because eligibility requirements were not met."]
  -- CA:20635@RTC20635.197843
  | .post20635 =>
    ["The Controller shall reduce the amount postponed pursuant to this chapter by the amounts of any payment received for that purpose and by notification by the Franchise Tax Board of assistance payable pursuant to Chapter 1 (commencing with Section 20501). The Controller shall increase the amount postponed to reflect subsequent postponement payments pursuant to this chapter and accrued interest."]
  -- CA:20636@RTC20636.197843
  | .post20636 =>
    ["If a surviving spouse becomes eligible to postpone property taxes pursuant to this chapter, any postponement payments to such person shall be added to the postponement amounts paid to the deceased spouse."]
  -- CA:20637@RTC20637.197843
  | .post20637 =>
    ["If the Controller determines that amounts postponed under this chapter have become due and payable, the Controller may take any or all of the following actions:",
    "(a) Demand payment of such amount from the claimant, the estate of any decedent claimant, or any person who was a co-owner with the claimant of the cooperative housing corporation shares.",
    "(b) Direct the Department of General Services to sell any property, including shares in the cooperative housing corporation, pledged by the claimant as security for postponement. The cooperative housing corporation from which the shares were issued shall have first opportunity to purchase at fair market value any shares in the cooperative housing corporation offered for sales under this subdivision, according to a procedure set forth by the Controller in the Recognition Agreement prepared pursuant to paragraph (2) of subdivision (b) of Section 20630.",
    "(c) Request the Attorney General to bring an action against the claimant to recover amounts postponed under this chapter by the claimant."]
  -- CA:20638@RTC20638.201539119
  | .post20638 =>
    ["Upon written request of a person who has postponed pursuant to this chapter, or an agent of such person, or an agent of the affected cooperative housing corporation, the Controller shall issue such person a written statement showing the total amount postponed, together with accrued interest. The Controller may establish a reasonable fee, not to exceed thirty dollars ($30) for the provision of the statement of postponement status provided by this section."]
  -- CA:20639@RTC20639.201889615
  | .post20639 =>
    ["This chapter shall be known and may be cited as the “Senior Citizens Manufactured Home Property Tax Postponement Law.”"]
  -- CA:20639.1@RTC20639.1.201889615
  | .post20639_1 =>
    ["(a) Unless the context otherwise requires or unless otherwise provided in this chapter, the definitions given in Chapter 1 (commencing with Section 20501) and Chapter 2 (commencing with Section 20581) shall govern the construction of this chapter.",
    "(b) Unless the context otherwise dictates or unless otherwise provided in this chapter, Chapter 1 (commencing with Section 101) and Chapter 2 (commencing with Section 155) of Part 1 of Division 1, Section 2931c of the Civil Code, Division 9 (commencing with Section 9101) of the Commercial Code, Chapter 4.5 (commencing with Section 14735) of Part 5.5 of Division 3 of Title 2 of the Government Code, Chapter 5 (commencing with Section 16180) of Part 1 of Division 4 of Title 2 of the Government Code, and Division 13 (commencing with Section 17000) of the Health and Safety Code shall be applicable to property tax postponements made pursuant to this chapter."]
  -- CA:20639.2@RTC20639.2.201889615
  | .post20639_2 =>
    ["As used in this part, “manufactured home” means a manufactured home as defined in Section 18007 of the Health and Safety Code that was constructed on or after June 15, 1976. “Manufactured home” includes both of the following:",
    "(a) A manufactured home which has become real property by being affixed to the land on a permanent foundation system or otherwise and is taxed as all other real property is taxed.",
    "(b) A manufactured home which is situated on real property owned by the claimant."]
  -- CA:20639.4@RTC20639.4.201889615
  | .post20639_4 =>
    ["(a) Subject to the limitations provided in Chapter 1 (commencing with Section 20501) or Chapter 2 (commencing with 20581), a claimant may file with the Controller a claim for postponement of a sum equal to but not exceeding the amount of property taxes for the fiscal year for which the claim is made.",
    "(b) Any manufactured home on which property taxes are delinquent at the time the application for postponement under this chapter is made or on which any other property tax or special assessment imposed by a special district or other tax code are delinquent at the time of application for postponement under this chapter is made shall not be eligible for postponement.",
    "(c) The Controller shall mail to the claimant for due execution, the appropriate security instruments required by the Controller."]
  -- CA:20639.5@RTC20639.5.201889615
  | .post20639_5 =>
    ["The Controller may require security for the postponement of property taxes pursuant to this chapter of the following:",
    "(a) A security interest in the manufactured home in the form and manner prescribed by the Controller.",
    "(b) (1) Any other additional security interest created and perfected with respect to the rights of third persons in the manner provided by law for such type of security interest which the Controller deems necessary to protect the interest of the state with regard to the repayment of postponed amounts by the claimant or the deceased claimant’s estate.",
    "(2) On the form supplied by the Controller, the claimant shall obtain the written consent of any legal owner if other than the claimant and the written consent of any junior lienholder. The consent shall be in the form and contain the provisions as prescribed by the Controller, and shall provide for written notice by the legal owner or junior lienholder, or both, to the Controller of the occurrence of a default by the claimant under the terms of an existing security agreement.",
    "(c) The consent of all co-owners, if any, to the pledging of the manufactured home as security for repayment of postponed property taxes."]
  -- CA:20639.6@RTC20639.6.201889615
  | .post20639_6 =>
    ["(a) Upon receipt of the information described in Section 20639.9, the Controller shall determine whether the state’s interest would be adequately protected if postponement is granted, and, if so, the Controller shall make payments directly to the county tax collector for the property taxes owed on behalf of a qualified claimant. Payments may, upon appropriation by the Legislature, be made out of the amounts appropriated pursuant to Section 16180 of the Government Code.",
    "(b) For manufactured homes situated on real property owned by the claimant, payments will be secured by a secured tax lien and obligation as specified by subdivision (b) of Section 16182 of the Government Code.",
    "(c) For manufactured homes situated on real property not owned by the claimant, payments will be secured by a security agreement as specified by subdivision (c) of Section 16182 of the Government Code."]
  -- CA:20639.7@RTC20639.7.201889615
  | .post20639_7 =>
    ["The Controller shall prescribe the manner in which a claimant eligible under this chapter, who for any reason is incapacitated, may appoint his or her spouse or authorized agent, or have any such person appointed for the claimant, for all purposes of postponement of property taxes."]
  -- CA:20639.8@RTC20639.8.201889615
  | .post20639_8 =>
    ["The claim for postponement shall be filed after October 1 of the fiscal year in which the postponement is claimed and on or before February 10 of that fiscal year. If February 10 falls on Saturday, Sunday, or a legal holiday, the date is extended to the next business day."]
  -- CA:20639.9@RTC20639.9.201889615
  | .post20639_9 =>
    ["Each claimant applying for postponement under this chapter shall file a claim under penalty of perjury with the Controller on a form supplied by the Controller. The claim shall contain all of the following:",
    "(a) All information required under Section 20621.",
    "(b) A copy of the Certificate of Title issued by the Department of Housing and Community Development.",
    "(c) A copy of the registration card issued by the Department of Housing and Community Development.",
    "(d) Other information required by the Controller to establish eligibility."]
  -- CA:20639.10@RTC20639.10.201889615
  | .post20639_10 =>
    ["The Controller shall maintain a record of all persons who have received postponement amounts pursuant to this chapter. That record shall include the name and address of the claimant, the name and address of the legal owner of the manufactured home, the name and address of any other party whose consent is required by this chapter, and any other information deemed necessary by the Controller for administration purposes."]
  -- CA:20639.11@RTC20639.11.201889615
  | .post20639_11 =>
    ["All amounts postponed pursuant to this chapter shall be due if any of the following occurs:",
    "(a) The claimant ceases to occupy the residential dwelling as the principal place of residence, sells, or otherwise disposes of his or her manufactured home.",
    "(b) The claimant dies. However, if the surviving spouse previously approved pursuant to this chapter continues to occupy the manufactured home, then the postponed amounts shall not be due unless that person dies or ceases to occupy the residential dwelling.",
    "(c) The failure of a claimant to perform those acts required by the legal owner or junior lienholder.",
    "(d) The claimant allows any subsequent taxes to remain unpaid or to be transferred to the unsecured roll.",
    "(e) Postponement was erroneously allowed because eligibility requirements were not met.",
    "(f) The claimant is refinancing the residential dwelling.",
    "(g) The claimant has elected to participate in a reverse mortgage program for the residential dwelling."]
  -- CA:20639.12@RTC20639.12.201889615
  | .post20639_12 =>
    ["If the Controller determines that amounts postponed under this chapter have become due and payable, the Controller may take any or all of the following actions:",
    "(a) Demand payment of that amount from the claimant, the estate of any decedent claimant, or any person who was a cotenant with the claimant pursuant to the registration card.",
    "(b) Direct the Department of General Services to seize and sell any property pledged by the claimant as security for postponement.",
    "(c) Request the Attorney General to bring an action to recover amounts postponed under this chapter by the claimant.",
    "(d) Utilize any or all of the other enforcement and foreclosure provisions set forth in Article 3 (commencing with Section 16200) of Chapter 5 of Part 1 of Division 4 of Title 2 of the Government Code, as may be applicable."]
  -- CA:20639.13@RTC20639.13.201889615
  | .post20639_13 =>
    ["This chapter shall become operative on July 1, 2019."]
  -- CA:20640@RTC20640.1978576
  | .post20640 =>
    ["This chapter shall be known and may be cited as the “Senior Citizens Possessory Interest Holder Property Tax Postponement Law.”"]
  -- CA:20640.1@RTC20640.1.1978576
  | .post20640_1 =>
    ["(a) Unless the context otherwise requires or unless otherwise provided in this chapter, the definitions given in Chapter 1 (commencing with Section 20501) and Chapter 2 (commencing with Section 20581) shall govern the construction of this chapter.",
    "(b) Unless the context otherwise dictates or unless otherwise provided in this chapter, the provisions of Chapter 1 and Chapter 2 of this code, Civil Code Section 2924b, Civil Code Section 2931c, Chapter 4.5 (commencing with Section 14735) of Part 5.5 of Division 3 of Title 2 of the Government Code, Chapter 6 (commencing with Section 16180) of Part 1 of Division 4 of Title 2 of the Government Code shall be applicable to property tax postponements made pursuant to this chapter."]
  -- CA:20640.2@RTC20640.2.201889617
  | .post20640_2 =>
    ["For the purposes of this chapter:",
    "(a) “Possessory interest” means (1) possession of, or right to the possession of land located in this state whether or not coupled with ownership of the residential dwelling on the same, or (2) a possessory interest or right of occupancy on tax exempt land;",
    "(b) “Residential dwelling” means a dwelling occupied as the principal place of residence of the claimant, and so much of the land surrounding it as is reasonably necessary for use of the dwelling as a home, located on possessory interest property. It shall include condominiums and affixed manufactured homes upon which property taxes, as defined in subdivision (c), are assessed. It also includes part of a multidwelling or multipurpose building and a part of the land upon which it is built.",
    "(c) “Property taxes” means the amount of property tax for which the claimant is personally liable as assessee or is obligated to pay directly to the tax collector pursuant to the terms of the agreement establishing the possessory interest, including all ad valorem property taxes, special assessments, capitalization of leasehold interest, and other charges or user fees which are attributable to the residential dwelling on the county tax bill and the ad valorem property taxes, special assessments, capitalization of leasehold interest, or other charges or user fees appearing on the tax bill of any chartered city which levies and collects its own property taxes."]
  -- CA:20640.3@RTC20640.3.201738728
  | .post20640_3 =>
    ["A claimant is an individual who:",
    "(a) Holds a right to a possessory interest pursuant to a validly recorded instrument conveying such possessory interest for a term of years no less than 45 years beyond the last day of the calendar year ending immediately prior to the fiscal year for which taxes are initially postponed.",
    "(b) Occupies as a principal place of residence the residential dwelling affixed to such possessory interest real property on the last day of the year designated in subdivision (d) of Section 20503.",
    "(c) Is either (1) 62 years of age or older on or before December 31 of the fiscal year for which postponement is claimed or (2) blind or disabled, as defined in Section 12050 of the Welfare and Institutions Code, at the time of application or on February 10 of the fiscal year for which the postponement is claimed."]
  -- CA:20640.4@RTC20640.4.201539130
  | .post20640_4 =>
    ["(a) Subject to the limitations provided in Chapter 1 (commencing with Section 20501), Chapter 2 (commencing with Section 20581), or this chapter, a claimant may file with the Controller, a claim for postponement of a sum equal to, but not exceeding the amount of property taxes, for the fiscal year for which the claim is made.",
    "(b) Upon verification of the eligibility requirements set forth in Section 20640.9 the Controller shall mail the claimant a Notice of Election to Postpone which shall be in the form and contain such information as the Controller may prescribe. Accompanying the notice shall be a statement explaining that in order for the claimant to postpone all or part of the property taxes, the Notice of Election to Postpone must be mailed to the Controller with a copy of the instrument creating the possessory interest, said copy to be certified by the county recorder of the county in which such real property is located. Where a memorandum of lease has been recorded in lieu of such instrument, a certified copy of said memorandum shall accompany the copy of the instrument creating the possessory interest.",
    "(c) Any possessory interest or improvement on which property taxes are delinquent at the time the application for postponement under this chapter is made or on which any other property tax or special assessment imposed by a special district or other tax code area are delinquent at the time the application for postponement under this chapter is made shall not be eligible for postponement."]
  -- CA:20640.5@RTC20640.5.1978576
  | .post20640_5 =>
    ["(a) The Controller may require as security for the postponement of property taxes pursuant to this chapter any of the following:",
    "1. An assignment to the State of California of the remaining term of the claimant’s possessory interest.",
    "2. A security interest in any improvement owned or leased by claimant located on the land which is subject to the possessory interest.",
    "3. Any other additional security interest, created and perfected with respect to the rights of third persons in the manner provided by law for such type of security interest, which the Controller deems necessary to protect the interest of the state with regard to the repayment of postponed amounts by the claimant or a deceased claimant’s estate.",
    "(b) On the form supplied by the Controller, the claimant shall obtain the written consent of any coholder of the possessory interest and of the grantor of the possessory interest to the assignment by claimant of the remaining term of claimant’s possessory interest. The consent shall be in such form and contain such provisions as the Controller shall prescribe, and shall provide for written notice by the grantor of the possessory interest to the Controller of the occurrence of a default by the claimant under the terms of the instrument creating the possessory interest, a coholder or a prior recorded possessory interest holder which would result in the termination or diminution of claimant’s interest.",
    "The term “grantor of the possessory interest,” as used in this section shall be deemed to include the fee owner of the real property subject to the possessory interest and the holders of all prior recorded unterminated possessory interests."]
  -- CA:20640.6@RTC20640.6.201539131
  | .post20640_6 =>
    ["(a) Upon receipt of the information described in Section 20640.4 and Section 20640.5, the Controller shall determine whether the state’s interest would be adequately protected if postponement is granted, and if so, the Controller shall make payments directly to a county tax collector, or chartered city that levies and collects its own taxes, for the property taxes owed on behalf of the claimant. Payments may, upon appropriation by the Legislature, be made out of the amounts appropriated pursuant to Section 16180 of the Government Code that are secured by a secured tax lien and obligation as specified by Article 1 (commencing with Section 16180) of Chapter 5 of Division 4 of the Government Code.",
    "(b) The Controller shall cause to be recorded with the county recorder of the county in which the real property is located, a copy of any instrument creating a security interest, which shall include applicable consent forms, in favor of the state. The instrument shall contain a legal description of the real property subject to the possessory interest; and, if the legal description of the possessory interest describes an area less than the entire property ownership, the notice or document shall also contain a reference to the record of the acquisition instrument to the entire parcel from which the possessory interest was created. The priority of the security interest shall be as of the date of recordation."]
  -- CA:20640.7@RTC20640.7.201539132
  | .post20640_7 =>
    ["The Controller shall prescribe the manner in which a claimant eligible under this chapter, who for any reason is incapacitated, may appoint his or her spouse or an authorized agent, or have any such person appointed for such claimant, for all purposes of claiming and receiving postponement of property taxes."]
  -- CA:20640.8@RTC20640.8.201539133
  | .post20640_8 =>
    ["The claim for postponement shall be filed after October 1 of the fiscal year in which postponement is claimed and on or before February 10 of such fiscal year. If February 10th falls on Saturday, Sunday or a legal holiday, the date is extended to the next business day."]
  -- CA:20640.9@RTC20640.9.201539134
  | .post20640_9 =>
    ["Each claimant applying for postponement under this chapter shall file a claim under penalty of perjury with the Controller on a form supplied by the Controller. The claim shall contain:",
    "(a) Evidence acceptable to the Controller that the person was 62 years of age or older, or blind or disabled as described in Section 20640.3.",
    "(b) A statement showing the household income for the period set forth in Section 20503.",
    "(c) A statement describing the residential dwelling in such manner as the Controller may prescribe.",
    "(d) The name of the county in which the residential dwelling is located and the address of the residential dwelling.",
    "(e) The county assessor’s parcel number applicable to the property for which the claimant is applying for the postponement of property taxes.",
    "(f) Other information required by the Controller to establish eligibility."]
  -- CA:20640.10@RTC20640.10.1978576
  | .post20640_10 =>
    ["The Controller shall maintain a record of all persons who have received postponement amounts pursuant to this chapter. Such record shall include the name and address of the claimant, the name and address of the fee title owner of the real property, the name and address of any other party whose consent to the assignment is required by this chapter, and any other information deemed necessary by the Controller for administration purposes."]
  -- CA:20640.11@RTC20640.11.1978576
  | .post20640_11 =>
    ["All amounts postponed pursuant to this chapter shall be due if any of the following occurs:",
    "(a) The claimant ceases to occupy the residential dwelling as the principal place of residence, sells or otherwise disposes of his possessory interest, or the possessory interest agreement expires by its terms.",
    "(b) The claimant dies. However, if the surviving spouse or another person eligible to postpone pursuant to this chapter continues to occupy the residential dwelling, then the postponed amounts shall not be due unless such person dies, or ceases to occupy the residential dwelling.",
    "(c) The failure of the claimant, the fee title owner, or any owner of a prior recorded possessory interest to perform those acts required by a security interest holder which is senior to the state’s security interest for postponed amounts.",
    "(d) Postponement was erroneously allowed because eligibility requirements were not met."]
  -- CA:20640.12@RTC20640.12.1978576
  | .post20640_12 =>
    ["If the Controller determines that amounts postponed under this chapter have become due and payable, the Controller may take any or all of the following actions:",
    "(a) Demand payment of such amount from the claimant, the estate of any decedent claimant, or any person who was a cotenant with the claimant pursuant to the possessory interest agreement.",
    "(b) Direct the Department of General Services to sell any property pledged by the claimant as security for postponement.",
    "(c) Request the Attorney General to bring an action to recover amounts postponed under this chapter by the claimant.",
    "(d) Utilize any or all of the enforcement and foreclosure provisions set forth in Article 3, Chapter 6 of Part 1 of Division 4 of Title 2 of the Government Code."]
  -- CA:20641@RTC20641.201889618
  | .post20641 =>
    ["Forms filed pursuant to this part shall not be under oath but shall contain, or be verified by, a written declaration that they are made under the penalty of perjury. All forms filed pursuant to Chapter 1 (commencing with Section 20501) shall require such information as the Franchise Tax Board may from time to time prescribe, and shall be filed with the Franchise Tax Board. The Franchise Tax Board shall prepare blank forms for the claimant and shall distribute them throughout the state and furnish them upon application. All forms filed pursuant to Chapter 2 (commencing with Section 20581), Chapter 3 (commencing with Section 20625), Chapter 3.3 (commencing with Section 20639), or Chapter 3.5 (commencing with Section 20640), shall require such information as the Controller may from time to time prescribe, shall be filed with the Controller, and the Controller shall prepare such blank forms for the claimant and shall distribute them throughout the state and furnish them upon application."]
  -- CA:20641.5@RTC20641.5.1983105123
  | .post20641_5 =>
    ["If the Controller determines that good cause exists, a reasonable extension for filing a claim under Chapter 2 (commencing with Section 20581), Chapter 3 (commencing with Section 20625), Chapter 3.3 (commencing with Section 20639), or Chapter 3.5 (commencing with Section 20640) may be granted. However, no extension shall be granted beyond the fiscal year for which postponement is claimed."]
  -- CA:20642@RTC20642.200237412
  | .post20642 =>
    ["Except as otherwise expressly provided by this part, the Franchise Tax Board shall administer and enforce this part and the provisions of Chapter 7 (commencing with Section 19501) of Part 10.2 shall apply to this part."]
  -- CA:20643@RTC20643.1983105124
  | .post20643 =>
    ["If any claimant fails or refuses to furnish any information requested in writing by the Franchise Tax Board, pursuant to this part, Chapter 1 (commencing with Section 20501), or by the Controller, pursuant to Chapter 2 (commencing with Section 20581), Chapter 3 (commencing with Section 20625), Chapter 3.3 (commencing with Section 20639), or Chapter 3.5 (commencing with Section 20640) or files a fraudulent claim, the assistance or postponement authorized by this part shall be disallowed."]
  -- CA:20644@RTC20644.19771242
  | .post20644 =>
    ["Any claim for assistance or postponement which is less than that claimed on the form due to a mathematical error is not a fraudulent claim. Postponement or assistance of any amount erroneously claimed on the form is prohibited."]
  -- CA:20644.5@RTC20644.5.197843
  | .post20644_5 =>
    ["No interest shall be allowed on any assistance or postponement payment made to a claimant pursuant to this part."]
  -- CA:20645@RTC20645.200237413
  | .post20645 =>
    ["If the Franchise Tax Board determines that assistance has been erroneously granted under this part, or if a claimant is aggrieved by the denial in whole or in part for assistance, then the provisions in Chapters 2 (commencing with Section 18501), 4 (commencing with Section 19001), 5 (commencing with Section 19201), and 6 (commencing with Section 19301) of Part 10.2 shall apply, as if the amount in controversy was a tax, unless the context indicates otherwise. For the purposes of Chapter 7 (commencing with Section 19501) of Part 10.2 (relating to disclosure of information), a claim filed pursuant to this part shall be deemed a tax return and disclosure of information set forth therein is prohibited unless required for administrative purposes by the Franchise Tax Board or the Controller."]
  -- CA:20645.1@RTC20645.1.198092516.5
  | .post20645_1 =>
    ["If the Controller determines that postponement has been erroneously granted under this part, or if a claimant is aggrieved by the denial in whole or in part for postponement, the claimant shall have the right to appeal to the Controller or his designee under the appeal procedures established by the Controller’s office. For the purpose of this section, disclosure of information relating to an appeal by a claimant is prohibited unless required for administrative purposes by the Controller."]
  -- CA:20645.5@RTC20645.5.201738730
  | .post20645_5 =>
    ["(a) If a postponement claim under Chapter 2 (commencing with Section 20581), Chapter 3.3 (commencing with Section 20639), or Chapter 3.5 (commencing with Section 20640) is received by the Controller by February 10 for the fiscal year in which postponement is being claimed or by another date set by the Controller pursuant to Section 20622, then any delinquent penalties, costs, fees, and interest accrued for that fiscal year shall be canceled unless the failure to perfect the claim was due to willful neglect on the part of the claimant or representative.",
    "(b) In the event of willful neglect, a payment from the Controller for that current fiscal year can be used to pay delinquent taxes only if accompanied by sufficient amounts to pay all of the delinquent penalties, costs, fees, and interest. If an amount sufficient to pay all of the delinquent penalties, costs, fees, and interest is not received by the tax collector within 30 days from the date of the payment from the Controller, the tax collector may return the payment to the Controller to deny the postponement claim.",
    "(c) (1) The Controller shall notify the claimant in writing when the payment has been submitted to the tax collector.",
    "(2) In the event of willful neglect, in addition to the information required pursuant to paragraph (1), the Controller shall also notify the claimant in writing and provide a copy of the notification to the tax collector that a payment amount sufficient to pay all of the delinquent penalties, costs, fees, and interest must be received by the tax collector within 30 days from the date of the payment from the Controller to the county and that if this payment is not received by the tax collector, the tax collector may return the payment to the Controller to deny the postponement claim."]
  -- CA:20645.6@RTC20645.6.201738731
  | .post20645_6 =>
    ["(a) If the Controller denies a postponement claim under Chapter 2 (commencing with Section 20581), Chapter 3 (commencing with Section 20625), Chapter 3.3 (commencing with Section 20639), or Chapter 3.5 (commencing with Section 20640), and the denial is reversed after appeal pursuant to Section 20645.1, the Controller shall transfer funds to the county for the amount of the taxes. If the taxes for the fiscal year were previously paid, the county shall refund the overpayment to the taxpayer. If the taxes for the fiscal year are delinquent, any resulting penalties or interest shall be canceled.",
    "(b) The Controller shall notify the claimant in writing when a payment has been made pursuant to subdivision (a)."]
  -- CA:20645.7@RTC20645.7.1985106142
  | .post20645_7 =>
    ["(a) In addition to the criminal penalty provided by Section 20645.9, any tax preparer who endorses or otherwise negotiates (directly or through an agent) any warrant made with respect to assistance claimed under this part which is issued to a claimant (other than the tax preparer) shall pay a penalty of two hundred fifty dollars ($250) with respect to each such warrant. The preceding sentence does not apply with respect to the deposit by a bank (as defined by Section 581 of the Internal Revenue Code) of the full amount of the warrant in the claimant’s account in that bank for the benefit of the claimant.",
    "(b) For purposes of subdivision (a), “tax preparer” means any person who prepares for compensation, or who employs one or more persons to prepare for compensation, any claim for assistance under this part. For purposes of the preceding sentence, the preparation of a substantial portion of such a claim shall be treated as if it were the preparation of the claim.",
    "A person shall not be a “tax preparer” merely because the person does any of the following:",
    "(1) Furnishes typing, reproducing, or other mechanical assistance.",
    "(2) Prepares as a fiduciary a claim for assistance for any person.",
    "(c) This section does not apply where the tax preparer has advanced the taxpayer an amount of money equal to or greater than the amount of the taxpayer’s tax refund."]
  -- CA:20645.9@RTC20645.9.19827008
  | .post20645_9 =>
    ["Any tax preparer, as defined in subdivision (b) of Section 20645.7, who endorses or otherwise negotiates (directly or through an agent) any warrant made with respect to assistance claimed under this part which is issued to a claimant (other than the tax preparer) shall, in addition to other penalties provided by law, be guilty of a misdemeanor, and upon conviction thereof, shall be fined not more than one thousand dollars ($1,000) or imprisoned not more than one year, or both, together with the costs of prosecution.",
    "This section shall not apply where the tax preparer has advanced the taxpayer an amount of money equal to or greater than the amount of the taxpayer’s tax refund."]
  -- CA:20646@RTC20646.19771242
  | .post20646 =>
    ["Unless otherwise specifically provided, the provisions of any law effecting changes in this part shall be applied with respect to claims filed for property tax assistance for fiscal years beginning after enactment."]
end TaxLaw.IncomeDeductionsUnifiedEstateLaw
