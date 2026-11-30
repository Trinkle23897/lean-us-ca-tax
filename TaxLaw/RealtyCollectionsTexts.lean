import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.RealtyCollectionsLaw
open Lean

inductive Code where
  | ordinaryNovember
  | ordinaryFebruary
  | ordinarySequence
  | earlyDiscount
  | advanceDate
  | countyElection
  | securedLandCharge
  | chosenNovember
  | chosenFebruary
  | chosenSequence
  | noticePeriod
  | securedDecember
  | securedApril
  | shiftedDay
  | ordinaryCost
  | ordinaryPartial
  | electedDecember
  | electedApril
  | electedDay
  | electedCost
  | electedPartial
  | deductTaxes
  | disallowTaxes
  | statePropertyTaxes
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .ordinaryNovember => "2605"
  | .ordinaryFebruary => "2606"
  | .ordinarySequence => "2607"
  | .earlyDiscount => "2607.1"
  | .advanceDate => "2608"
  | .countyElection => "2700"
  | .securedLandCharge => "2700.1"
  | .chosenNovember => "2701"
  | .chosenFebruary => "2702"
  | .chosenSequence => "2703"
  | .noticePeriod => "2610.5"
  | .securedDecember => "2617"
  | .securedApril => "2618"
  | .shiftedDay => "2619"
  | .ordinaryCost => "2621"
  | .ordinaryPartial => "2636"
  | .electedDecember => "2704"
  | .electedApril => "2705"
  | .electedDay => "2705.5"
  | .electedCost => "2706"
  | .electedPartial => "2708"
  | .deductTaxes => "US:164"
  | .disallowTaxes => "US:275"
  | .statePropertyTaxes => "17220"

def Code.words : Code → List String
  -- CA:2605@RTC2605.19975464
  | .ordinaryNovember =>
    ["The following taxes on the secured roll are due and payable November 1:",
    "(a) All taxes on personal property.",
    "(b) Half the taxes on real property, and if the amount is not evenly divisible by two, the odd cent is also due and payable unless the roll shows the odd cent as part of the second installment."]
  -- CA:2606@RTC2606.19975465
  | .ordinaryFebruary =>
    ["The second half of taxes on real property on the secured roll is due and payable February 1."]
  -- CA:2607@RTC2607.19975466
  | .ordinarySequence =>
    ["The entire tax on real property may be paid when the first installment is due and payable or at any time thereafter until the properties on the current roll become tax defaulted. The second installment may be paid separately only if the first installment has been paid. The tax collector shall accept payment of current year taxes even though prior year delinquencies on the real property may exist. The acceptance of that payment shall not affect the validity of any sale in satisfaction of a lien for defaulted taxes."]
  -- CA:2607.1@RTC2607.1.19835344
  | .earlyDiscount =>
    ["Upon authorization of the board of supervisors, the tax collector shall accept payment of the second installment of the tax on real property at a discounted amount, as established annually by the board, if payment is made on or before the date the first installment is due."]
  -- CA:2608@RTC2608.1939154
  | .advanceDate =>
    ["The tax collector may fix a date preceding the due date when payments may be made."]
  -- CA:2700@RTC2700.2006538611
  | .countyElection =>
    ["Notwithstanding Sections 2605, 2606, 2607, 2617, 2618, 2621, and 2624, if so ordered by a resolution of the board of supervisors of any county, this chapter shall be applicable to that county, provided that the resolution shall be adopted prior to the time the county auditor is required to compute and enter on the secured roll the respective amounts due in installments as taxes for the assessment year in which the resolution becomes effective. This chapter shall apply only to that county and shall then apply until otherwise ordered by a resolution of the board of supervisors."]
  -- CA:2700.1@RTC2700.1.19611926
  | .securedLandCharge =>
    ["Notwithstanding the provisions of any other law, any tax, assessment, fee or charge to become a lien on land and to be collected with county taxes or other taxes or assessments collected on the secured roll shall be payable in two (2) installments as specified in this chapter."]
  -- CA:2701@RTC2701.1949246
  | .chosenNovember =>
    ["Half the taxes on real and personal property on the secured roll are due November 1st, and if the amount is not evenly divisible by two, the odd cent is also due unless the roll shows the odd cent as part of the second installment."]
  -- CA:2702@RTC2702.1955384
  | .chosenFebruary =>
    ["The second half of taxes on real and personal property on the secured roll is due February 1st."]
  -- CA:2703@RTC2703.19849888
  | .chosenSequence =>
    ["The entire tax on the secured roll may be paid when the first half is due. The first half may be paid separately when the first half is due or at any time thereafter until the properties on the current roll become tax defaulted. The second half may be paid separately only if the first half has been paid. The tax collector shall accept payment of current year taxes even though prior year delinquencies on the real property may exist. The acceptance of that payment shall not affect the validity of any sale in satisfaction of a lien for defaulted taxes."]
  -- CA:2610.5@RTC2610.5.199994123
  | .noticePeriod =>
    ["Annually, on or before November 1, the tax collector shall mail or electronically transmit a county tax bill or a copy thereof for every property on the secured roll. This requirement need not be met where no taxes are due. Failure to receive a tax bill shall not relieve the lien of taxes, nor shall it prevent the imposition of penalties imposed by this code. However, the penalty imposed for delinquent taxes as provided by any section of this code shall be canceled if the assessee or fee owner demonstrates to the tax collector that delinquency is due to the tax collector’s failure to mail or electronically transmit the tax bill to the address provided on the tax roll or electronic address provided and authorized by the taxpayer to the tax collector. Penalties imposed may be canceled if the board of supervisors, upon recommendation of the tax collector, has authorized the tax collector to establish, and the tax collector has so established, specific procedures for the consideration of penalty cancellations. Those procedures may provide that penalties imposed may be canceled by resolution of the county board of supervisors upon the recommendation of the tax collector if the assessees or fee owners demonstrate to the tax collector that the delinquency is due to the county’s failure to send a notice of taxes to the owner of property acquired after the lien date on the secured roll, provided payment of the amount of taxes due, minus any penalties and costs, is made no later than June 30 of the fiscal year in which the property owner is named as the assessee for taxes coming due.",
    "With respect to a late, amended, or corrected tax bill, the penalties imposed for delinquent taxes shall be canceled if the tax amount is paid within 30 days following the date that bill is mailed or electronically transmitted.",
    "Under no circumstance shall a taxpayer have fewer than 30 days to pay without penalty."]
  -- CA:2617@RTC2617.19915329
  | .securedDecember =>
    ["All taxes due November 1, if unpaid, are delinquent at 5 p.m., or the close of business, whichever is later, on December 10, and thereafter a delinquent penalty of 10 percent attaches to them."]
  -- CA:2618@RTC2618.199153210
  | .securedApril =>
    ["The second half of taxes on real property, if unpaid, is delinquent at 5 p.m., or the close of business, whichever is later, on April 10, and thereafter a delinquent penalty of 10 percent attaches to it."]
  -- CA:2619@RTC2619.199470520
  | .shiftedDay =>
    ["If December 10 or April 10 falls on Saturday, Sunday or a legal holiday, the time of delinquency is at 5 p.m., or the close of business, whichever is later, on the next business day. If the board of supervisors, by adoption of an ordinance or resolution, closes the county’s offices for business prior to the time of delinquency on the “next business day” or for that whole day, that day shall be considered a legal holiday for purposes of this section."]
  -- CA:2621@RTC2621.20224512
  | .ordinaryCost =>
    ["After the second installment of taxes on the secured roll is delinquent, the tax collector shall collect a cost of up to fifty-five dollars ($55), but no more than the actual cost, for preparing the delinquent tax records and giving notice of delinquency on each separate valuation on the secured roll of:",
    "(a) Real property, except possessory interests.",
    "(b) Possessory interests.",
    "(c) Personal property cross-secured to real property.",
    "The cost shall be collected even though the property appears on the roll due to a special assessment and no valuation of the property is given."]
  -- CA:2636@RTC2636.1979242
  | .ordinaryPartial =>
    ["Notwithstanding any other provision of law, in the case of a deficiency in the payment of taxes due and payable pursuant to this chapter, the tax collector, with the approval of the board of supervisors, may accept such partial payment from the taxpayer. Such partial payments are to be applied first to all penalties, interest and costs with the balance being applied to the taxes due. The difference between the amount paid by the taxpayer and the amount due shall be treated as a delinquent tax in the same manner as any other delinquent tax."]
  -- CA:2704@RTC2704.199153212
  | .electedDecember =>
    ["All taxes due November 1, if unpaid, are delinquent at 5 p.m., or the close of business, whichever is later, on December 10, and thereafter a delinquent penalty of 10 percent attaches to them."]
  -- CA:2705@RTC2705.199153213
  | .electedApril =>
    ["The second half of taxes on the secured roll, if unpaid, is delinquent at 5 p.m., or the close of business, whichever is later, on April 10, and thereafter a delinquent penalty of 10 percent attaches to it."]
  -- CA:2705.5@RTC2705.5.199470521
  | .electedDay =>
    ["If December 10 or April 10 falls on Saturday, Sunday or a legal holiday, the time of delinquency is at 5 p.m., or the close of business, whichever is later, on the next business day. If the board of supervisors, by adoption of an ordinance or resolution, closes the county’s offices for business prior to the time of delinquency on the “next business day” or for that whole day, that day shall be considered a legal holiday for purposes of this section."]
  -- CA:2706@RTC2706.20224513
  | .electedCost =>
    ["After the second installment of taxes on the secured roll is delinquent, the tax collector shall collect a cost of up to fifty-five dollars ($55), but no more than the actual cost, for preparing the delinquent tax records and giving notice of delinquency on each separate valuation on the secured roll of:",
    "(a) Real property, except possessory interests.",
    "(b) Possessory interests.",
    "(c) Personal property cross-secured to real property.",
    "The cost shall be collected even though the property appears on the roll due to a special assessment and no valuation of the property is given."]
  -- CA:2708@RTC2708.1979242
  | .electedPartial =>
    ["Notwithstanding any other provision of law, in the case of a deficiency in the payment of taxes due and payable pursuant to this chapter, the tax collector, with the approval of the board of supervisors, may accept such partial payment from the taxpayer. Such partial payments are to be applied first to all penalties, interest and costs with the balance being applied to the taxes due. The difference between the amount paid by the taxpayer and the amount due shall be treated as a delinquent tax in the same manner as any other delinquent tax."]
  -- US:164
  | .deductTaxes =>
    ["Except as otherwise provided in this section, the following taxes shall be allowed as a deduction for the taxable year within which paid or accrued:",
    "State and local, and foreign, real property taxes.",
    "State and local personal property taxes.",
    "State and local, and foreign, income, war profits, and excess profits taxes.",
    "The GST tax imposed on income distributions.",
    "In addition, there shall be allowed as a deduction State and local, and foreign, taxes not described in the preceding sentence which are paid or accrued within the taxable year in carrying on a trade or business or an activity described in section 212 (relating to expenses for production of income). Notwithstanding the preceding sentence, any tax (not described in the first sentence of this subsection) which is paid or accrued by the taxpayer in connection with an acquisition or disposition of property shall be treated as part of the cost of the acquired property or, in the case of a disposition, as a reduction in the amount realized on the disposition.",
    "For purposes of this section—",
    "The term “personal property tax” means an ad valorem tax which is imposed on an annual basis in respect of personal property.",
    "A State or local tax includes only a tax imposed by a State, a possession of the United States, or a political subdivision of any of the foregoing, or by the District of Columbia.",
    "A foreign tax includes only a tax imposed by the authority of a foreign country.",
    "The GST tax imposed on income distributions is—",
    "the tax imposed by section 2601, and",
    "any State tax described in section 2604 (as in effect before its repeal),",
    "but only to the extent such tax is imposed on a transfer which is included in the gross income of the distributee and to which section 666 does not apply.",
    "Any tax referred to in subparagraph (A) imposed with respect to a transfer occurring during the taxable year of the distributee (or, in the case of a taxable termination, the trust) which is paid not later than the time prescribed by law (including extensions) for filing the return with respect to such transfer shall be treated as having been paid on the last day of the taxable year in which the transfer was made.",
    "For purposes of subsection (a)—",
    "At the election of the taxpayer for the taxable year, subsection (a) shall be applied—",
    "without regard to the reference to State and local income taxes, and",
    "as if State and local general sales taxes were referred to in a paragraph thereof.",
    "The term “general sales tax” means a tax imposed at one rate with respect to the sale at retail of a broad range of classes of items.",
    "In the case of items of food, clothing, medical supplies, and motor vehicles—",
    "the fact that the tax does not apply with respect to some or all of such items shall not be taken into account in determining whether the tax applies with respect to a broad range of classes of items, and",
    "the fact that the rate of tax applicable with respect to some or all of such items is lower than the general rate of tax shall not be taken into account in determining whether the tax is imposed at one rate.",
    "Except in the case of a lower rate of tax applicable with respect to an item described in subparagraph (C), no deduction shall be allowed under this paragraph for any general sales tax imposed with respect to an item at a rate other than the general rate of tax.",
    "A compensating use tax with respect to an item shall be treated as a general sales tax. For purposes of the preceding sentence, the term “compensating use tax” means, with respect to any item, a tax which—",
    "is imposed on the use, storage, or consumption of such item, and",
    "is complementary to a general sales tax, but only if a deduction is allowable under this paragraph with respect to items sold at retail in the taxing jurisdiction which are similar to such item.",
    "In the case of motor vehicles, if the rate of tax exceeds the general rate, such excess shall be disregarded and the general rate shall be treated as the rate of tax.",
    "If the amount of any general sales tax is separately stated, then, to the extent that the amount so stated is paid by the consumer (other than in connection with the consumer’s trade or business) to the seller, such amount shall be treated as a tax imposed on, and paid by, such consumer.",
    "At the election of the taxpayer for the taxable year, the amount of the deduction allowed under this paragraph for such year shall be—",
    "the amount determined under this paragraph (without regard to this subparagraph) with respect to motor vehicles, boats, and other items specified by the Secretary, and",
    "the amount determined under tables prescribed by the Secretary with respect to items to which subclause (I) does not apply.",
    "The tables prescribed under clause (i)—",
    "shall reflect the provisions of this paragraph,",
    "shall be based on the average consumption by taxpayers on a State-by-State basis (as determined by the Secretary) of items to which clause (i)(I) does not apply, taking into account filing status, number of dependents, adjusted gross income, and rates of State and local general sales taxation, and",
    "need only be determined with respect to adjusted gross incomes up to the applicable amount (as determined under section 68(b) 1 1 See References in Text note below. ).",
    "In the case of an individual and a taxable year beginning after December 31, 2017 , 2 2 So in original. The comma probably should not appear. —",
    "foreign real property taxes shall not be taken into account under subsection (a)(1), and",
    "the aggregate amount of taxes taken into account under paragraphs (1), (2), and (3) of subsection (a) and paragraph (5) of this subsection for any taxable year shall not exceed the applicable limitation amount (half the applicable limitation amount in the case of a married individual filing a separate return).",
    "The preceding sentence shall not apply to any foreign taxes described in subsection (a)(3) or to any taxes described in paragraph (1) and (2) of subsection (a) which are paid or accrued in carrying on a trade or business or an activity described in section 212. For purposes of subparagraph (B), an amount paid in a taxable year beginning before January 1, 2018 , with respect to a State or local income tax imposed for a taxable year beginning after December 31, 2017 , shall be treated as paid on the last day of the taxable year for which such tax is so imposed.",
    "For purposes of paragraph (6), the term “applicable limitation amount” means—",
    "in the case of any taxable year beginning in calendar year 2025, $40,000,",
    "in the case of any taxable year beginning in calendar year 2026, $40,400,",
    "in the case of any taxable year beginning after calendar year 2026 and before 2030, 101 percent of the dollar amount in effect under this subparagraph for taxable years beginning in the preceding calendar year, and",
    "in the case of any taxable year beginning after calendar year 2029, $10,000.",
    "Except as provided in clause (iii), in the case of any taxable year beginning before January 1, 2030 , the applicable limitation amount shall be reduced by 30 percent of the excess (if any) of the taxpayer’s modified adjusted gross income over the threshold amount (half the threshold amount in the case of a married individual filing a separate return).",
    "For purposes of this subparagraph, the term “threshold amount” means—",
    "in the case of any taxable year beginning in calendar year 2025, $500,000,",
    "in the case of any taxable year beginning in calendar year 2026, $505,000, and",
    "in the case of any taxable year beginning after calendar year 2026, 101 percent of the dollar amount in effect under this subparagraph for taxable years beginning in the preceding calendar year.",
    "The reduction under clause (i) shall not result in the applicable limitation amount being less than $10,000.",
    "For purposes of this paragraph, the term “modified adjusted gross income” means adjusted gross income increased by any amount excluded from gross income under section 911, 931, or 933.",
    "No deduction shall be allowed for the following taxes:",
    "Taxes assessed against local benefits of a kind tending to increase the value of the property assessed; but this paragraph shall not prevent the deduction of so much of such taxes as is properly allocable to maintenance or interest charges.",
    "Taxes on real property, to the extent that subsection (d) requires such taxes to be treated as imposed on another taxpayer.",
    "For purposes of subsection (a), if real property is sold during any real property tax year, then—",
    "so much of the real property tax as is properly allocable to that part of such year which ends on the day before the date of the sale shall be treated as a tax imposed on the seller, and",
    "so much of such tax as is properly allocable to that part of such year which begins on the date of the sale shall be treated as a tax imposed on the purchaser.",
    "In the case of any sale of real property, if—",
    "a taxpayer may not, by reason of his method of accounting, deduct any amount for taxes unless paid, and",
    "the other party to the sale is (under the law imposing the real property tax) liable for the real property tax for the real property tax year,",
    "then for purposes of subsection (a) the taxpayer shall be treated as having paid, on the date of the sale, so much of such tax as, under paragraph (1) of this subsection, is treated as imposed on the taxpayer. For purposes of the preceding sentence, if neither party is liable for the tax, then the party holding the property at the time the tax becomes a lien on the property shall be considered liable for the real property tax for the real property tax year.",
    "In the case of any sale of real property, if the taxpayer’s taxable income for the taxable year during which the sale occurs is computed under an accrual method of accounting, and if no election under section 461(c) (relating to the accrual of real property taxes) applies, then, for purposes of subsection (a), that portion of such tax which—",
    "is treated, under paragraph (1) of this subsection, as imposed on the taxpayer, and",
    "may not, by reason of the taxpayer’s method of accounting, be deducted by the taxpayer for any taxable year,",
    "shall be treated as having accrued on the date of the sale.",
    "Where a corporation pays a tax imposed on a shareholder on his interest as a shareholder, and where the shareholder does not reimburse the corporation, then—",
    "the deduction allowed by subsection (a) shall be allowed to the corporation; and",
    "no deduction shall be allowed the shareholder for such tax.",
    "In the case of an individual, in addition to the taxes described in subsection (a), there shall be allowed as a deduction for the taxable year an amount equal to one-half of the taxes imposed by section 1401 (other than the taxes imposed by section 1401(b)(2)) for such taxable year.",
    "For purposes of this chapter, the deduction allowed by paragraph (1) shall be treated as attributable to a trade or business carried on by the taxpayer which does not consist of the performance of services by the taxpayer as an employee.",
    "For provisions disallowing any deduction for certain taxes, see section 275.",
    "For treatment of taxes imposed by Indian tribal governments (or their subdivisions), see section 7871."]
  -- US:275
  | .disallowTaxes =>
    ["No deduction shall be allowed for the following taxes:",
    "Federal income taxes, including—",
    "the tax imposed by section 3101 (relating to the tax on employees under the Federal Insurance Contributions Act);",
    "the taxes imposed by sections 3201 and 3211 (relating to the taxes on railroad employees and railroad employee representatives); and",
    "the tax withheld at source on wages under section 3402.",
    "Federal war profits and excess profits taxes.",
    "Estate, inheritance, legacy, succession, and gift taxes.",
    "Income, war profits, and excess profits taxes imposed by the authority of any foreign country or possession of the United States if the taxpayer chooses to take to any extent the benefits of section 901.",
    "Taxes on real property, to the extent that section 164(d) requires such taxes to be treated as imposed on another taxpayer.",
    "Taxes imposed by chapters 37, 41, 42, 43, 44, 45, 46, 50A, and 54.",
    "Paragraph (1) shall not apply to any taxes to the extent such taxes are allowable as a deduction under section 164(f).",
    "For disallowance of certain other taxes, see section 164(c)."]
  -- CA:17220@RTC17220.202523133
  | .statePropertyTaxes =>
    ["(a) Section 164(a)(3) of the Internal Revenue Code, relating to the deductibility of state, local, and foreign income, war profits, and excess profits taxes, shall not apply.",
    "(b) Section 164(b)(5) of the Internal Revenue Code, relating to general sales taxes, shall not apply.",
    "(c) Section 164(b)(6) of the Internal Revenue Code, relating to the limitation on individual deductions for taxable years 2018 to 2025, shall not apply.",
    "(d) In addition to the provisions of Section 164(c) of the Internal Revenue Code, relating to deduction denied in case of certain taxes, no deduction shall be allowed for any tax imposed under Chapter 10.5 (commencing with Section 17935), Chapter 10.6 (commencing with Section 17941), or Chapter 10.7 (commencing with Section 17948) of this part or under Part 11 (commencing with Section 23001)."]
end TaxLaw.RealtyCollectionsLaw
