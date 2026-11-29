import TaxLaw.RateRuling
import TaxLaw.ReadingGroup
namespace TaxLaw.Assess
open Lean
-- Fixed operative texts. The importer independently checks the text and
-- version, paragraph by paragraph. This check cannot settle interpretation.
inductive Code where
  | titleTest
  | usTable
  | claimedIncome
  | marriedTest
  | place
  | notResident
  | mixedYear
  | presumption
  | former
  | adoptMarried
  | registeredPair
  | incomeTax
  | preempts
  | adoptHead
  | healthTax
  | jointRate
  | adoptWidow
  | stateTable
  | stateRight
  deriving DecidableEq,Repr,ToJson,FromJson
def Code.words : Code → List String
  -- US:2
  | .titleTest => 
    ["For purposes of section 1, the term “surviving spouse” means a taxpayer—",
     "whose spouse died during either of his two taxable years immediately preceding the taxable year, and",
     "who maintains as his home a household which constitutes for the taxable year the principal place of abode (as a member of such household) of a dependent (i) who (within the meaning of section 152, determined without regard to subsections (b)(1), (b)(2), and (d)(1)(B) thereof) is a son, stepson, daughter, or stepdaughter of the taxpayer, and (ii) with respect to whom the taxpayer is entitled to a deduction for the taxable year under section 151.",
     "For purposes of this paragraph, an individual shall be considered as maintaining a household only if over half of the cost of maintaining the household during the taxable year is furnished by such individual.",
     "Notwithstanding paragraph (1), for purposes of section 1 a taxpayer shall not be considered to be a surviving spouse—",
     "if the taxpayer has remarried at any time before the close of the taxable year, or",
     "unless, for the taxpayer’s taxable year during which his spouse died, a joint return could have been made under the provisions of section 6013 (without regard to subsection (a)(3) thereof).",
     "If an individual was in a missing status (within the meaning of section 6013(f)(3)) as a result of service in a combat zone (as determined for purposes of section 112) and if such individual remains in such status until the date referred to in subparagraph (A) or (B), then, for purposes of paragraph (1)(A), the date on which such individual died shall be treated as the earlier of the date determined under subparagraph (A) or the date determined under subparagraph (B):",
     "the date on which the determination is made under section 556 of title 37 of the United States Code or under section 5566 of title 5 of such Code (whichever is applicable) that such individual died while in such missing status, or",
     "except in the case of the combat zone designated for purposes of the Vietnam conflict, the date which is 2 years after the date designated under section 112 as the date of termination of combatant activities in that zone.",
     "For purposes of this subtitle, an individual shall be considered a head of a household if, and only if, such individual is not married at the close of his taxable year, is not a surviving spouse (as defined in subsection (a)), and either—",
     "maintains as his home a household which constitutes for more than one-half of such taxable year the principal place of abode, as a member of such household, of—",
     "a qualifying child of the individual (as defined in section 152(c), determined without regard to section 152(e)), but not if such child—",
     "is married at the close of the taxpayer’s taxable year, and",
     "is not a dependent of such individual by reason of section 152(b)(2) or 152(b)(3), or both, or",
     "any other person who is a dependent of the taxpayer, if the taxpayer is entitled to a deduction for the taxable year for such person under section 151, or",
     "maintains a household which constitutes for such taxable year the principal place of abode of the father or mother of the taxpayer, if the taxpayer is entitled to a deduction for the taxable year for such father or mother under section 151.",
     "For purposes of this paragraph, an individual shall be considered as maintaining a household only if over half of the cost of maintaining the household during the taxable year is furnished by such individual.",
     "For purposes of this subsection—",
     "an individual who is legally separated from his spouse under a decree of divorce or of separate maintenance shall not be considered as married;",
     "a taxpayer shall be considered as not married at the close of his taxable year if at any time during the taxable year his spouse is a nonresident alien; and",
     "a taxpayer shall be considered as married at the close of his taxable year if his spouse (other than a spouse described in subparagraph (B)) died during the taxable year.",
     "Notwithstanding paragraph (1), for purposes of this subtitle a taxpayer shall not be considered to be a head of a household—",
     "if at any time during the taxable year he is a nonresident alien; or",
     "by reason of an individual who would not be a dependent for the taxable year but for—",
     "subparagraph (H) of section 152(d)(2), or",
     "paragraph (3) of section 152(d).",
     "For purposes of this part, an individual shall be treated as not married at the close of the taxable year if such individual is so treated under the provisions of section 7703(b).",
     "In the case of a nonresident alien individual, the taxes imposed by sections 1 and 55 shall apply only as provided by section 871 or 877.",
     "For definition of taxable income, see section 63."]
  -- US:3
  | .usTable => (TableReading.wording false "").map Prod.snd
  -- US:1341
  | .claimedIncome => 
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
  -- US:7703
  | .marriedTest => 
    ["For purposes of part V of subchapter B of chapter 1 and those provisions of this title which refer to this subsection—",
     "the determination of whether an individual is married shall be made as of the close of his taxable year; except that if his spouse dies during his taxable year such determination shall be made as of the time of such death; and",
     "an individual legally separated from his spouse under a decree of divorce or of separate maintenance shall not be considered as married.",
     "For purposes of those provisions of this title which refer to this subsection, if—",
     "an individual who is married (within the meaning of subsection (a)) and who files a separate return maintains as his home a household which constitutes for more than one-half of the taxable year the principal place of abode of a child (within the meaning of section 152(f)(1)) with respect to whom such individual is entitled to a deduction for the taxable year under section 151 (or would be so entitled but for section 152(e)),",
     "such individual furnishes over one-half of the cost of maintaining such household during the taxable year, and",
     "during the last 6 months of the taxable year, such individual’s spouse is not a member of such household,",
     "such individual shall not be considered as married."]
  -- CA:17014
  | .place => 
    ["(a) “Resident” includes:",
     "(1) Every individual who is in this state for other than a temporary or transitory purpose.",
     "(2) Every individual domiciled in this state who is outside the state for a temporary or transitory purpose.",
     "(b) Any individual (and spouse) who is domiciled in this state shall be considered outside this state for a temporary or transitory purpose while that individual:",
     "(1) Holds an elective office of the government of the United States, or",
     "(2) Is employed on the staff of an elective officer in the legislative branch of the government of the United States as described in paragraph (1), or",
     "(3) Holds an appointive office in the executive branch of the government of the United States (other than the armed forces of the United States or career appointees in the United States Foreign Service) if the appointment to that office was by the President of the United States and subject to confirmation by the Senate of the United States and whose tenure of office is at the pleasure of the President of the United States.",
     "(c) Any individual who is a resident of this state continues to be a resident even though temporarily absent from the state.",
     "(d) For any taxable year beginning on or after January 1, 1994, any individual domiciled in this state who is absent from the state for an uninterrupted period of at least 546 consecutive days under an employment-related contract shall be considered outside this state for other than a temporary or transitory purpose.",
     "(1)For purposes of this subdivision, returns to this state, totaling in the aggregate not more than 45 days during a taxable year, shall be disregarded.",
     "(2)This subdivision shall not apply to any individual, including any spouse described in paragraph (3), who has income from stocks, bonds, notes, or other intangible personal property in excess of two hundred thousand dollars ($200,000) in any taxable year in which the employment-related contract is in effect. In the case of an individual who is married, this paragraph shall be applied to the income of each spouse separately.",
     "(3)Any spouse who is absent from the state for an uninterrupted period of at least 546 consecutive days to accompany a spouse who, under this subdivision, is considered outside this state for other than a temporary or transitory purpose shall, for purposes of this subdivision, also be considered outside this state for other than a temporary or transitory purpose.",
     "(4) This subdivision shall not apply to any individual if the principal purpose of the individual’s absence from this state is to avoid any tax imposed by this part."]
  -- CA:17015
  | .notResident => 
    ["“Nonresident” means every individual other than a resident."]
  -- CA:17015.5
  | .mixedYear => 
    ["For purposes of Part 10.2 (commencing with Section 18401) and this part, the term “part-year resident” means a taxpayer who meets both of the following conditions during the same taxable year.",
     "(a) Is a resident of this state during a portion of the taxable year.",
     "(b) Is a nonresident of this state during a portion of the taxable year."]
  -- CA:17016
  | .presumption => 
    ["Every individual who spends in the aggregate more than nine months of the taxable year within this State shall be presumed to be a resident. The presumption may be overcome by satisfactory evidence that the individual is in the State for a temporary or transitory purpose."]
  -- CA:17021
  | .former => 
    ["As used in this part, if the spouses therein referred to are divorced or their registered domestic partnership has been terminated, wherever appropriate to the meaning of this part, the term “spouse” shall be read “former spouse.”"]
  -- CA:17021.5
  | .adoptMarried => 
    ["Section 7703 of the Internal Revenue Code, relating to determination of marital status, shall apply, except as otherwise provided."]
  -- CA:17021.7
  | .registeredPair => 
    ["(a) (1) For purposes of this part, the domestic partner of the taxpayer shall be treated as the spouse of the taxpayer for purposes of applying only Sections 105(b), 106(a), 162(l), 162(n), and 213(a) of the Internal Revenue Code and for purposes of determining whether an individual is the taxpayer’s “dependent” or “member of their family” as these terms are used in those sections.",
     "(2) This subdivision shall apply to each taxable year beginning on or after January 1, 2002.",
     "(b) (1) Except as otherwise provided, the domestic partner or former domestic partner of a taxpayer shall be treated as the spouse or former spouse of that taxpayer for purposes of applying provisions of this part, Part 10.2 (commencing with Section 18401), Part 10.7 (commencing with Section 21001), and Part 11 (commencing with Section 23001), and for purposes of applying provisions of the Internal Revenue Code that are applicable for purposes of this part, Part 10.2, Part 10.7, or Part 11.",
     "(2) A domestic partner shall not be treated as the spouse of a taxpayer as required by paragraph (1) in the following circumstances:",
     "(A) Where the treatment would result in the classification of a business entity for purposes of this part, Part 10.2, or Part 11 that would be different than the classification of that business entity for federal income tax purposes.",
     "(B) Where the treatment required by paragraph (1) would result in disqualification for federal income tax purposes of a plan that otherwise qualifies under Section 401(a) of the Internal Revenue Code.",
     "(C) Where the treatment would result in a tax-favored account that would not be qualified as a tax-favored account for federal income tax purposes. For purposes of this subparagraph, “tax-favored account” means an individual account, plan, or arrangement that is exempt from income tax under Chapter 1 of the Internal Revenue Code, including an individual retirement account, as described in Section 408 of the Internal Revenue Code, an Archer MSA, as described in Section 220 of the Internal Revenue Code, a qualified tuition program, as described in Section 529 of the Internal Revenue Code, and a Coverdell education savings account, as described in Section 530 of the Internal Revenue Code.",
     "(3) The amendments made by the act adding this subdivision shall be operative for each taxable year beginning on or after January 1, 2007.",
     "(c) For purposes of this section, the term “domestic partner” means an individual partner in a domestic partner relationship within the meaning of Section 297 of the Family Code."]
  -- CA:17041
  | .incomeTax => 
    ["(a) (1) There shall be imposed for each taxable year upon the entire taxable income of every resident of this state who is not a part-year resident, except the head of a household as defined in Section 17042, taxes in the following amounts and at the following rates upon the amount of taxable income computed for the taxable year as if the resident were a resident of this state for the entire taxable year and for all prior taxable years for any carryover items, deferred income, suspended losses, or suspended deductions:",
     "If the taxable income is: | The tax is: Not over $3,650 | 1% of the taxable income Over $3,650 but not over $8,650 | $36.50 plus 2% of the excess over $3,650 Over $8,650 but not over $13,650 | $136.50 plus 4% of the excess over $8,650 Over $13,650 but not over $18,950 | $336.50 plus 6% of the excess over $13,650 Over $18,950 but not over $23,950 | $654.50 plus 8% of the excess over $18,950 Over $23,950 | $1,054.50 plus 9.3% of the excess over $23,950",
     "(2) For taxable years beginning on or after January 1, 2009, and before January 1, 2011, the percentages specified in the table in paragraph (1) shall be increased by adding 0.25 percent to each percentage.",
     "(b) (1) There shall be imposed for each taxable year upon the taxable income of every nonresident or part-year resident, except the head of a household as defined in Section 17042, a tax as calculated in paragraph (2).",
     "(2) The tax imposed under paragraph (1) shall be calculated by multiplying the “taxable income of a nonresident or part-year resident,” as defined in subdivision (i), by a rate (expressed as a percentage) equal to the tax computed under subdivision (a) on the entire taxable income of the nonresident or part-year resident as if the nonresident or part-year resident were a resident of this state for the taxable year and as if the nonresident or part-year resident were a resident of this state for all prior taxable years for any carryover items, deferred income, suspended losses, or suspended deductions, divided by the amount of that income.",
     "(c) (1) There shall be imposed for each taxable year upon the entire taxable income of every resident of this state who is not a part-year resident for that taxable year, when the resident is the head of a household, as defined in Section 17042, taxes in the following amounts and at the following rates upon the amount of taxable income computed for the taxable year as if the resident were a resident of the state for the entire taxable year and for all prior taxable years for carryover items, deferred income, suspended losses, or suspended deductions:",
     "If the taxable income is: | The tax is: Not over $7,300 | 1% of the taxable income Over $7,300 but not over $17,300 | $73 plus 2% of the excess over $7,300 Over $17,300 but not over $22,300 | $273 plus 4% of the excess over $17,300 Over $22,300 but not over $27,600 | $473 plus 6% of the excess over $22,300 Over $27,600 but not over $32,600 | $791 plus 8% of the excess over $27,600 Over $32,600 | $1,191 plus 9.3% of the excess over $32,600",
     "(2) For taxable years beginning on or after January 1, 2009, and before January 1, 2011, the percentages specified in the table in paragraph (1) shall be increased by adding 0.25 percent to each percentage.",
     "(d) (1) There shall be imposed for each taxable year upon the taxable income of every nonresident or part-year resident when the nonresident or part-year resident is the head of a household, as defined in Section 17042, a tax as calculated in paragraph (2).",
     "(2) The tax imposed under paragraph (1) shall be calculated by multiplying the “taxable income of a nonresident or part-year resident,” as defined in subdivision (i), by a rate (expressed as a percentage) equal to the tax computed under subdivision (c) on the entire taxable income of the nonresident or part-year resident as if the nonresident or part-year resident were a resident of this state for the taxable year and as if the nonresident or part-year resident were a resident of this state for all prior taxable years for any carryover items, deferred income, suspended losses, or suspended deductions, divided by the amount of that income.",
     "(e) There shall be imposed for each taxable year upon the taxable income of every estate, trust, or common trust fund taxes equal to the amount computed under subdivision (a) for an individual having the same amount of taxable income.",
     "(f) The tax imposed by this part is not a surtax.",
     "(g) (1) Section 1(g) of the Internal Revenue Code, relating to certain unearned income of children taxed as if parent’s income, shall apply, except as otherwise provided.",
     "(2) Section 1(g)(7)(B)(ii)(II) of the Internal Revenue Code is modified, for purposes of this part, by substituting “1 percent” for “10 percent.”",
     "(h) For each taxable year beginning on or after January 1, 1988, the Franchise Tax Board shall recompute the income tax brackets prescribed in subdivisions (a) and (c). That computation shall be made as follows:",
     "(1) The California Department of Industrial Relations shall transmit annually to the Franchise Tax Board the percentage change in the California Consumer Price Index for all items from June of the prior calendar year to June of the current calendar year, no later than August 1 of the current calendar year.",
     "(2) The Franchise Tax Board shall do both of the following:",
     "(A) Compute an inflation adjustment factor by adding 100 percent to the percentage change figure that is furnished pursuant to paragraph (1) and dividing the result by 100.",
     "(B) Multiply the preceding taxable year income tax brackets by the inflation adjustment factor determined in subparagraph (A) and round off the resulting products to the nearest one dollar ($1).",
     "(i) (1) For purposes of this part, the term “taxable income of a nonresident or part-year resident” includes each of the following:",
     "(A) For any part of the taxable year during which the taxpayer was a resident of this state (as defined by Section 17014), all items of gross income and all deductions, regardless of source.",
     "(B) For any part of the taxable year during which the taxpayer was not a resident of this state, gross income and deductions derived from sources within this state, determined in accordance with Article 9 of Chapter 3 (commencing with Section 17301) and Chapter 11 (commencing with Section 17951).",
     "(2) For purposes of computing “taxable income of a nonresident or part-year resident” under paragraph (1), the amount of any net operating loss sustained in any taxable year during any part of which the taxpayer was not a resident of this state shall be limited to the sum of the following:",
     "(A) The amount of the loss attributable to the part of the taxable year in which the taxpayer was a resident.",
     "(B) The amount of the loss which, during the part of the taxable year the taxpayer is not a resident, is attributable to California source income and deductions allowable in arriving at taxable income of a nonresident or part-year resident.",
     "(3) For purposes of computing “taxable income of a nonresident or part-year resident” under paragraph (1), any carryover items, deferred income, suspended losses, or suspended deductions shall only be includable or allowable to the extent that the carryover item, deferred income, suspended loss, or suspended deduction was derived from sources within this state, calculated as if the nonresident or part-year resident, for the portion of the year he or she was a nonresident, had been a nonresident for all prior years."]
  -- CA:17041.5
  | .preempts => 
    ["Notwithstanding any statute, ordinance, regulation, rule or decision to the contrary, no city, county, city and county, governmental subdivision, district, public and quasi-public corporation, municipal corporation, whether incorporated or not or whether chartered or not, shall levy or collect or cause to be levied or collected any tax upon the income, or any part thereof, of any person, resident or nonresident.",
     "This section shall not be construed so as to prohibit the levy or collection of any otherwise authorized license tax upon a business measured by or according to gross receipts."]
  -- CA:17042
  | .adoptHead => 
    ["Section 2(b) and (c) of the Internal Revenue Code, relating to definitions of head of household and certain married individuals living apart, respectively, shall apply, except as otherwise provided."]
  -- CA:17043
  | .healthTax => (Imposition.wording "" .stateSurcharge).map Prod.snd
  -- CA:17045
  | .jointRate => 
    ["In the case of a joint return of spouses under Section 18521, the tax imposed by Section 17041 shall be twice the tax which would be imposed if the taxable income were cut in one-half.",
     "For purposes of this section, a return of a surviving spouse (as defined in Section 17046) shall be treated as a joint return of spouses."]
  -- CA:17046
  | .adoptWidow => 
    ["For purposes of this part, “surviving spouse” has the same meaning as that term is defined by Section 2(a) of the Internal Revenue Code."]
  -- CA:17048
  | .stateTable => (TableReading.wording true "").map Prod.snd
  -- CA:17049
  | .stateRight => 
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
end TaxLaw.Assess
