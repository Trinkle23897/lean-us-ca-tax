import TaxLaw.FormerBuiltInDates
namespace TaxLaw.SubSLaw
open Lean
-- Compare complete normalized bodies. Only the listed questions have semantics here.
inductive Code where
  | fringe
  | statePerks
  | foreign
  | year
  | early
  | omitted
  | investment
  | caExcess
  | caDecision
  | years
  | choice
  | stateS
  | small
  | caSubs
  | cRules
  | caChoice
  | conversion
  | caBuilt
  | cost
  | deathDate
  | member
  | limits
  | pay
  | entity
  | income
  | credits
  | adopted
  | pastC
  | pastBuilt
  deriving DecidableEq,Repr,ToJson,FromJson
def Code.words : Code → List String
  -- US:1372
  | .fringe =>
    ["For purposes of applying the provisions of this subtitle which relate to employee fringe benefits—",
     "the S corporation shall be treated as a partnership, and",
     "any 2-percent shareholder of the S corporation shall be treated as a partner of such partnership.",
     "For purposes of this section, the term “2-percent shareholder” means any person who owns (or is considered as owning within the meaning of section 318) on any day during the taxable year of the S corporation more than 2 percent of the outstanding stock of such corporation or stock possessing more than 2 percent of the total combined voting power of all stock of such corporation."]
  -- CA:23807@RTC23807.1987113955
  | .statePerks =>
    ["Section 1372 of the Internal Revenue Code shall be modified so that references to partnership treatment shall be to Internal Revenue Code partnership provisions, as modified by Part 10 (commencing with Section 17001)."]
  -- US:1373
  | .foreign =>
    ["For purposes of subparts A and F of part III, and part V, of subchapter N (relating to income from sources without the United States)—",
     "an S corporation shall be treated as a partnership, and",
     "the shareholders of such corporation shall be treated as partners of such partnership.",
     "For purposes of section 904(f) (relating to recapture of overall foreign loss), the making or termination of an election to be treated as an S corporation shall be treated as a disposition of the business."]
  -- US:1378
  | .year =>
    ["For purposes of this subtitle, the taxable year of an S corporation shall be a permitted year.",
     "For purposes of this section, the term “permitted year” means a taxable year which—",
     "is a year ending December 31, or",
     "is any other accounting period for which the corporation establishes a business purpose to the satisfaction of the Secretary.",
     "For purposes of paragraph (2), any deferral of income to shareholders shall not be treated as a business purpose."]
  -- US:1379
  | .early =>
    ["Any election made under section 1372(a) (as in effect before the enactment of the Subchapter S Revision Act of 1982) shall be treated as an election made under section 1362.",
     "Any references in this title to a provision of this subchapter shall, to the extent not inconsistent with the purposes of this subchapter, include a reference to the corresponding provision as in effect before the enactment of the Subchapter S Revision Act of 1982.",
     "If a corporation was an electing small business corporation for the last preenactment year, subsections (f) and (d) of section 1375 (as in effect before the enactment of the Subchapter S Revision Act of 1982) shall continue to apply with respect to distributions of undistributed taxable income for any taxable year beginning before January 1, 1983 .",
     "If a corporation was an electing small business corporation for the last preenactment year and is an S corporation for the 1st postenactment year, any carryforward to the 1st post­enactment year which arose in a taxable year for which the corporation was an electing small business corporation shall be treated as arising in the 1st postenactment year.",
     "For purposes of this subsection—",
     "The term “last preenactment year” means the last taxable year of a corporation which begins before January 1, 1983 .",
     "The term “1st postenactment year” means the 1st taxable year of a corporation which begins after December 31, 1982 ."]
  -- CA:23808@RTC23808.19881164
  | .omitted =>
    ["Sections 1373 and 1379 of the Internal Revenue Code shall not be applicable."]
  -- US:1375
  | .investment =>
    ["If for the taxable year an S corporation has—",
     "accumulated earnings and profits at the close of such taxable year, and",
     "gross receipts more than 25 percent of which are passive investment income,",
     "then there is hereby imposed a tax on the income of such corporation for such taxable year. Such tax shall be computed by multiplying the excess net passive income by the highest rate of tax specified in section 11(b).",
     "For purposes of this section—",
     "Except as provided in subparagraph (B), the term “excess net passive income” means an amount which bears the same ratio to the net passive income for the taxable year as—",
     "the amount by which the passive investment income for the taxable year exceeds 25 percent of the gross receipts for the taxable year, bears to",
     "the passive investment income for the taxable year.",
     "The amount of the excess net passive income for any taxable year shall not exceed the amount of the corporation’s taxable income for such taxable year as determined under section 63(a)—",
     "without regard to the deductions allowed by part VIII of subchapter B (other than the deduction allowed by section 248, relating to organization expenditures), and",
     "without regard to the deduction under section 172.",
     "The term “net passive income” means—",
     "passive investment income, reduced by",
     "the deductions allowable under this chapter which are directly connected with the production of such income (other than deductions allowable under section 172 and part VIII of subchapter B).",
     "The terms “passive investment income” and “gross receipts” have the same respective meanings as when used in paragraph (3) of section 1362(d).",
     "Notwithstanding paragraph (3), the amount of passive investment income shall be determined by not taking into account any recognized built-in gain or loss of the S corporation for any taxable year in the recognition period. Terms used in the preceding sentence shall have the same respective meanings as when used in section 1374.",
     "No credit shall be allowed under part IV of subchapter A of this chapter (other than section 34) against the tax imposed by subsection (a).",
     "If the S corporation establishes to the satisfaction of the Secretary that—",
     "it determined in good faith that it had no accumulated earnings and profits at the close of a taxable year, and",
     "during a reasonable period of time after it was determined that it did have accumulated earnings and profits at the close of such taxable year such earnings and profits were distributed,",
     "the Secretary may waive the tax imposed by subsection (a) for such taxable year."]
  -- CA:23811@RTC23811.200326813
  | .caExcess =>
    ["Except as otherwise provided in this section, there is hereby imposed a tax on passive investment income attributable to California sources, determined in accordance with the provisions of Section 1375 of the Internal Revenue Code, relating to tax imposed on passive investment income, as modified by this section.",
     "(a) The tax imposed under this section may not be imposed on an “S corporation” that has no excess net passive income for federal income tax purposes determined in accordance with Section 1375 of the Internal Revenue Code.",
     "(b) (1) The rate of tax shall be equal to the rate of tax imposed under Section 23151 in lieu of Section 11(b) of the Internal Revenue Code.",
     "(2) In the case of an “S corporation” that is also a financial corporation, the rate of tax specified in paragraph (1) shall be increased by the excess of the rate imposed under Section 23183 over the rate imposed under Section 23151.",
     "(c) Section 1375(c)(1) of the Internal Revenue Code, relating to credits, is modified to provide that the tax imposed under subdivision (a) may not be reduced by any credits allowed under this part.",
     "(d) The term “subchapter C earnings and profits” or “accumulated earnings and profits” as used in Section 1375 of the Internal Revenue Code shall mean the “subchapter C earnings and profits” of the corporation attributable to California sources determined under this part, modified as provided in subdivision (e).",
     "(e) (1) In the case of a corporation that is an “S corporation” for purposes of this part for its first taxable year for which it has in effect a valid federal S election, there shall be allowed as a deduction in determining that corporation’s “subchapter C earnings and profits” at the close of any taxable year the amount of any consent dividend (as provided in paragraph (2)) paid after the close of that taxable year.",
     "(2) In the event there is a determination that a corporation described in paragraph (1) has “subchapter C earnings and profits” at the close of any taxable year, that corporation shall be entitled to distribute a consent dividend to its shareholders. The amount of the consent dividend may not exceed the difference between the corporation’s “subchapter C earnings and profits” determined under subdivision (d) at the close of the taxable year with respect to which the determination is made and the corporation’s “subchapter C earnings and profits” for federal income tax purposes at the same date. A consent dividend must be paid within 90 days of the date of the determination that the corporation has “subchapter C earnings and profits.” For this purpose, the date of a determination means the effective date of a closing agreement pursuant to Section 19441, the date an assessment of tax imposed by this section becomes final, or the date of execution by the corporation of an agreement with the Franchise Tax Board relating to liability for the tax imposed by this section. For purposes of Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), and this part, a corporation must make the election provided in Section 1368(e)(3) of the Internal Revenue Code.",
     "(3) If a corporation distributes a consent dividend, it shall claim the deduction provided in paragraph (1) by filing a claim therefor with the Franchise Tax Board within 120 days of the date of the determination specified in paragraph (2).",
     "(4) The collection of tax imposed by this section from a corporation described in paragraph (2) shall be stayed for 120 days after the date of the determination specified in paragraph (2). If a claim is filed pursuant to paragraph (3), collection of that tax shall be further stayed until the date the claim is acted upon by the Franchise Tax Board.",
     "(5) If a claim is filed pursuant to paragraph (3), the running of the statute of limitations on the making of assessments and actions for collection of the tax imposed by this section shall be suspended for a period of two years after the date of the determination specified in paragraph (2)."]
  -- CA:23813@RTC23813.199761176
  | .caDecision =>
    ["Section 1377(b)(2) of the Internal Revenue Code, relating to determination defined, is modified to include, in addition to the items specified therein, the following:",
     "(a) A decision by the State Board of Equalization that has become final.",
     "(b) A closing agreement made under Article 6 (commencing with Section 19441) of Chapter 6 of Part 10.2.",
     "(c) A final disposition by the Franchise Tax Board of a claim for refund."]
  -- US:1377
  | .years =>
    ["For purposes of this subchapter—",
     "Except as provided in paragraph (2), each shareholder’s pro rata share of any item for any taxable year shall be the sum of the amounts determined with respect to the shareholder—",
     "by assigning an equal portion of such item to each day of the taxable year, and",
     "then by dividing that portion pro rata among the shares outstanding on such day.",
     "Under regulations prescribed by the Secretary, if any shareholder terminates the shareholder’s interest in the corporation during the taxable year and all affected shareholders and the corporation agree to the application of this paragraph, paragraph (1) shall be applied to the affected shareholders as if the taxable year consisted of 2 taxable years the first of which ends on the date of the termination.",
     "For purposes of subparagraph (A), the term “affected shareholders” means the shareholder whose interest is terminated and all shareholders to whom such shareholder has transferred shares during the taxable year. If such shareholder has transferred shares to the corporation, the term “affected shareholders” shall include all persons who are shareholders during the taxable year.",
     "For purposes of this subchapter, the term “post-termination transition period” means—",
     "the period beginning on the day after the last day of the corporation’s last taxable year as an S corporation and ending on the later of—",
     "the day which is 1 year after such last day, or",
     "the due date for filing the return for such last year as an S corporation (including extensions),",
     "the 120-day period beginning on the date of any determination pursuant to an audit of the taxpayer which follows the termination of the corporation’s election and which adjusts a subchapter S item of income, loss, or deduction of the corporation arising during the S period (as defined in section 1368(e)(2)), and",
     "the 120-day period beginning on the date of a determination that the corporation’s election under section 1362(a) had terminated for a previous taxable year.",
     "For purposes of paragraph (1), the term “determination” means—",
     "a determination as defined in section 1313(a), or",
     "an agreement between the corporation and the Secretary that the corporation failed to qualify as an S corporation.",
     "Paragraph (1)(B) shall not apply for purposes of section 1366(d)(3).",
     "Paragraph (1)(B) shall apply to a distribution described in section 1371(e) only to the extent that the amount of such distribution does not exceed the aggregate increase (if any) in the accumulated adjustments account (within the meaning of section 1368(e)) by reason of the adjustments referred to in such paragraph.",
     "Any election under this subchapter, and any revocation under section 1362(d)(1), shall be made in such manner as the Secretary shall by regulations prescribe."]
  -- US:1362
  | .choice =>
    ["Except as provided in subsection (g), a small business corporation may elect, in accordance with the provisions of this section, to be an S corporation.",
     "An election under this subsection shall be valid only if all persons who are shareholders in such corporation on the day on which such election is made consent to such election.",
     "An election under subsection (a) may be made by a small business corporation for any taxable year—",
     "at any time during the preceding taxable year, or",
     "at any time during the taxable year and on or before the 15th day of the 3d month of the taxable year.",
     "If—",
     "an election under subsection (a) is made for any taxable year during such year and on or before the 15th day of the 3d month of such year, but",
     "either—",
     "on 1 or more days in such taxable year before the day on which the election was made the corporation did not meet the requirements of subsection (b) of section 1361, or",
     "1 or more of the persons who held stock in the corporation during such taxable year and before the election was made did not consent to the election,",
     "then such election shall be treated as made for the following taxable year.",
     "If—",
     "a small business corporation makes an election under subsection (a) for any taxable year, and",
     "such election is made after the 15th day of the 3d month of the taxable year and on or before the 15th day of the 3rd month of the following taxable year,",
     "then such election shall be treated as made for the following taxable year.",
     "For purposes of this subsection, an election for a taxable year made not later than 2 months and 15 days after the first day of the taxable year shall be treated as timely made during such year.",
     "If—",
     "an election under subsection (a) is made for any taxable year (determined without regard to paragraph (3)) after the date prescribed by this subsection for making such election for such taxable year or no such election is made for any taxable year, and",
     "the Secretary determines that there was reasonable cause for the failure to timely make such election,",
     "the Secretary may treat such an election as timely made for such taxable year (and paragraph (3) shall not apply).",
     "An election under subsection (a) shall be effective for the taxable year of the corporation for which it is made and for all succeeding taxable years of the corporation, until such election is terminated under subsection (d).",
     "An election under subsection (a) may be terminated by revocation.",
     "An election may be revoked only if shareholders holding more than one-half of the shares of stock of the corporation on the day on which the revocation is made consent to the revocation.",
     "Except as provided in subparagraph (D)—",
     "a revocation made during the taxable year and on or before the 15th day of the 3d month thereof shall be effective on the 1st day of such taxable year, and",
     "a revocation made during the taxable year but after such 15th day shall be effective on the 1st day of the following taxable year.",
     "If the revocation specifies a date for revocation which is on or after the day on which the revocation is made, the revocation shall be effective on and after the date so specified.",
     "An election under subsection (a) shall be terminated whenever (at any time on or after the 1st day of the 1st taxable year for which the corporation is an S corporation) such corporation ceases to be a small business corporation.",
     "Any termination under this paragraph shall be effective on and after the date of cessation.",
     "An election under subsection (a) shall be terminated whenever the corporation—",
     "has accumulated earnings and profits at the close of each of 3 consecutive taxable years, and",
     "has gross receipts for each of such taxable years more than 25 percent of which are passive investment income.",
     "Any termination under this paragraph shall be effective on and after the first day of the first taxable year beginning after the third consecutive taxable year referred to in clause (i).",
     "A prior taxable year shall not be taken into account under clause (i) unless the corporation was an S corporation for such taxable year.",
     "For purposes of this paragraph—",
     "in the case of dispositions of capital assets (other than stock and securities), gross receipts from such dispositions shall be taken into account only to the extent of the capital gain net income therefrom, and",
     "in the case of sales or exchanges of stock or securities, gross receipts shall be taken into account only to the extent of the gains therefrom.",
     "Except as otherwise provided in this subparagraph, the term “passive investment income” means gross receipts derived from royalties, rents, dividends, interest, and annuities.",
     "The term “passive investment income” shall not include interest on any obligation acquired in the ordinary course of the corporation’s trade or business from its sale of property described in section 1221(a)(1).",
     "If the S corporation meets the requirements of section 542(c)(6) for the taxable year, the term “passive investment income” shall not include gross receipts for the taxable year which are derived directly from the active and regular conduct of a lending or finance business (as defined in section 542(d)(1)).",
     "If an S corporation holds stock in a C corporation meeting the requirements of section 1504(a)(2), the term “passive investment income” shall not include dividends from such C corporation to the extent such dividends are attributable to the earnings and profits of such C corporation derived from the active conduct of a trade or business.",
     "In the case of a bank (as defined in section 581) or a depository institution holding company (as defined in section 3(w)(1) of the Federal Deposit Insurance Act ( 12 U.S.C. 1813(w)(1) )), the term “passive investment income” shall not include—",
     "interest income earned by such bank or company, or",
     "dividends on assets required to be held by such bank or company, including stock in the Federal Reserve Bank, the Federal Home Loan Bank, or the Federal Agricultural Mortgage Bank or participation certificates issued by a Federal Intermediate Credit Bank.",
     "In the case of an S termination year, for purposes of this title—",
     "The portion of such year ending before the 1st day for which the termination is effective shall be treated as a short taxable year for which the corporation is an S corporation.",
     "The portion of such year beginning on such 1st day shall be treated as a short taxable year for which the corporation is a C corporation.",
     "Except as provided in paragraph (3) and subparagraphs (C) and (D) of paragraph (6), the determination of which items are to be taken into account for each of the short taxable years referred to in paragraph (1) shall be made—",
     "first by determining for the S termination year—",
     "the amount of each of the items of income, loss, deduction, or credit described in section 1366(a)(1)(A), and",
     "the amount of the nonseparately computed income or loss, and",
     "then by assigning an equal portion of each amount determined under subparagraph (A) to each day of the S termination year.",
     "A corporation may elect to have paragraph (2) not apply.",
     "An election under this subsection shall be valid only if all persons who are shareholders in the corporation at any time during the S short year and all persons who are shareholders in the corporation on the first day of the C short year consent to such election.",
     "For purposes of this subsection, the term “S termination year” means any taxable year of a corporation (determined without regard to this subsection) in which a termination of an election made under subsection (a) takes effect (other than on the 1st day thereof).",
     "The taxable income for the short year described in subparagraph (B) of paragraph (1) shall be placed on an annual basis by multiplying the taxable income for such short year by the number of days in the S termination year and by dividing the result by the number of days in the short year. The tax shall be the same part of the tax computed on the annual basis as the number of days in such short year is of the number of days in the S termination year.",
     "Subsection (d) of section 443 shall apply to the short taxable year described in subparagraph (B) of paragraph (1).",
     "For purposes of this title—",
     "The short taxable year described in subparagraph (A) of paragraph (1) shall not be taken into account for purposes of determining the number of taxable years to which any item may be carried back or carried forward by the corporation.",
     "The due date for filing the return for the short taxable year described in subparagraph (A) of paragraph (1) shall be the same as the due date for filing the return for the short taxable year described in subparagraph (B) of paragraph (1) (including extensions thereof).",
     "Paragraph (2) shall not apply with respect to any item resulting from the application of section 338.",
     "Paragraph (2) shall not apply to an S termination year if there is a sale or exchange of 50 percent or more of the stock in such corporation during such year.",
     "If—",
     "an election under subsection (a) or section 1361(b)(3)(B)(ii) by any corporation—",
     "was not effective for the taxable year for which made (determined without regard to subsection (b)(2)) by reason of a failure to meet the requirements of section 1361(b) or to obtain shareholder consents, or",
     "was terminated under paragraph (2) or (3) of subsection (d) or section 1361(b)(3)(C),",
     "the Secretary determines that the circumstances resulting in such ineffectiveness or termination were inadvertent,",
     "no later than a reasonable period of time after discovery of the circumstances resulting in such ineffectiveness or termination, steps were taken—",
     "so that the corporation for which the election was made or the termination occurred is a small business corporation or a qualified subchapter S subsidiary, as the case may be, or",
     "to acquire the required shareholder consents, and",
     "the corporation for which the election was made or the termination occurred, and each person who was a shareholder in such corporation at any time during the period specified pursuant to this subsection, agrees to make such adjustments (consistent with the treatment of such corporation as an S corporation or a qualified subchapter S subsidiary, as the case may be) as may be required by the Secretary with respect to such period,",
     "then, notwithstanding the circumstances resulting in such ineffectiveness or termination, such corporation shall be treated as an S corporation or a qualified subchapter S subsidiary, as the case may be, during the period specified by the Secretary.",
     "If a small business corporation has made an election under subsection (a) and if such election has been terminated under subsection (d), such corporation (and any successor corporation) shall not be eligible to make an election under subsection (a) for any taxable year before its 5th taxable year which begins after the 1st taxable year for which such termination is effective, unless the Secretary consents to such election."]
  -- CA:23801@RTC23801.20032686
  | .stateS =>
    ["(a) A corporation that has in effect for federal income tax purposes a valid election under Section 1362(a) of the Internal Revenue Code shall be an “S” corporation for purposes of Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), and this part.",
     "(b) A corporation that is an “S corporation” for federal income tax purposes, shall be an “S corporation” for purposes of Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), and this part, and its shareholders shall be shareholders of an “S corporation” without regard to whether the corporation is qualified to do business or is incorporated in this state.",
     "(c) Except as provided in subdivision (d), a corporation that is an “S corporation” for purposes of this part may not be included in a combined report pursuant to Chapter 17 (commencing with Section 25101).",
     "(d) (1) In cases where the Franchise Tax Board determines that the reported income or loss of a group of commonly owned or controlled corporations (within the meaning of Section 25105), that includes one or more corporations treated as an “S corporation” under Chapter 4.5 (commencing with Section 23800), does not clearly reflect income (or loss) of a member of that group or represents an evasion of tax by one or more members of that group, and the Franchise Tax Board determines that the comparable uncontrolled price method prescribed by regulations pursuant to Section 482 of the Internal Revenue Code cannot practically be applied, the Franchise Tax Board may, in lieu of other methods prescribed by regulations pursuant to Section 482 of the Internal Revenue Code, apply methods of unitary combination, pursuant to Article 1 (commencing with Section 25101) of Chapter 17, to properly reflect the income or loss of the members of the group.",
     "(2) The application of the provisions of this subdivision shall not affect the treatment of any corporation as an “S corporation.”",
     "(e) (1) A termination of a federal election pursuant to Section 1362(d) of the Internal Revenue Code, that is not an inadvertent termination pursuant to Section 1362(f) of the Internal Revenue Code, shall simultaneously terminate the “S corporation” election for purposes of Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), and this part.",
     "(2) A federal termination by revocation shall be effective for purposes of this part and shall be reported to the Franchise Tax Board in the form and manner prescribed by the Franchise Tax Board no later than the last date allowed for filing federal termination for that year under Section 1362(d) of the Internal Revenue Code.",
     "(f) The tax for a “C corporation” for a short year shall be determined in accordance with Chapter 13 (commencing with Section 24631), in lieu of Section 1362(e)(5) of the Internal Revenue Code.",
     "(g) Section 1362(d)(3) of the Internal Revenue Code, relating to circumstances where passive investment income exceeds 25 percent of gross receipts for three consecutive taxable years and the corporation has accumulated earnings and profits, does not apply unless the “S” election is terminated for federal income tax purposes.",
     "(h) (1) The provisions of Section 1362(b)(5) of the Internal Revenue Code, relating to authority to treat late elections, etc., as timely, shall apply only for taxable years beginning on or after January 1, 1997, with respect to elections under Section 1362(a) of the Internal Revenue Code for taxable years beginning on or after January 1, 1997.",
     "(2) Notwithstanding the provisions of paragraph (1), if for any taxable year beginning on or after January 1, 2003, a corporation fails to qualify as an “S corporation” for federal income tax purposes solely because the federal Form 2553 (Election by a Small Business Corporation) was not filed timely, the corporation shall be treated for purposes of this part as an “S corporation” for the taxable year the “S corporation” election should have been made, and for each subsequent year until terminated, if the corporation and its shareholders have filed with the Internal Revenue Service a federal Form 2553 requesting automatic relief with respect to the late “S corporation” election, in full compliance with the federal Revenue Procedure 1997-48, I.R.B. 1997-43, and have received notification of the acceptance of the untimely filed “S corporation” election from the Internal Revenue Service. A copy of the notification shall be provided to the Franchise Tax Board upon request.",
     "(i) The provisions of Section 1362(f) of the Internal Revenue Code, relating to inadvertent invalid elections or terminations, shall apply only for taxable years beginning on or after January 1, 1997, with respect to elections under Section 1362(a) of the Internal Revenue Code for taxable years beginning on or after January 1, 1997."]
  -- US:1361
  | .small =>
    ["For purposes of this title, the term “S corporation” means, with respect to any taxable year, a small business corporation for which an election under section 1362(a) is in effect for such year.",
     "For purposes of this title, the term “C corporation” means, with respect to any taxable year, a corporation which is not an S corporation for such year.",
     "For purposes of this subchapter, the term “small business corporation” means a domestic corporation which is not an ineligible corporation and which does not—",
     "have more than 100 shareholders,",
     "have as a shareholder a person (other than an estate, a trust described in subsection (c)(2), or an organization described in subsection (c)(6)) who is not an individual,",
     "have a nonresident alien as a shareholder, and",
     "have more than 1 class of stock.",
     "For purposes of paragraph (1), the term “ineligible corporation” means any corporation which is—",
     "a financial institution which uses the reserve method of accounting for bad debts described in section 585,",
     "an insurance company subject to tax under subchapter L, or",
     "a DISC or former DISC.",
     "Except as provided in regulations prescribed by the Secretary, for purposes of this title—",
     "a corporation which is a qualified subchapter S subsidiary shall not be treated as a separate corporation, and",
     "all assets, liabilities, and items of income, deduction, and credit of a qualified subchapter S subsidiary shall be treated as assets, liabilities, and such items (as the case may be) of the S corporation.",
     "For purposes of this paragraph, the term “qualified subchapter S subsidiary” means any domestic corporation which is not an ineligible corporation (as defined in paragraph (2)), if—",
     "100 percent of the stock of such corporation is held by the S corporation, and",
     "the S corporation elects to treat such corporation as a qualified subchapter S subsidiary.",
     "For purposes of this title, if any corporation which was a qualified subchapter S subsidiary ceases to meet the requirements of subparagraph (B), such corporation shall be treated as a new corporation acquiring all of its assets (and assuming all of its liabilities) immediately before such cessation from the S corporation in exchange for its stock.",
     "If the failure to meet the requirements of subparagraph (B) is by reason of the sale of stock of a corporation which is a qualified subchapter S subsidiary, the sale of such stock shall be treated as if—",
     "the sale were a sale of an undivided interest in the assets of such corporation (based on the percentage of the corporation’s stock sold), and",
     "the sale were followed by an acquisition by such corporation of all of its assets (and the assumption by such corporation of all of its liabilities) in a transaction to which section 351 applies.",
     "If a corporation’s status as a qualified subchapter S subsidiary terminates, such corporation (and any successor corporation) shall not be eligible to make—",
     "an election under subparagraph (B)(ii) to be treated as a qualified subchapter S subsidiary, or",
     "an election under section 1362(a) to be treated as an S corporation,",
     "before its 5th taxable year which begins after the 1st taxable year for which such termination was effective, unless the Secretary consents to such election.",
     "Except to the extent provided by the Secretary, this paragraph shall not apply to part III of subchapter A of chapter 61 (relating to information returns).",
     "For purposes of subsection (b)(1)(A), there shall be treated as one shareholder—",
     "a husband and wife (and their estates), and",
     "all members of a family (and their estates).",
     "For purposes of this paragraph—",
     "The term “members of a family” means a common ancestor, any lineal descendant of such common ancestor, and any spouse or former spouse of such common ancestor or any such lineal descendant.",
     "An individual shall not be considered to be a common ancestor if, on the applicable date, the individual is more than 6 generations removed from the youngest generation of shareholders who would (but for this subparagraph) be members of the family. For purposes of the preceding sentence, a spouse (or former spouse) shall be treated as being of the same generation as the individual to whom such spouse is (or was) married.",
     "The term “applicable date” means the latest of—",
     "the date the election under section 1362(a) is made,",
     "the earliest date that an individual described in clause (i) holds stock in the S corporation, or",
     "October 22, 2004 .",
     "Any legally adopted child of an individual, any child who is lawfully placed with an individual for legal adoption by the individual, and any eligible foster child of an individual (within the meaning of section 152(f)(1)(C)), shall be treated as a child of such individual by blood.",
     "For purposes of subsection (b)(1)(B), the following trusts may be shareholders:",
     "A trust all of which is treated (under subpart E of part I of subchapter J of this chapter) as owned by an individual who is a citizen or resident of the United States.",
     "A trust which was described in clause (i) immediately before the death of the deemed owner and which continues in existence after such death, but only for the 2-year period beginning on the day of the deemed owner’s death.",
     "A trust with respect to stock transferred to it pursuant to the terms of a will, but only for the 2-year period beginning on the day on which such stock is transferred to it.",
     "A trust created primarily to exercise the voting power of stock transferred to it.",
     "An electing small business trust.",
     "In the case of a corporation which is a bank (as defined in section 581) or a depository institution holding company (as defined in section 3(w)(1) of the Federal Deposit Insurance Act ( 12 U.S.C. 1813(w)(1) ), a trust which constitutes an individual retirement account under section 408(a), including one designated as a Roth IRA under section 408A, but only to the extent of the stock held by such trust in such bank or company as of the date of the enactment of this clause.",
     "This subparagraph shall not apply to any foreign trust.",
     "For purposes of subsection (b)(1)—",
     "In the case of a trust described in clause (i) of subparagraph (A), the deemed owner shall be treated as the shareholder.",
     "In the case of a trust described in clause (ii) of subparagraph (A), the estate of the deemed owner shall be treated as the shareholder.",
     "In the case of a trust described in clause (iii) of subparagraph (A), the estate of the testator shall be treated as the shareholder.",
     "In the case of a trust described in clause (iv) of subparagraph (A), each beneficiary of the trust shall be treated as a shareholder.",
     "In the case of a trust described in clause (v) of subparagraph (A), each potential current beneficiary of such trust shall be treated as a shareholder; except that, if for any period there is no potential current beneficiary of such trust, such trust shall be treated as the shareholder during such period. This clause shall not apply for purposes of subsection (b)(1)(C).",
     "In the case of a trust described in clause (vi) of subparagraph (A), the individual for whose benefit the trust was created shall be treated as the shareholder.",
     "For purposes of subsection (b)(1)(B), the term “estate” includes the estate of an individual in a case under title 11 of the United States Code.",
     "For purposes of subsection (b)(1)(D), a corporation shall not be treated as having more than 1 class of stock solely because there are differences in voting rights among the shares of common stock.",
     "For purposes of subsection (b)(1)(D), straight debt shall not be treated as a second class of stock.",
     "For purposes of this paragraph, the term “straight debt” means any written unconditional promise to pay on demand or on a specified date a sum certain in money if—",
     "the interest rate (and interest payment dates) are not contingent on profits, the borrower’s discretion, or similar factors,",
     "there is no convertibility (directly or indirectly) into stock, and",
     "the creditor is an individual (other than a nonresident alien), an estate, a trust described in paragraph (2), or a person which is actively and regularly engaged in the business of lending money.",
     "The Secretary shall prescribe such regulations as may be necessary or appropriate to provide for the proper treatment of straight debt under this subchapter and for the coordination of such treatment with other provisions of this title.",
     "For purposes of subsection (b)(1)(B), an organization which is—",
     "described in section 401(a) or 501(c)(3), and",
     "exempt from taxation under section 501(a),",
     "may be a shareholder in an S corporation.",
     "In the case of a qualified subchapter S trust with respect to which a beneficiary makes an election under paragraph (2)—",
     "such trust shall be treated as a trust described in subsection (c)(2)(A)(i),",
     "for purposes of section 678(a), the beneficiary of such trust shall be treated as the owner of that portion of the trust which consists of stock in an S corporation with respect to which the election under paragraph (2) is made, and",
     "for purposes of applying sections 465 and 469 to the beneficiary of the trust, the disposition of the S corporation stock by the trust shall be treated as a disposition by such beneficiary.",
     "A beneficiary of a qualified subchapter S trust (or his legal representative) may elect to have this subsection apply.",
     "An election under this paragraph shall be made separately with respect to each corporation the stock of which is held by the trust.",
     "If there is an election under this paragraph with respect to any beneficiary, an election under this paragraph shall be treated as made by each successive beneficiary unless such beneficiary affirmatively refuses to consent to such election.",
     "Any election, or refusal, under this paragraph shall be made in such manner and form, and at such time, as the Secretary may prescribe.",
     "An election under this paragraph, once made, may be revoked only with the consent of the Secretary.",
     "An election under this paragraph shall be effective up to 15 days and 2 months before the date of the election.",
     "For purposes of this subsection, the term “qualified subchapter S trust” means a trust—",
     "the terms of which require that—",
     "during the life of the current income beneficiary, there shall be only 1 income beneficiary of the trust,",
     "any corpus distributed during the life of the current income beneficiary may be distributed only to such beneficiary,",
     "the income interest of the current income beneficiary in the trust shall terminate on the earlier of such beneficiary’s death or the termination of the trust, and",
     "upon the termination of the trust during the life of the current income beneficiary, the trust shall distribute all of its assets to such beneficiary, and",
     "all of the income (within the meaning of section 643(b)) of which is distributed (or required to be distributed) currently to 1 individual who is a citizen or resident of the United States.",
     "A substantially separate and independent share of a trust within the meaning of section 663(c) shall be treated as a separate trust for purposes of this subsection and subsection (c).",
     "If a qualified subchapter S trust ceases to meet any requirement of paragraph (3)(A), the provisions of this subsection shall not apply to such trust as of the date it ceases to meet such requirement.",
     "If any qualified subchapter S trust ceases to meet any requirement of paragraph (3)(B) but continues to meet the requirements of paragraph (3)(A), the provisions of this subsection shall not apply to such trust as of the first day of the first taxable year beginning after the first taxable year for which it failed to meet the requirements of paragraph (3)(B).",
     "For purposes of this section—",
     "Except as provided in subparagraph (B), the term “electing small business trust” means any trust if—",
     "such trust does not have as a beneficiary any person other than (I) an individual, (II) an estate, (III) an organization described in paragraph (2), (3), (4), or (5) of section 170(c), or (IV) an organization described in section 170(c)(1) which holds a contingent interest in such trust and is not a potential current beneficiary,",
     "no interest in such trust was acquired by purchase, and",
     "an election under this subsection applies to such trust.",
     "The term “electing small business trust” shall not include—",
     "any qualified subchapter S trust (as defined in subsection (d)(3)) if an election under subsection (d)(2) applies to any corporation the stock of which is held by such trust,",
     "any trust exempt from tax under this subtitle, and",
     "any charitable remainder annuity trust or charitable remainder unitrust (as defined in section 664(d)).",
     "For purposes of subparagraph (A), the term “purchase” means any acquisition if the basis of the property acquired is determined under section 1012.",
     "For purposes of this section, the term “potential current beneficiary” means, with respect to any period, any person who at any time during such period is entitled to, or at the discretion of any person may receive, a distribution from the principal or income of the trust (determined without regard to any power of appointment to the extent such power remains unexercised at the end of such period). If a trust disposes of all of the stock which it holds in an S corporation, then, with respect to such corporation, the term “potential current beneficiary” does not include any person who first met the requirements of the preceding sentence during the 1-year period ending on the date of such disposition.",
     "An election under this subsection shall be made by the trustee. Any such election shall apply to the taxable year of the trust for which made and all subsequent taxable years of such trust unless revoked with the consent of the Secretary.",
     "For special treatment of electing small business trusts, see section 641(c).",
     "Restricted bank director stock shall not be taken into account as outstanding stock of the S corporation in applying this subchapter (other than section 1368(f)).",
     "For purposes of this subsection, the term “restricted bank director stock” means stock in a bank (as defined in section 581) or a depository institution holding company (as defined in section 3(w)(1) of the Federal Deposit Insurance Act ( 12 U.S.C. 1813(w)(1) )), if such stock—",
     "is required to be held by an individual under applicable Federal or State law in order to permit such individual to serve as a director, and",
     "is subject to an agreement with such bank or company (or a corporation which controls (within the meaning of section 368(c)) such bank or company) pursuant to which the holder is required to sell back such stock (at the same price as the individual acquired such stock) upon ceasing to hold the office of director.",
     "For treatment of certain distributions with respect to restricted bank director stock, see section 1368(f).",
     "In the case of a bank which changes from the reserve method of accounting for bad debts described in section 585 or 593 for its first taxable year for which an election under section 1362(a) is in effect, the bank may elect to take into account any adjustments under section 481 by reason of such change for the taxable year immediately preceding such first taxable year."]
  -- CA:23800.5@RTC23800.5.20032685
  | .caSubs =>
    ["(a) Section 1361(b)(3) of the Internal Revenue Code, relating to treatment of certain wholly owned subsidiaries, is modified as follows:",
     "(1) For purposes of Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), and this part:",
     "(A) Section 1361(b)(3)(A)(i) of the Internal Revenue Code shall apply, except as provided in subparagraph (B).",
     "(B) There is hereby imposed a tax annually in an amount equal to the applicable amount specified in paragraph (1) of subdivision (d) of Section 23153 on a qualified Subchapter S subsidiary that is incorporated under the laws of this state, qualified to transact intrastate business in this state pursuant to Chapter 21 (commencing with Section 2100) of Division 1 of Title 1 of the Corporations Code, or doing business in this state.",
     "(C) Every qualified Subchapter S subsidiary described in subparagraph (B) shall be subject to the tax imposed under subparagraph (B) from the earlier of the date of incorporation, qualification, or commencement of business in this state, until the effective date of dissolution or withdrawal as provided in Section 23331, or, if later, the date the corporation ceases to do business in this state.",
     "(2) For purposes of Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), and this part:",
     "(A) Section 1361(b)(3)(A)(ii) of the Internal Revenue Code does not apply and, in lieu thereof, subparagraph (B) shall apply and all references to Section 1361(b)(3)(A)(ii) of the Internal Revenue Code shall be treated as a reference to subparagraph (B).",
     "(B) All activities, assets, liabilities, including liability for the tax imposed under this subdivision, and items of income, deduction, and credit of a qualified Subchapter S subsidiary shall be treated as activities (including activities for purposes of Section 23101), assets, liabilities, and those items, as the case may be, of the “S corporation.”",
     "(3) Section 1361(b)(3)(B) of the Internal Revenue Code is modified to include the following requirements in addition to the requirements contained therein:",
     "(A) The “S corporation” has in effect a valid election to treat the corporation as a qualified Subchapter S subsidiary for federal income tax purposes.",
     "(B) An election made by the “S corporation” under Section 1361(b)(3)(B)(ii) of the Internal Revenue Code to treat the corporation as a qualified Subchapter S subsidiary for federal income tax purposes shall be treated for purposes of this part as an election made by the “S corporation” under this subdivision and a separate election under paragraph (3) of subdivision (e) of Section 23051.5 may not be allowed.",
     "(C) No election under this subdivision shall be allowed unless the “S corporation” has made the election under Section 1361(b)(3)(B)(ii) of the Internal Revenue Code to treat the corporation as a qualified Subchapter S subsidiary for federal income tax purposes.",
     "(b) Section 1361(c)(6) of the Internal Revenue Code, relating to certain exempt organizations permitted as shareholders, is modified by substituting a reference to Section 17631 or Section 23701d in lieu of the reference to Section 501(c)(3) of the Internal Revenue Code and by substituting a reference to Section 17631 or Section 23701 in lieu of the reference to Section 501(a) of the Internal Revenue Code.",
     "(c) Section 1361(e)(1)(B)(ii) of the Internal Revenue Code, relating to certain trusts not eligible, is modified by substituting “under Part 10 (commencing with Section 17001) or this part” in lieu of “under this subtitle.”",
     "(d) Section 1361(e)(3) of the Internal Revenue Code, relating to election, is modified to include the following provisions:",
     "(1) An election made by the trustee under Section 1361(e) of the Internal Revenue Code to be an electing small business trust for federal income tax purposes shall be treated for purposes of this part as an election made by the trustee under this subdivision and a separate election under paragraph (3) of subdivision (e) of Section 23051.5 may not be allowed. Any election made shall apply to the taxable year of the trust for which that election is made and to all subsequent taxable years of that trust, unless revoked with the consent of the Franchise Tax Board.",
     "(2) No election under this subdivision shall be allowed unless the trustee has made the election under Section 1361(e) of the Internal Revenue Code to be an electing small business trust for federal income tax purposes."]
  -- US:1371
  | .cRules =>
    ["Except as otherwise provided in this title, and except to the extent inconsistent with this subchapter, subchapter C shall apply to an S corporation and its shareholders.",
     "No carryforward, and no carryback, arising for a taxable year for which a corporation is a C corporation may be carried to a taxable year for which such corporation is an S corporation.",
     "No carryforward, and no carryback, shall arise at the corporate level for a taxable year for which a corporation is an S corporation.",
     "Nothing in paragraphs (1) and (2) shall prevent treating a taxable year for which a corporation is an S corporation as a taxable year for purposes of determining the number of taxable years to which an item may be carried back or carried forward.",
     "Except as provided in paragraphs (2) and (3) and subsection (d)(3), no adjustment shall be made to the earnings and profits of an S corporation.",
     "In the case of any transaction involving the application of subchapter C to any S corporation, proper adjustment to any accumulated earnings and profits of the corporation shall be made.",
     "Paragraph (1) shall not apply with respect to that portion of a distribution which is treated as a dividend under section 1368(c)(2).",
     "Any election under section 1362 shall be treated as a mere change in the form of conducting a trade or business for purposes of the second sentence of section 50(a)(6).",
     "Notwithstanding an election under section 1362, an S corporation shall continue to be liable for any increase in tax under section 49(b) or 50(a) attributable to credits allowed for taxable years for which such corporation was not an S corporation.",
     "Paragraph (1) of subsection (c) shall not apply to any increase in tax under section 49(b) or 50(a) for which the S corporation is liable.",
     "Any distribution of money by a corporation with respect to its stock during a post-termination transition period shall be applied against and reduce the adjusted basis of the stock, to the extent that the amount of the distribution does not exceed the accumulated adjustments account (within the meaning of section 1368(e)).",
     "An S corporation may elect to have paragraph (1) not apply to all distributions made during a post-termination transition period described in section 1377(b)(1)(A). Such election shall not be effective unless all shareholders of the S corporation to whom distributions are made by the S corporation during such post-termination transition period consent to such election.",
     "In the case of a distribution of money by an eligible terminated S corporation (as defined in section 481(d)) after the post-termination transition period, the accumulated adjustments account shall be allocated to such distribution, and the distribution shall be chargeable to accumulated earnings and profits, in the same ratio as the amount of such accumulated adjustments account bears to the amount of such accumulated earnings and profits."]
  -- CA:23806@RTC23806.202523186
  | .caChoice =>
    ["(a) Section 1371(a) of the Internal Revenue Code, relating to application of Subchapter C rules, is modified to provide that, notwithstanding subdivisions (a) and (e) of Sections 17024.5 and 23051.5, any election by an “S corporation” or its shareholders under Section 338 of the Internal Revenue Code, relating to certain stock purchases treated as asset acquisitions, for federal purposes shall be treated as an election for purposes of this part and a separate election under paragraph (3) of subdivision (e) of Section 17024.5 or 23051.5 shall not be allowed.",
     "(b) No election under Section 338 of the Internal Revenue Code, relating to certain stock purchases treated as asset acquisitions, shall be allowed for state purposes unless the “S corporation” or its shareholders made a valid election for federal purposes under Section 338 of the Internal Revenue Code.",
     "(c) Section 1371(d) of the Internal Revenue Code shall not apply.",
     "(d) (1) Subdivisions (a) and (b) shall apply to any transaction occurring on or after January 1, 1998, in a taxable year beginning on or after January 1, 1997.",
     "(2) Subdivision (c) shall apply to taxable years beginning on or after January 1, 1997.",
     "(e) Section 1371(f) of the Internal Revenue Code, relating to cash distributions following post-termination transition period, shall not apply."]
  -- US:1374
  | .conversion =>
    ["If for any taxable year beginning in the recognition period an S corporation has a net recognized built-in gain, there is hereby imposed a tax (computed under subsection (b)) on the income of such corporation for such taxable year.",
     "The amount of the tax imposed by subsection (a) shall be computed by applying the highest rate of tax specified in section 11(b) to the net recognized built-in gain of the S corporation for the taxable year.",
     "Notwithstanding section 1371(b)(1), any net operating loss carryforward arising in a taxable year for which the corporation was a C corporation shall be allowed for purposes of this section as a deduction against the net recognized built-in gain of the S corporation for the taxable year. For purposes of determining the amount of any such loss which may be carried to subsequent taxable years, the amount of the net recognized built-in gain shall be treated as taxable income. Rules similar to the rules of the preceding sentences of this paragraph shall apply in the case of a capital loss carryforward arising in a taxable year for which the corporation was a C corporation.",
     "Except as provided in subparagraph (B), no credit shall be allowable under part IV of subchapter A of this chapter (other than under section 34) against the tax imposed by subsection (a).",
     "Notwithstanding section 1371(b)(1), any business credit carryforward under section 39 arising in a taxable year for which the corporation was a C corporation shall be allowed as a credit against the tax imposed by subsection (a) in the same manner as if it were imposed by section 11.",
     "Subsection (a) shall not apply to any corporation if an election under section 1362(a) has been in effect with respect to such corporation for each of its taxable years. Except as provided in regulations, an S corporation and any predecessor corporation shall be treated as 1 corporation for purposes of the preceding sentence.",
     "The amount of the net recognized built-in gain taken into account under this section for any taxable year shall not exceed the excess (if any) of—",
     "the net unrealized built-in gain, over",
     "the net recognized built-in gain for prior taxable years beginning in the recognition period.",
     "For purposes of this section—",
     "The term “net unrealized built-in gain” means the amount (if any) by which—",
     "the fair market value of the assets of the S corporation as of the beginning of its 1st taxable year for which an election under section 1362(a) is in effect, exceeds",
     "the aggregate adjusted bases of such assets at such time.",
     "The term “net recognized built-in gain” means, with respect to any taxable year in the recognition period, the lesser of—",
     "the amount which would be the taxable income of the S corporation for such taxable year if only recognized built-in gains and recognized built-in losses were taken into account, or",
     "such corporation’s taxable income for such taxable year (determined as provided in section 1375(b)(1)(B)).",
     "If, for any taxable year described in subparagraph (A), the amount referred to in clause (i) of subparagraph (A) exceeds the amount referred to in clause (ii) of subparagraph (A), such excess shall be treated as a recognized built-in gain in the succeeding taxable year.",
     "The term “recognized built-in gain” means any gain recognized during the recognition period on the disposition of any asset except to the extent that the S corporation establishes that—",
     "such asset was not held by the S corporation as of the beginning of the 1st taxable year for which it was an S corporation, or",
     "such gain exceeds the excess (if any) of—",
     "the fair market value of such asset as of the beginning of such 1st taxable year, over",
     "the adjusted basis of the asset as of such time.",
     "The term “recognized built-in loss” means any loss recognized during the recognition period on the disposition of any asset to the extent that the S corporation establishes that—",
     "such asset was held by the S corporation as of the beginning of the 1st taxable year referred to in paragraph (3), and",
     "such loss does not exceed the excess of—",
     "the adjusted basis of such asset as of the beginning of such 1st taxable year, over",
     "the fair market value of such asset as of such time.",
     "Any item of income which is properly taken into account during the recognition period but which is attributable to periods before the 1st taxable year for which the corporation was an S corporation shall be treated as a recognized built-in gain for the taxable year in which it is properly taken into account.",
     "Any amount which is allowable as a deduction during the recognition period (determined without regard to any carryover) but which is attributable to periods before the 1st taxable year referred to in subparagraph (A) shall be treated as a recognized built-in loss for the taxable year for which it is allowable as a deduction.",
     "The amount of the net unrealized built-in gain shall be properly adjusted for amounts which would be treated as recognized built-in gains or losses under this paragraph if such amounts were properly taken into account (or allowable as a deduction) during the recognition period.",
     "If the adjusted basis of any asset is determined (in whole or in part) by reference to the adjusted basis of any other asset held by the S corporation as of the beginning of the 1st taxable year referred to in paragraph (3)—",
     "such asset shall be treated as held by the S corporation as of the beginning of such 1st taxable year, and",
     "any determination under paragraph (3)(B) or (4)(B) with respect to such asset shall be made by reference to the fair market value and adjusted basis of such other asset as of the beginning of such 1st taxable year.",
     "The term “recognition period” means the 5-year period beginning with the 1st day of the 1st taxable year for which the corporation was an S corporation. For purposes of applying this section to any amount includible in income by reason of distributions to shareholders pursuant to section 593(e), the preceding sentence shall be applied without regard to the phrase “5-year”.",
     "If an S corporation sells an asset and reports the income from the sale using the installment method under section 453, the treatment of all payments received shall be governed by the provisions of this paragraph applicable to the taxable year in which such sale was made.",
     "Except to the extent provided in regulations, if—",
     "an S corporation acquires any asset, and",
     "the S corporation’s basis in such asset is determined (in whole or in part) by reference to the basis of such asset (or any other property) in the hands of a C corporation,",
     "then a tax is hereby imposed on any net recognized built-in gain attributable to any such assets for any taxable year beginning in the recognition period. The amount of such tax shall be determined under the rules of this section as modified by subparagraph (B).",
     "For purposes of this paragraph, the modifications of this subparagraph are as follows:",
     "The preceding paragraphs of this subsection shall be applied by taking into account the day on which the assets were acquired by the S corporation in lieu of the beginning of the 1st taxable year for which the corporation was an S corporation.",
     "Subsection (c)(1) shall not apply.",
     "Any reference in this section to the 1st taxable year for which the corporation was an S corporation shall be treated as a reference to the 1st taxable year for which the corporation was an S corporation pursuant to its most recent election under section 1362.",
     "The Secretary shall prescribe such regulations as may be necessary to carry out the purposes of this section including regulations providing for the appropriate treatment of successor corporations."]
  -- CA:23809@RTC23809.202523187
  | .caBuilt =>
    ["There is hereby imposed a tax on built-in gains attributable to California sources, determined in accordance with the provisions of Section 1374 of the Internal Revenue Code, relating to tax imposed on certain built-in gains, as modified by this section.",
     "(a) (1) The rate of tax specified in Section 1374(b)(1) of the Internal Revenue Code shall be equal to the rate of tax imposed under Section 23151 in lieu of the rate of tax specified in Section 11(b) of the Internal Revenue Code.",
     "(2) In the case of an “S” corporation that is also a financial corporation, the rate of tax specified in paragraph (1) shall be increased by the excess of the rate imposed under Section 23183 over the rate imposed under Section 23151.",
     "(b) The provisions of Section 1374(b)(3) of the Internal Revenue Code, relating to credits, are modified to provide that the tax imposed under subdivision (a) may not be reduced by any credits allowed under this part.",
     "(c) The provisions of Section 1374(b)(4) of the Internal Revenue Code, relating to coordination with Section 1201(a), do not apply to taxable years beginning before January 1, 2018, and ending before January 1, 2025.",
     "(d) (1) For corporations described in paragraph (2), the provisions of Sections 1374(c)(1) and 1374(d)(7) of the Internal Revenue Code apply, based upon the effective date of the election to be treated as an “S” corporation for federal tax purposes, regardless of the date on which the corporation became an “S” corporation for state tax purposes.",
     "(2) This subdivision applies to a corporation that, for its last taxable year beginning before January 1, 2002, was an “S” corporation for federal tax purposes and a “C” corporation for purposes of Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), and this part, and, as a result of the enactment of Chapter 35 of the Statutes of 2002, is an “S” corporation for the corporation’s taxable years beginning on or after January 1, 2002.",
     "(e) Section 1374(d)(7)(A) of the Internal Revenue Code, relating to recognition period, is modified by substituting “10-year” in lieu of “5-year.”",
     "(f) The amendments to this section made by Section 1 of Chapter 782 of the Statutes of 2004 shall apply to taxable years beginning on or after January 1, 2002."]
  -- US:1367
  | .cost =>
    ["The basis of each shareholder’s stock in an S corporation shall be increased for any period by the sum of the following items determined with respect to that shareholder for such period:",
     "the items of income described in subparagraph (A) of section 1366(a)(1),",
     "any nonseparately computed income determined under subparagraph (B) of section 1366(a)(1), and",
     "the excess of the deductions for depletion over the basis of the property subject to depletion.",
     "The basis of each shareholder’s stock in an S corporation shall be decreased for any period (but not below zero) by the sum of the following items determined with respect to the shareholder for such period:",
     "distributions by the corporation which were not includible in the income of the shareholder by reason of section 1368,",
     "the items of loss and deduction described in subparagraph (A) of section 1366(a)(1),",
     "any nonseparately computed loss determined under subparagraph (B) of section 1366(a)(1),",
     "any expense of the corporation not deductible in computing its taxable income and not properly chargeable to capital account, and",
     "the amount of the shareholder’s deduction for depletion for any oil and gas property held by the S corporation to the extent such deduction does not exceed the proportionate share of the adjusted basis of such property allocated to such shareholder under section 613A(c)(11)(B).",
     "The decrease under subparagraph (B) by reason of a charitable contribution (as defined in section 170(c)) of property shall be the amount equal to the shareholder’s pro rata share of the adjusted basis of such property.",
     "An amount which is required to be included in the gross income of a shareholder and shown on his return shall be taken into account under subparagraph (A) or (B) of subsection (a)(1) only to the extent such amount is included in the shareholder’s gross income on his return, increased or decreased by any adjustment of such amount in a redetermination of the shareholder’s tax liability.",
     "If for any taxable year the amounts specified in subparagraphs (B), (C), (D), and (E) of subsection (a)(2) exceed the amount which reduces the shareholder’s basis to zero, such excess shall be applied to reduce (but not below zero) the shareholder’s basis in any indebtedness of the S corporation to the shareholder.",
     "If for any taxable year beginning after December 31, 1982 , there is a reduction under subparagraph (A) in the shareholder’s basis in the indebtedness of an S corporation to a shareholder, any net increase (after the application of paragraphs (1) and (2) of subsection (a)) for any subsequent taxable year shall be applied to restore such reduction in basis before any of it may be used to increase the shareholder’s basis in the stock of the S corporation.",
     "This section and section 1366 shall be applied before the application of sections 165(g) and 166(d) to any taxable year of the shareholder or the corporation in which the security or debt becomes worthless.",
     "If any person acquires stock in an S corporation by reason of the death of a decedent or by bequest, devise, or inheritance, section 691 shall be applied with respect to any item of income of the S corporation in the same manner as if the decedent had held directly his pro rata share of such item.",
     "The basis determined under section 1014 of any stock in an S corporation shall be reduced by the portion of the value of the stock which is attributable to items constituting income in respect of the decedent."]
  -- CA:23804@RTC23804.200326810
  | .deathDate =>
    ["Section 1367(b)(4) of the Internal Revenue Code, relating to adjustments in case of inherited stock, shall apply for decedents dying after December 31, 1996."]
  -- US:1366
  | .member =>
    ["In determining the tax under this chapter of a shareholder for the shareholder’s taxable year in which the taxable year of the S corporation ends (or for the final taxable year of a shareholder who dies, or of a trust or estate which terminates, before the end of the corporation’s taxable year), there shall be taken into account the shareholder’s pro rata share of the corporation’s—",
     "items of income (including tax-exempt income), loss, deduction, or credit the separate treatment of which could affect the liability for tax of any shareholder, and",
     "nonseparately computed income or loss.",
     "For purposes of the preceding sentence, the items referred to in subparagraph (A) shall include amounts described in paragraph (4) or (6) of section 702(a).",
     "For purposes of this subchapter, the term “nonseparately computed income or loss” means gross income minus the deductions allowed to the corporation under this chapter, determined by excluding all items described in paragraph (1)(A).",
     "The character of any item included in a shareholder’s pro rata share under paragraph (1) of subsection (a) shall be determined as if such item were realized directly from the source from which realized by the corporation, or incurred in the same manner as incurred by the corporation.",
     "In any case where it is necessary to determine the gross income of a shareholder for purposes of this title, such gross income shall include the shareholder’s pro rata share of the gross income of the corporation.",
     "The aggregate amount of losses and deductions taken into account by a shareholder under subsection (a) for any taxable year shall not exceed the sum of—",
     "the adjusted basis of the shareholder’s stock in the S corporation (determined with regard to paragraphs (1) and (2)(A) of section 1367(a) for the taxable year), and",
     "the shareholder’s adjusted basis of any indebtedness of the S corporation to the shareholder (determined without regard to any adjustment under paragraph (2) of section 1367(b) for the taxable year).",
     "Except as provided in subparagraph (B), any loss or deduction which is disallowed for any taxable year by reason of paragraph (1) shall be treated as incurred by the corporation in the succeeding taxable year with respect to that shareholder.",
     "In the case of any transfer described in section 1041(a) of stock of an S corporation, any loss or deduction described in subparagraph (A) with respect such stock shall be treated as incurred by the corporation in the succeeding taxable year with respect to the transferee.",
     "If for the last taxable year of a corporation for which it was an S corporation a loss or deduction was disallowed by reason of paragraph (1), such loss or deduction shall be treated as incurred by the shareholder on the last day of any post-termination transition period.",
     "The aggregate amount of losses and deductions taken into account by a shareholder under subparagraph (A) shall not exceed the adjusted basis of the shareholder’s stock in the corporation (determined at the close of the last day of the post-termination transition period and without regard to this paragraph).",
     "The shareholder’s basis in the stock of the corporation shall be reduced by the amount allowed as a deduction by reason of this paragraph.",
     "To the extent that any increase in adjusted basis described in subparagraph (B) would have increased the shareholder’s amount at risk under section 465 if such increase had occurred on the day preceding the commencement of the post-termination transition period, rules similar to the rules described in subparagraphs (A) through (C) shall apply to any losses disallowed by reason of section 465(a).",
     "In the case of any charitable contribution of property to which the second sentence of section 1367(a)(2) applies, paragraph (1) shall not apply to the extent of the excess (if any) of—",
     "the shareholder’s pro rata share of such contribution, over",
     "the shareholder’s pro rata share of the adjusted basis of such property.",
     "If an individual who is a member of the family (within the meaning of section 704(e)(2) of one or more shareholders of an S corporation renders services for the corporation or furnishes capital to the corporation without receiving reasonable compensation therefor, the Secretary shall make such adjustments in the items taken into account by such individual and such shareholders as may be necessary in order to reflect the value of such services or capital.",
     "Subsection (a) shall not apply with respect to any credit allowable under section 34 (relating to certain uses of gasoline and special fuels).",
     "If any tax is imposed under section 1374 for any taxable year on an S corporation, for purposes of subsection (a), the amount so imposed shall be treated as a loss sustained by the S corporation during such taxable year. The character of such loss shall be determined by allocating the loss proportionately among the recognized built-in gains giving rise to such tax.",
     "If any tax is imposed under section 1375 for any taxable year on an S corporation, for purposes of subsection (a), each item of passive investment income shall be reduced by an amount which bears the same ratio to the amount of such tax as—",
     "the amount of such item, bears to",
     "the total passive investment income for the taxable year."]
  -- CA:23802.5@RTC23802.5.20032688
  | .limits =>
    ["(a) Section 1366(a)(1) of the Internal Revenue Code, relating to determination of shareholder’s tax liability, is modified to apply to the final taxable year of a trust or estate that terminates before the end of the corporation’s taxable year.",
     "(b) Section 1366(d)(1)(A) of the Internal Revenue Code, relating to losses and deductions that cannot exceed shareholder’s basis in stock and debt, is modified to additionally provide that the adjusted basis of a shareholder’s stock in the “S corporation” is to be decreased by distributions by the corporation that were not includable in the income of the shareholder by reason of Section 1368 of the Internal Revenue Code.",
     "(c) Section 1366(d)(3) of the Internal Revenue Code, relating to carryover of disallowed losses and deductions to post-termination transition period, is modified to provide that to the extent that any increase in adjusted basis described in Section 1366(d)(3)(B) of the Internal Revenue Code would have increased the shareholder’s amount at risk under Section 465 if the increase had occurred on the day preceding the commencement of the post-termination transition period, rules similar to the rules described in Section 1366(d)(3)(A) to (C), inclusive, of the Internal Revenue Code shall apply to any losses disallowed by reason of Section 465(a) of the Internal Revenue Code."]
  -- US:1368
  | .pay =>
    ["A distribution of property made by an S corporation with respect to its stock to which (but for this subsection) section 301(c) would apply shall be treated in the manner provided in subsection (b) or (c), whichever applies.",
     "In the case of a distribution described in subsection (a) by an S corporation which has no accumulated earnings and profits—",
     "The distribution shall not be included in gross income to the extent that it does not exceed the adjusted basis of the stock.",
     "If the amount of the distribution exceeds the adjusted basis of the stock, such excess shall be treated as gain from the sale or exchange of property.",
     "In the case of a distribution described in subsection (a) by an S corporation which has accumulated earnings and profits—",
     "That portion of the distribution which does not exceed the accumulated adjustments account shall be treated in the manner provided by subsection (b).",
     "That portion of the distribution which remains after the application of paragraph (1) shall be treated as a dividend to the extent it does not exceed the accumulated earnings and profits of the S corporation.",
     "Any portion of the distribution remaining after the application of paragraph (2) of this subsection shall be treated in the manner provided by subsection (b).",
     "Except to the extent provided in regulations, if the distributions during the taxable year exceed the amount in the accumulated adjustments account at the close of the taxable year, for purposes of this subsection, the balance of such account shall be allocated among such distributions in proportion to their respective sizes.",
     "Subsections (b) and (c) shall be applied by taking into account (to the extent proper)—",
     "the adjustments to the basis of the shareholder’s stock described in section 1367, and",
     "the adjustments to the accumulated adjustments account which are required by subsection (e)(1).",
     "In the case of any distribution made during any taxable year, the adjusted basis of the stock shall be determined with regard to the adjustments provided in paragraph (1) of section 1367(a) for the taxable year.",
     "For purposes of this section—",
     "Except as otherwise provided in this paragraph, the term “accumulated adjustments account” means an account of the S corporation which is adjusted for the S period in a manner similar to the adjustments under section 1367 (except that no adjustment shall be made for income (and related expenses) which is exempt from tax under this title and the phrase “(but not below zero)” shall be disregarded in section 1367(a)(2)) and no adjustment shall be made for Federal taxes attributable to any taxable year in which the corporation was a C corporation.",
     "In the case of any redemption which is treated as an exchange under section 302(a) or 303(a), the adjustment in the accumulated adjustments account shall be an amount which bears the same ratio to the balance in such account as the number of shares redeemed in such redemption bears to the number of shares of stock in the corporation immediately before such redemption.",
     "In applying this section to distributions made during any taxable year, the amount in the accumulated adjustments account as of the close of such taxable year shall be determined without regard to any net negative adjustment for such taxable year.",
     "For purposes of clause (i), the term “net negative adjustment” means, with respect to any taxable year, the excess (if any) of—",
     "the reductions in the account for the taxable year (other than for distributions), over",
     "the increases in such account for such taxable year.",
     "The term “S period” means the most recent continuous period during which the corporation has been an S corporation. Such period shall not include any taxable year beginning before January 1, 1983 .",
     "An S corporation may, with the consent of all of its affected shareholders, elect to have paragraph (1) of subsection (c) not apply to all distributions made during the taxable year for which the election is made.",
     "For purposes of subparagraph (A), the term “affected shareholder” means any shareholder to whom a distribution is made by the S corporation during the taxable year.",
     "If a director receives a distribution (not in part or full payment in exchange for stock) from an S corporation with respect to any restricted bank director stock (as defined in section 1361(f)), the amount of such distribution—",
     "shall be includible in gross income of the director, and",
     "shall be deductible by the corporation for the taxable year of such corporation in which or with which ends the taxable year in which such amount is included in the gross income of the director."]
  -- US:1363
  | .entity =>
    ["Except as otherwise provided in this subchapter, an S corporation shall not be subject to the taxes imposed by this chapter.",
     "The taxable income of an S corporation shall be computed in the same manner as in the case of an individual, except that—",
     "the items described in section 1366(a)(1)(A) shall be separately stated,",
     "the deductions referred to in section 703(a)(2) shall not be allowed to the corporation,",
     "section 248 shall apply, and",
     "section 291 shall apply if the S corporation (or any predecessor) was a C corporation for any of the 3 immediately preceding taxable years.",
     "Except as provided in paragraph (2), any election affecting the computation of items derived from an S corporation shall be made by the corporation.",
     "In the case of an S corporation, elections under the following provisions shall be made by each shareholder separately—",
     "section 617 (relating to deduction and recapture of certain mining exploration expenditures), and",
     "section 901 (relating to taxes of foreign countries and possessions of the United States).",
     "If—",
     "an S corporation was a C corporation for the last taxable year before the first taxable year for which the election under section 1362(a) was effective, and",
     "the corporation inventoried goods under the LIFO method for such last taxable year,",
     "the LIFO recapture amount shall be included in the gross income of the corporation for such last taxable year (and appropriate adjustments to the basis of inventory shall be made to take into account the amount included in gross income under this paragraph).",
     "Any increase in the tax imposed by this chapter by reason of this subsection shall be payable in 4 equal installments.",
     "The first installment under subparagraph (A) shall be paid on or before the due date (determined without regard to extensions) for the return of the tax imposed by this chapter for the last taxable year for which the corporation was a C corporation and the 3 succeeding installments shall be paid on or before the due date (as so determined) for the corporation’s return for the 3 succeeding taxable years.",
     "Notwithstanding section 6601(b), for purposes of section 6601, the date prescribed for the payment of each installment under this paragraph shall be determined under this paragraph.",
     "For purposes of this subsection, the term “LIFO recapture amount” means the amount (if any) by which—",
     "the inventory amount of the inventory asset under the first-in, first-out method authorized by section 471, exceeds",
     "the inventory amount of such assets under the LIFO method.",
     "For purposes of the preceding sentence, inventory amounts shall be determined as of the close of the last taxable year referred to in paragraph (1).",
     "For purposes of this subsection—",
     "The term “LIFO method” means the method authorized by section 472.",
     "The term “inventory assets” means stock in trade of the corporation, or other property of a kind which would properly be included in the inventory of the corporation if on hand at the close of the taxable year.",
     "The inventory amount of assets under a method authorized by section 471 shall be determined—",
     "if the corporation uses the retail method of valuing inventories under section 472, by using such method, or",
     "if clause (i) does not apply, by using cost or market, whichever is lower.",
     "Except as provided in regulations, the corporation referred to in paragraph (1) shall not be treated as a member of an affiliated group with respect to the amount included in gross income under paragraph (1).",
     "Sections 1367(a)(2)(D) and 1371(c)(1) shall not apply with respect to any increase in the tax imposed by reason of this subsection."]
  -- CA:23802@RTC23802.201892199
  | .income =>
    ["(a) Section 1363(a) of the Internal Revenue Code, relating to the taxability of an “S” corporation does not apply.",
     "(b) Corporations that are “S” corporations under this chapter shall continue to be subject to the taxes imposed under Chapter 2 (commencing with Section 23101) and Chapter 3 (commencing with Section 23501), except as follows:",
     "(1) The tax imposed under Section 23151 or 23501 shall be imposed at a rate of 11/2 percent rather than the rate specified in those sections.",
     "(2) In the case of an “S” corporation that is also a financial corporation, the rate of tax specified in paragraph (1) shall be increased by the excess of the rate imposed under Section 23183 over the rate imposed under Section 23151.",
     "(c) An “S” corporation is subject to the minimum franchise tax imposed under Section 23153.",
     "(d) (1) For purposes of subdivision (b), an “S” corporation shall be allowed a deduction under Section 24416 or 24416.1 (relating to net operating loss deductions), but only with respect to losses incurred during periods in which the corporation is an “S” corporation for purposes of this part.",
     "(2) Section 1371(b) of the Internal Revenue Code, relating to denial of carryovers between “C” years and “S” years, applies for purposes of the tax imposed under subdivision (b), except as provided in paragraph (1).",
     "(3) The provisions of this subdivision do not affect the amount of any item of income or loss computed in accordance with the provisions of Section 1366 of the Internal Revenue Code, relating to pass-thru of items to shareholders.",
     "(4) For purposes of subdivision (b) of Section 17276, relating to limitations on loss carryovers, losses passed through to shareholders of an “S” corporation, to the extent otherwise allowable without application of that subdivision, shall be fully included in the net operating loss of that shareholder and then that subdivision shall be applied to the entire net operating loss.",
     "(e) For purposes of computing the taxes specified in subdivision (b), an “S” corporation shall be allowed a deduction from income for built-in gains and passive investment income for which a tax has been imposed under this part in accordance with the provisions of Section 1374 of the Internal Revenue Code, relating to tax imposed on certain built-in gains, or Section 1375 of the Internal Revenue Code, relating to tax imposed on passive investment income.",
     "(f) For purposes of computing taxes imposed under this part, as provided in subdivision (b):",
     "(1) An “S” corporation shall compute its deductions for amortization and depreciation in accordance with the provisions of Part 10 (commencing with Section 17001) of Division 2.",
     "(2) Section 465 of the Internal Revenue Code, relating to limitation of deductions to the amount at risk, shall be applied in the same manner as in the case of an individual.",
     "(3) (A) Section 469 of the Internal Revenue Code, relating to limitations on passive activity losses and credits, shall be applied in the same manner as in the case of an individual. For purposes of the tax imposed under Section 23151 or 23501, as modified by this section, material participation shall be determined in accordance with Section 469(h) of the Internal Revenue Code, relating to certain closely held “C” corporations and personal service corporations.",
     "(B) For purposes of this paragraph, the “adjusted gross income” of the “S” corporation shall be equal to its “net income,” as determined under Section 24341 with the modifications required by this subdivision, except that a deduction shall not be allowed for contributions allowed by Section 24357.",
     "(4) The deduction for bad debts under paragraph (2) of subdivision (a) of Section 24348 shall not be allowed to an “S” corporation.",
     "(g) (1) The provisions of Section 1363(d) of the Internal Revenue Code, relating to recapture of LIFO benefits, shall be modified for purposes of this part to refer to Section 19101 in lieu of Section 6601 of the Internal Revenue Code.",
     "(2) For purposes of Section 19023, relating to the definition of “estimated tax,” and Section 19142, relating to an addition to tax for underpayment of estimated tax, the tax imposed pursuant to this subdivision is not a tax imposed by this part."]
  -- CA:23803@RTC23803.20032689
  | .credits =>
    ["(a) With respect to credits that are otherwise allowed to reduce the taxes imposed under this part:",
     "(1) The amount of any credit to be claimed shall be limited to one-third of the amount otherwise allowable.",
     "(2) (A) Any unused portion of the credit allowable under paragraph (1) (one-third of the total credit) shall be allowed to be carried forward and may not be subject to additional reductions under paragraph (1) in later years.",
     "(B) No carryforward shall be allowed for the portion of the credit denied under paragraph (1) (two-thirds of the total credit).",
     "(C) Credits carried forward from taxable years beginning prior to the first taxable year in which the corporation is treated as an “S corporation” under this part, shall be reduced in accordance with paragraph (1) for that first taxable year and may not be subject to additional reductions under paragraph (1) in later years.",
     "(D) The provisions of paragraphs (2) and (3) of subdivision (f) of Section 23802 shall be applied prior to the reduction required by paragraph (1).",
     "(E) No portion of any credit to which this subdivision applies shall be passed through to the shareholders of the “S corporation.”",
     "(F) The provisions of this subdivision do not affect the amount of any credit computed under Part 10 (commencing with Section 17001) for pass through to shareholders in accordance with the provisions of Section 1366 of the Internal Revenue Code.",
     "(b) Section 1366(f) of the Internal Revenue Code, relating to special rules, shall be modified as follows:",
     "(1) The amount of tax used to compute the loss allowed by Section 1366(f)(2) shall be the amount of tax imposed on built-in gains under this part.",
     "(2) The amount of tax used to compute the reduction allowed by Section 1366(f)(3) shall be the amount of tax imposed on excess net passive income under this part."]
  -- CA:23800@RTC23800.20032684
  | .adopted =>
    ["Subchapter S of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to the tax treatment of “S corporations” and their shareholders, shall apply, except as otherwise provided."]
  -- CA:23806@RTC23806.2000862111
  | .pastC =>
    ["(a) Section 1371(a) of the Internal Revenue Code, relating to application of Subchapter C rules, is modified to provide that, notwithstanding subdivisions (a) and (e) of Sections 17024.5 and 23051.5, any election by an “S corporation” or its shareholders under Section 338 of the Internal Revenue Code, relating to certain stock purchases treated as asset acquisitions, for federal purposes shall be treated as an election for purposes of this part and a separate election under paragraph (3) of subdivision (e) of Section 17024.5 or 23051.5 shall not be allowed.",
     "(b) No election under Section 338 of the Internal Revenue Code, relating to certain stock purchases treated as asset acquisitions, shall be allowed for state purposes unless the “S corporation” or its shareholders made a valid election for federal purposes under Section 338 of the Internal Revenue Code.",
     "(c) Section 1371 (d) of the Internal Revenue Code shall not apply.",
     "(d) (1) Subdivisions (a) and (b) shall apply to any transaction occurring on or after January 1, 1998, in a taxable year beginning on or after January 1, 1997.",
     "(2) Subdivision (c) shall apply to taxable years beginning on or after January 1, 1997."]
  -- CA:23809@RTC23809.20047821
  | .pastBuilt =>
    ["There is hereby imposed a tax on built-in gains attributable to California sources, determined in accordance with the provisions of Section 1374 of the Internal Revenue Code, relating to tax imposed on certain built-in gains, as modified by this section.",
     "(a) (1) The rate of tax specified in Section 1374(b)(1) of the Internal Revenue Code shall be equal to the rate of tax imposed under Section 23151 in lieu of the rate of tax specified in Section 11(b) of the Internal Revenue Code.",
     "(2) In the case of an “S” corporation that is also a financial corporation, the rate of tax specified in paragraph (1) shall be increased by the excess of the rate imposed under Section 23183 over the rate imposed under Section 23151.",
     "(b) The provisions of Section 1374(b)(3) of the Internal Revenue Code, relating to credits, are modified to provide that the tax imposed under subdivision (a) may not be reduced by any credits allowed under this part.",
     "(c) The provisions of Section 1374(b)(4) of the Internal Revenue Code, relating to coordination with Section 1201(a), do not apply.",
     "(d) (1) For corporations described in paragraph (2), the provisions of Sections 1374(c)(1) and 1374(d)(7) of the Internal Revenue Code apply, based upon the effective date of the election to be treated as an “S” corporation for federal tax purposes, regardless of the date on which the corporation became an “S” corporation for state tax purposes.",
     "(2) This subdivision applies to a corporation that, for its last taxable year beginning before January 1, 2002, was an “S” corporation for federal tax purposes and a “C” corporation for purposes of Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), and this part, and, as a result of the enactment of Chapter 35 of the Statutes of 2002, is an “S” corporation for the corporation’s taxable years beginning on or after January 1, 2002.",
     "(e) The amendments to this section made by the act adding this subdivision shall apply to taxable years beginning on or after January 1, 2002."]
end TaxLaw.SubSLaw
