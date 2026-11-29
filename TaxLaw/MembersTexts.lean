import TaxLaw.SeparateSharesAndCredits
namespace TaxLaw.MembersLaw
open Lean
-- Compare complete normalized bodies. Only the listed questions have semantics here.
inductive Code where
  | oldEntity
  | oldEligible
  | oldPayment
  | oldLast
  | atOrdinary
  | newEntity
  | newEligible
  | newPayment
  | newLast
  | oldCredit
  | newCredit
  | paidByEntity
  | livesHere
  | livesAway
  | trustee
  | doubleEstate
  | trustPayee
  | immediately
  | recapture
  | interest
  | discrimination
  | threeLevy
  | limited
  | limitedShort
  | limitedFinal
  | grossFee
  | study
  | mail
  | liabilityShort
  | liabilityFinal
  | professional
  | professionalShort
  | professionalFinal
  | liability
  | nonresident
  | brokerage
  | securities
  | retirement
  | trustAsset
  | allocation
  | homeBase
  | liabilityUS
  | definition
  | report
  | entityExpenses
  | otherExpense
  | stateDep
  | distribution
  | adjusted
  | partnerYear
  | survivor
  | transition
  | startCost
  | formerLP
  | formerLLC
  | formerLLP
  | formerOwners
  | formerCredit
  deriving DecidableEq,Repr,ToJson,FromJson
def Code.words : Code → List String
  -- CA:19900@RTC19900.202523173
  | .oldEntity =>
    ["(a) (1) For taxable years beginning on or after January 1, 2021, and before January 1, 2026, a qualified entity doing business in this state, as defined in Section 23101, and that is required to file a return under Section 18633, 18633.5, or subdivision (a) of Section 18601, may elect to annually pay an elective tax according to or measured by its qualified net income, defined in paragraph (2), computed at the rate of 9.3 percent for the taxable year for which the election is made.",
     "(2) For purposes of this section, the “qualified net income” of a qualified entity means the sum of the pro rata share or distributive share of income, and any guaranteed payments, as described by Section 707(c) of the Internal Revenue Code, relating to guaranteed payments, subject to tax under Part 10 (commencing with Section 17001) for the taxable year of each qualified taxpayer, as defined in Section 17052.10.",
     "(b) (1) The elective tax authorized by this part shall be in addition to, and not in place of, any other tax or fee required to be paid under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001).",
     "(2) The elective tax described in this part shall be assessed and collected under Part 10.2 (commencing with Section 18401).",
     "(3) Unless the context otherwise requires, the definitions set forth in this part and those in Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), or Part 11 (commencing with Section 23001) shall apply.",
     "(c) (1) The qualified entity may include in its qualified net income the pro rata share or distributive share of the income of any of its partners, shareholders, or members upon their consent. A partner, shareholder, or member that does not consent does not prevent the qualified entity from making an election to pay the elective tax.",
     "(2) All partners, shareholders, and members of the qualified entity shall be bound by the election made under this part for the taxable year.",
     "(d) The election shall be irrevocable and shall be made on an original, timely filed return required under Part 10.2 (commencing with Section 18401) for the taxable year of the election in the form and manner as prescribed by the Franchise Tax Board.",
     "(e) The amendments made to this section by Section 14 of Chapter 3 of the Statutes of 2022 shall apply for taxable years beginning on or after January 1, 2021, and before January 1, 2026."]
  -- CA:19902@RTC19902.2022315
  | .oldEligible =>
    ["(a) For purposes of this part, “qualified entity” means an entity that meets both of the following requirements for the taxable year:",
     "(1) The entity is taxed as a partnership or “S” corporation.",
     "(2) The entity’s partners, shareholders, or members in that taxable year are exclusively corporations, as defined in Section 23038, or taxpayers as defined in Section 17004.",
     "(b) “Qualified entity” shall not include any of the following:",
     "(1) Publicly traded partnerships, as defined in Section 7704 of the Internal Revenue Code, as it read on January 1, 2021, as modified by Section 17008.5.",
     "(2) An entity that is permitted or required to be in a combined reporting group, as defined in paragraph (3) of subdivision (b) of Section 25106.5 of Title 18 of the California Code of Regulations.",
     "(c) The amendments made to this section by the act adding this subdivision shall apply for taxable years beginning on or after January 1, 2021, and before January 1, 2026."]
  -- CA:19904@RTC19904.20227052
  | .oldPayment =>
    ["(a) The elective tax authorized by this part shall be due and payable as follows:",
     "(1) For taxable years beginning on or after January 1, 2021, and before January 1, 2022, on or before the due date of the original return that the qualified entity is required to file pursuant to Part 10.2 (commencing with Section 18401) without regard to any extension of time for filing the return, for the taxable year of the election made pursuant to Section 19900.",
     "(2) For each taxable year beginning on or after January 1, 2022, and before January 1, 2026, as follows:",
     "(A) On or before June 15th during the taxable year of the election, an amount equal to, or greater than, either 50 percent of the elective tax paid the prior taxable year or one thousand dollars ($1,000), whichever is greater.",
     "(B) On or before the due date of the original return that the qualified entity is required to file pursuant to Part 10.2 (commencing with Section 18401) without regard to any extension of time for filing the return for the taxable year of the election made pursuant to Section 19900, an amount equal to the amount of the elective tax under subdivision (a) of Section 19900, less the payment made on or before June 15th of the taxable year pursuant to subparagraph (A).",
     "(b) For each taxable year beginning on or after January 1, 2022, and before January 1, 2026, if no payment is made as required in subparagraph (A) of paragraph (2) of subdivision (a) in the form and manner as prescribed by the Franchise Tax Board, the qualified entity may not make the election under Section 19900 for that taxable year.",
     "(c) This part shall not change any filing requirements under Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), or Part 11 (commencing with Section 23001).",
     "(d) (1) The Franchise Tax Board may adopt regulations that are necessary or appropriate to implement this part.",
     "(2) The Administrative Procedure Act (Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code) shall not apply to any regulation, rule, guideline, or procedure prescribed by the Franchise Tax Board pursuant to this part."]
  -- CA:19906@RTC19906.20218215
  | .oldLast =>
    ["(a) Except as provided in subdivision (b), this part shall remain in effect only until December 1, 2026, and as of that date is repealed.",
     "(b) If before December 1, 2026, Section 164(b)(6) of the Internal Revenue Code, relating to the limitation on individual deductions for taxable years 2018 through 2025, as it read on January 1, 2021, is repealed, this part would become inoperative for taxable years beginning on or after the January 1 after Section 164(b)(6) of the Internal Revenue Code, as it read on January 1, 2021, is repealed, and shall be repealed December 1 of that taxable year."]
  -- CA:19907@RTC19907.202523174
  | .atOrdinary =>
    ["Unless otherwise specifically provided, the terms “Internal Revenue Code,” “Internal Revenue Code of 1954,” or “Internal Revenue Code of 1986,” for purposes of this part, mean Title 26 of the United States Code, including all amendments thereto, as enacted on the specified date for the applicable taxable year as defined in paragraph (1) of subdivision (a) of Section 17024.5."]
  -- CA:19910@RTC19910.20251717
  | .newEntity =>
    ["(a) (1) For taxable years beginning on or after January 1, 2026, and before January 1, 2031, a qualified entity doing business in this state, as defined in Section 23101, and that is required to file a return under Section 18633, 18633.5, or subdivision (a) of Section 18601, may elect to annually pay an elective tax according to or measured by its qualified net income, defined in paragraph (2), computed at the rate of 9.3 percent for the taxable year for which the election is made.",
     "(2) For purposes of this section, the “qualified net income” of a qualified entity means the sum of the pro rata share or distributive share of income, and any guaranteed payments, as described by Section 707(c) of the Internal Revenue Code, relating to guaranteed payments, subject to tax under Part 10 (commencing with Section 17001) for the taxable year of each qualified taxpayer, as defined in Section 17052.11.",
     "(b) (1) The elective tax authorized by this part shall be in addition to, and not in place of, any other tax or fee required to be paid under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001).",
     "(2) The elective tax described in this part shall be assessed and collected under Part 10.2 (commencing with Section 18401).",
     "(3) Unless the context otherwise requires, the definitions set forth in this part and those in Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), or Part 11 (commencing with Section 23001) shall apply.",
     "(c) (1) The qualified entity may include in its qualified net income the pro rata share or distributive share of the income of any of its partners, shareholders, or members upon their consent. A partner, shareholder, or member that does not consent does not prevent the qualified entity from making an election to pay the elective tax.",
     "(2) All partners, shareholders, and members of the qualified entity shall be bound by the election made under this part for the taxable year.",
     "(d) The election shall be irrevocable and shall be made on an original, timely filed return required under Part 10.2 (commencing with Section 18401) for the taxable year of the election in the form and manner as prescribed by the Franchise Tax Board."]
  -- CA:19912@RTC19912.20251717
  | .newEligible =>
    ["(a) For purposes of this part, “qualified entity” means an entity that meets both of the following requirements for the taxable year:",
     "(1) The entity is taxed as a partnership or “S” corporation.",
     "(2) The entity’s partners, shareholders, or members in that taxable year are exclusively corporations, as defined in Section 23038, or taxpayers as defined in Section 17004.",
     "(b) “Qualified entity” shall not include any of the following:",
     "(1) Publicly traded partnerships, as defined in Section 7704 of the Internal Revenue Code, as it read on January 1, 2021, as modified by Section 17008.5.",
     "(2) An entity that is permitted or required to be in a combined reporting group, as defined in paragraph (3) of subdivision (b) of Section 25106.5 of Title 18 of the California Code of Regulations."]
  -- CA:19914@RTC19914.20251717
  | .newPayment =>
    ["(a) The elective tax authorized by this part shall be due and payable as follows:",
     "(1) On or before June 15 during the taxable year of the election, an amount equal to, or greater than, either 50 percent of the elective tax paid the prior taxable year or one thousand dollars ($1,000), whichever is greater.",
     "(2) On or before the due date of the original return that the qualified entity is required to file pursuant to Part 10.2 (commencing with Section 18401) without regard to any extension of time for filing the return for the taxable year of the election made pursuant to Section 19910, an amount equal to the amount of the elective tax under subdivision (a) of Section 19910, less the payment made on or before June 15 of the taxable year pursuant to paragraph (1).",
     "(b) Notwithstanding subdivision (a), if no payment is made as required by paragraph (1) or (2) of subdivision (a), or if a payment is made that is less than the amount required by paragraph (1) or (2) of subdivision (a), a qualified entity may make the election under Section 19910 for that taxable year.",
     "(c) All payments made pursuant to this section shall be made in the form and manner as prescribed by the Franchise Tax Board.",
     "(d) This part shall not change any filing requirements under Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), or Part 11 (commencing with Section 23001).",
     "(e) (1) The Franchise Tax Board may adopt regulations that are necessary or appropriate to implement this part.",
     "(2) The Administrative Procedure Act (Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code) shall not apply to any regulation, rule, guideline, or procedure prescribed by the Franchise Tax Board pursuant to this part."]
  -- CA:19916@RTC19916.20251717
  | .newLast =>
    ["(a) This part shall only become operative if the operation of Section 164(b)(6) of the Internal Revenue Code, relating to the limitation on individual deductions for taxable years 2018 through 2025, is extended.",
     "(b) Except as provided in subdivision (c), this part shall remain in effect only until December 1, 2031, and as of that date is repealed.",
     "(c) If before December 1, 2031, Section 164(b)(6) of the Internal Revenue Code, is repealed, this part would become inoperative for taxable years beginning on or after the January 1 after Section 164(b)(6) of the Internal Revenue Code is repealed, and this part shall be repealed as of December 1 of that year."]
  -- CA:17052.10@RTC17052.10.2025177
  | .oldCredit =>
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
  | .newCredit =>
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
  -- CA:18006@RTC18006.200318515
  | .paidByEntity =>
    ["For purposes of determining a credit under Section 18001 (relating to residents) or Section 18002 (relating to nonresidents), both of the following apply:",
     "(a) A member of a partnership is allowed to treat his, her, or its pro rata share of net income taxes paid to another state by the partnership as if those taxes had been paid directly by the partner.",
     "(b) (1) A shareholder of a corporation that is an S corporation under Chapter 4.5 (commencing with Section 23800) of Part 11 is allowed to treat his or her pro rata share of net income taxes paid to another state by the S corporation as if those taxes had been paid by the shareholder.",
     "(2) This subdivision applies only if either of the following requirements is met:",
     "(A) The state imposing the tax does not allow corporations to elect to be treated as an S corporation.",
     "(B) The state imposes a tax on S corporations and the corporation referred to in paragraph (1) has elected to be treated as an S corporation in the other state."]
  -- CA:18001@RTC18001.20023743
  | .livesHere =>
    ["(a) Subject to the following conditions, residents shall be allowed a credit against the “net tax” (as defined by Section 17039) for net income taxes imposed by and paid to another state (not including any preference, alternative, or minimum tax comparable to the tax imposed by Section 17062) on income taxable under this part:",
     "(1) The credit shall be allowed only for taxes paid to the other state (not including any preference, alternative, or minimum tax comparable to the tax imposed by Section 17062) on income derived from sources within that state which is taxable under its laws irrespective of the residence or domicile of the recipient.",
     "This paragraph shall not apply to residents to whom subdivision (b) of Section 17014 applies.",
     "(2) The credit shall not be allowed if the other state allows residents of this state a credit against the taxes imposed by that state (not including any preference, alternative, or minimum tax comparable to the tax imposed by Section 17062) for “net tax” (as defined by Section 17039) paid or payable under this part.",
     "(3) The credit shall not exceed the proportion of the “net tax” (as defined by Section 17039) payable under this part as the income subject to tax in the other state (not including any preference, alternative, or minimum tax comparable to the tax imposed by Section 17062) and also taxable under this part bears to the taxpayer’s entire income upon which the “net tax” (as defined by Section 17039) is imposed by this part.",
     "(4) No credit shall be allowed under this section for any tax imposed by Section 17062.",
     "(b) For purposes of this section, the amount of “net income taxes” paid to another state shall include the taxpayer’s pro rata share of any taxes on, or according to, or measured by, income or profits paid or accrued, which were paid by an S corporation, as provided by Section 18006.",
     "(c) For purposes of this section, “income derived from sources within that state” shall be determined by applying the nonresident sourcing rules for determining income from sources within this state, as specified in Chapter 11 (commencing with Section 17951), and the regulations thereunder."]
  -- CA:18002@RTC18002.199013499
  | .livesAway =>
    ["(a) Subject to the following conditions, nonresidents shall be allowed a credit against the “net tax” (as defined by Section 17039) for net income taxes imposed by and paid to the state of residence (not including any preference, alternative, or minimum tax comparable to the tax imposed by Section 17062) on income taxable under this part:",
     "(1) The credit shall be allowed only if the state of residence either does not tax income of residents of this state derived from sources within that state or allows residents of this state a credit against the taxes imposed by that state on such income for “net tax” (as defined by Section 17039) paid or payable thereon under this part.",
     "(2) The credit shall not be allowed for taxes paid to a state which allows its residents a credit against the taxes imposed by that state for “net tax” (as defined by Section 17039) paid or payable under this part irrespective of whether its residents are allowed a credit against the taxes imposed by this part for income taxes paid to that state.",
     "(3) Credit shall be allowed only for such proportion of the taxes paid to the state of residence (not including any preference, alternative, or minimum tax comparable to the tax imposed by Section 17062) as the income taxable under this part and also subject to tax in the state of residence bears to the entire income upon which the taxes paid to the state of residence are imposed.",
     "(4) The credit shall not exceed such proportion of the “net tax” (as defined by Section 17039) payable under this part as the income subject to tax in the state of residence and also taxable under this part bears to the entire income taxable under this part.",
     "(5) No credit shall be allowed under this section for any tax imposed by Section 17062.",
     "(b) For purposes of this section, the amount of “net income taxes” paid to another state shall include the taxpayer’s pro rata share of any taxes on, or according to, or measured by, income or profits paid or accrued, which were paid by an S corporation, as provided by Section 18006."]
  -- CA:18003@RTC18003.1959321
  | .trustee =>
    ["For the purpose of this chapter an estate or trust is considered a resident of the state which taxes the income of the estate or trust irrespective of whether the income is derived from sources within that state."]
  -- CA:18004@RTC18004.1959321
  | .doubleEstate =>
    ["If an estate or trust is a resident of this State and also a resident of another state, it shall, notwithstanding the limitations contained in Sections 18001 and 18002, be allowed a credit against the taxes imposed by this part for net income taxes imposed by and paid to the other state, subject to the following conditions:",
     "(a) Credit shall be allowed only for such proportion of the taxes paid to the other state as the income taxable under this part and also subject to tax in the other state bears to the entire income upon which the taxes paid to the other state are imposed.",
     "(b) The credit shall not exceed such proportion of the tax payable under this part as the income subject to tax in the other state and also taxable under this part bears to the entire income taxable under this part."]
  -- CA:18005@RTC18005.1957215
  | .trustPayee =>
    ["A resident beneficiary of an estate or trust who is taxable on the income of the estate or trust under Chapter 9 of this part shall, subject to the following conditions, be allowed a credit against the taxes imposed by this part on such income for net income taxes paid by the estate or trust to another state on such income:",
     "(a) Credit shall be allowed only for such proportion of the tax paid to the other state by the estate or trust as the income of the estate or trust which is taxable to the beneficiary under this part and also taxed to the estate or trust in the other state bears to the entire income of the estate or trust upon which the taxes paid to the other state were imposed.",
     "(b) The credit shall not exceed such proportion of the tax payable under this part as the income of the estate or trust which is taxable to the beneficiary under this part and also taxed to the estate or trust in the other state bears to the beneficiary’s entire income upon which the tax is imposed by this part."]
  -- CA:18007@RTC18007.1959321
  | .immediately =>
    ["If any taxes paid to another state for which a taxpayer has been allowed a credit under this chapter are at any time credited or refunded to the taxpayer, the taxpayer shall immediately report that fact to the Franchise Tax Board."]
  -- CA:18008@RTC18008.1957215
  | .recapture =>
    ["A tax equal to the credit allowed for the taxes credited or refunded by the other state is due and payable from the taxpayer upon notice and demand from the Franchise Tax Board."]
  -- CA:18009@RTC18009.19933116
  | .interest =>
    ["Interest shall be assessed, collected and paid in the same manner as the tax at the adjusted annual rate established pursuant to Section 19521 from the date the credit was allowed under this part to the date of payment."]
  -- CA:18011@RTC18011.1957215
  | .discrimination =>
    ["The credit against the taxes imposed by this part for net income taxes paid to another state shall not be allowed to any taxpayer or any class of taxpayers if the allowance of the credit will result in an invalid or illegal discrimination against another taxpayer or another class of taxpayers."]
  -- CA:17851.5@RTC17851.5.2017561234
  | .threeLevy =>
    ["Notwithstanding the provisions of Section 701 of the Internal Revenue Code, relating to partners, not partnerships, subject to tax, a partnership, as an entity shall be subject to Chapter 10.5 (commencing with Section 17935), relating to tax on limited partnerships, Chapter 10.6 (commencing with Section 17941), relating to tax on limited liability companies, and Chapter 10.7 (commencing with Section 17948), relating to tax on limited liability partnerships."]
  -- CA:17935@RTC17935.20262325
  | .limited =>
    ["(a) Except as provided in subdivision (f), for each taxable year beginning on or after January 1, 1997, every limited partnership doing business in this state (as defined by Section 23101) and required to file a return under Section 18633 shall pay annually to this state a tax for the privilege of doing business in this state in an amount equal to the applicable amount specified in Section 23153.",
     "(b) (1) In addition to any limited partnership that is doing business in this state and therefore is subject to the tax imposed by subdivision (a), for each taxable year beginning on or after January 1, 1997, every limited partnership that has executed, acknowledged, and filed a certificate of limited partnership with the Secretary of State pursuant to Section 15621 or 15902.01 of the Corporations Code, and every foreign limited partnership that has registered with the Secretary of State pursuant to Section 15692 or 15909.01 of the Corporations Code, shall pay annually the tax prescribed in subdivision (a). The tax shall be paid for each taxable year, or part thereof, until a certificate of cancellation is filed on behalf of the limited partnership with the office of the Secretary of State pursuant to Section 15623, 15696, 15902.03, or 15909.07 of the Corporations Code.",
     "(2) If a taxpayer files a return with the Franchise Tax Board that is designated its final return, that board shall notify the taxpayer that the tax imposed by this chapter is due annually until a certificate of cancellation is filed with the Secretary of State pursuant to Section 15623, 15696, 15902.03, or 15909.07 of the Corporations Code.",
     "(c) The tax imposed by this chapter shall be due and payable on the date the return is required to be filed under former Section 18432 or 18633.",
     "(d) For purposes of this section, “limited partnership” means any partnership formed by two or more persons under the laws of this state or any other jurisdiction and having one or more general partners and one or more limited partners.",
     "(e) Notwithstanding subdivision (b), any limited partnership that ceased doing business prior to January 1, 1997, filed a final return with the Franchise Tax Board for a taxable year ending before January 1, 1997, and filed a certificate of dissolution with the Secretary of State pursuant to Section 15623 of the Corporations Code prior to January 1, 1997, shall not be subject to the tax imposed by this chapter for any period following the date the certificate of dissolution was filed with the Secretary of State, but only if the limited partnership files a certificate of cancellation with the Secretary of State pursuant to Section 15623 of the Corporations Code. In the case where a notice of proposed deficiency assessment of tax or a notice of tax due (whichever is applicable) is mailed after January 1, 2001, the first sentence of this subdivision shall not apply unless the certificate of cancellation is filed with the Secretary of State not later than 60 days after the date of the mailing of the notice.",
     "(f) (1) (A) Every limited partnership doing business in this state as described in subdivision (a) that files a certificate of limited partnership or registers with the Secretary of the State pursuant to subdivision (b) on or after January 1, 2021, and before January 1, 2024, shall not be subject to the tax imposed under this section for its first taxable year.",
     "(B) This subdivision shall become operative only for a taxable year in which any budget measure appropriates one dollar ($1) or more to the Franchise Tax Board for the costs associated with administration of this subdivision.",
     "(2) For taxable years beginning on or after January 1, 2027, and before January 1, 2030, every limited partnership required to file a return under Section 18633 shall, instead of the amount specified in Section 23153, pay the annual tax to this state in the amount of four hundred dollars ($400) for its first taxable year."]
  -- CA:17936@RTC17936.199760410
  | .limitedShort =>
    ["A limited partnership shall not be subject to the taxes imposed by this chapter if the limited partnership did no business in this state during the taxable year and the taxable year was 15 days or less."]
  -- CA:17937@RTC17937.200677349
  | .limitedFinal =>
    ["(a) A limited partnership shall not be subject to the taxes imposed by this chapter for a taxable year if the limited partnership does all of the following:",
     "(1) Files with the Franchise Tax Board a timely final annual tax return for the preceding taxable year.",
     "(2) Does not do business in this state after the end of the taxable year for which the final annual tax return was filed.",
     "(3) Files a certificate of cancellation with the Secretary of State, pursuant to Section 15623 or 15696 of the Corporations Code, before the end of the 12-month period beginning with the date the final annual tax return was filed.",
     "(b) For purposes of this section, a “final annual tax return” is a return described in Section 18633 that is filed on or before the due date of the return, as extended, that the taxpayer designates in the manner prescribed by the Franchise Tax Board as the taxpayer’s final annual return for purposes of the tax imposed under this chapter. For purposes of this chapter, a “final annual tax return” is a return filed pursuant to Section 18633 where the taxpayer is not required to file a subsequent return to reflect the imposition of tax under this chapter."]
  -- CA:17942@RTC17942.20087636
  | .grossFee =>
    ["(a) In addition to the tax imposed under Section 17941, every limited liability company subject to tax under Section 17941 shall pay annually to this state a fee equal to:",
     "(1) Nine hundred dollars ($900), if the total income from all sources derived from or attributable to this state for the taxable year is two hundred fifty thousand dollars ($250,000) or more, but less than five hundred thousand dollars ($500,000).",
     "(2) Two thousand five hundred dollars ($2,500), if the total income from all sources derived from or attributable to this state for the taxable year is five hundred thousand dollars ($500,000) or more, but less than one million dollars ($1,000,000).",
     "(3) Six thousand dollars ($6,000), if the total income from all sources derived from or attributable to this state for the taxable year is one million dollars ($1,000,000) or more, but less than five million dollars ($5,000,000).",
     "(4) Eleven thousand seven hundred ninety dollars ($11,790), if the total income from all sources derived from or attributable to this state for the taxable year is five million dollars ($5,000,000) or more.",
     "(b) (1) (A) For purposes of this section, “total income from all sources derived from or attributable to this state” means gross income, as defined in Section 24271, plus the cost of goods sold that are paid or incurred in connection with the trade or business of the taxpayer. However, “total income from all sources derived from or attributable to this state” shall not include allocation or attribution of income or gain or distributions made to a limited liability company in its capacity as a member of, or holder of an economic interest in, another limited liability company if the allocation or attribution of income or gain or distributions are directly or indirectly attributable to income that is subject to the payment of the fee described in this section.",
     "(B) For purposes of this section, “total income from all sources derived from or attributable to this state” shall be determined using the rules for assigning sales under Sections 25135 and 25136 and the regulations thereunder, as modified by regulations under Section 25137, other than those provisions that exclude receipts from the sales factor.",
     "(2) In the event a taxpayer is a commonly controlled limited liability company, the total income from all sources derived from or attributable to this state, taking into account any election under Section 25110, may be determined by the Franchise Tax Board to be the total income of all the commonly controlled limited liability company members if it determines that multiple limited liability companies were formed for the primary purpose of reducing fees payable under this section. A determination by the Franchise Tax Board under this subdivision may only be made with respect to one limited liability company in a commonly controlled group. However, each commonly controlled limited liability company shall be jointly and severally liable for the fee. For purposes of this section, commonly controlled limited liability companies shall include the taxpayer and any other partnership or limited liability company doing business (as defined in Section 23101) in this state and required to file a return under Section 18633 or 18633.5, in which the same persons own, directly or indirectly, more than 50 percent of the capital interests or profits interests.",
     "(c) The fee assessed under this section shall be due and payable on the date the return of the limited liability company is required to be filed under Section 18633.5, shall be collected and refunded in the same manner as the taxes imposed by this part, and shall be subject to interest and applicable penalties.",
     "(d) (1) The fee imposed by this section shall be estimated and paid on or before the 15th day of the sixth month of the current taxable year.",
     "(2) A penalty of 10 percent of the amount of any underpayment shall be added to the fee. The underpayment amount shall be equal to the difference between the total amount of the fee imposed by this section for the taxable year less the amount paid under paragraph (1) by the date specified in that paragraph. A penalty shall not be imposed with respect to any fee estimated and paid under this section if the amount paid by the date prescribed in this subdivision is equal to or greater than the total amount of the fee of the limited liability company for the preceding taxable year."]
  -- CA:17943@RTC17943.20013913
  | .study =>
    ["It is the intent of the Legislature that the amount of the annual fee described in Section 17942 shall apply to the taxable year beginning January 1, 2001, and subsequent taxable years, notwithstanding the results of any study prepared by the Franchise Tax Board and submitted to the Joint Legislative Budget Committee pursuant to former Section 17943."]
  -- CA:17944@RTC17944.199695219
  | .mail =>
    ["(a) The effective date of dissolution, withdrawal, or cancellation of a limited liability company is the date on which the certified copy of the court decree, judgment, or order declaring the limited liability company duly wound up and dissolved is filed in the office of the Secretary of State or the date on which the certificate of winding up and dissolution is filed in the office of the Secretary of State. For the purposes of this chapter, the effective date of cancellation of registration of a foreign limited liability company is the date on which the certificate of cancellation of registration is filed in the office of the Secretary of State.",
     "(b) The Secretary of State shall, through an information program and by forms and instructions, recommend that all required documents filed with the Secretary of State be sent, if mailed, by certified mail with return receipt requested. The Secretary of State shall also notify persons that receipt of documents by the Secretary of State will be acknowledged within 21 days of receipt.",
     "(c) On or before 21 days after their receipt, the Secretary of State shall provide a payer with acknowledgment of the receipt of documents submitted by a limited liability company pursuant to this chapter."]
  -- CA:17946@RTC17946.199695219
  | .liabilityShort =>
    ["A limited liability company shall not be subject to the taxes and fees imposed by this chapter if the limited liability company did no business in this state during the taxable year and the taxable year was 15 days or less."]
  -- CA:17947@RTC17947.201241927
  | .liabilityFinal =>
    ["(a) A limited liability company shall not be subject to the taxes imposed by this chapter for a taxable year if the limited liability company does all of the following:",
     "(1) Files with the Franchise Tax Board a timely final annual tax return for the preceding taxable year.",
     "(2) Does not do business in this state after the end of the taxable year for which the final annual tax return was filed.",
     "(3) Files a certificate of dissolution with the Secretary of State, pursuant to Section 17707.08 of the Corporations Code, or a certificate of cancellation with the Secretary of State pursuant to Section 17708.06 of the Corporations Code, before the end of the 12-month period beginning with the date the final annual tax return was filed.",
     "(b) For purposes of this section, a “final annual tax return” is a return described in Section 18633.5 that is filed on or before the due date of the return, as extended, that the taxpayer designates in the manner prescribed by the Franchise Tax Board as the taxpayer’s final return for purposes of the tax imposed under this chapter. For purposes of this chapter, a “final annual tax return” is a return filed pursuant to Section 18633.5 where the taxpayer is not required to file a subsequent return to reflect the imposition of tax under this chapter."]
  -- CA:17948@RTC17948.20262327
  | .professional =>
    ["(a) Except as provided in subdivision (e), for each taxable year beginning on or after January 1, 1997, every limited liability partnership doing business in this state (as defined in Section 23101) and required to file a return under Section 18633 shall pay annually to the Franchise Tax Board a tax for the privilege of doing business in this state in an amount equal to the applicable amount specified in paragraph (1) of subdivision (d) of Section 23153 for the taxable year.",
     "(b) In addition to any limited liability partnership that is doing business in this state and therefore is subject to the tax imposed by subdivision (a), for each taxable year beginning on or after January 1, 1997, every registered limited liability partnership that has registered with the Secretary of State pursuant to Section 16953 of the Corporations Code and every foreign limited liability partnership that has registered with the Secretary of State pursuant to Section 16959 of the Corporations Code shall pay annually the tax prescribed in subdivision (a). The tax shall be paid for each taxable year, or part thereof, until any of the following occurs:",
     "(1) A notice of cessation is filed with the Secretary of State pursuant to subdivision (b) of Section 16954 or 16960 of the Corporations Code.",
     "(2) A foreign limited liability partnership withdraws its registration pursuant to subdivision (a) of Section 16960 of the Corporations Code.",
     "(3) The registered limited liability partnership or foreign limited liability partnership has been dissolved and finally wound up.",
     "(c) The tax assessed under this section shall be due and payable on the date the return is required to be filed under Section 18633.",
     "(d) If a taxpayer files a return with the Franchise Tax Board that is designated as its final return, the Franchise Tax Board shall notify the taxpayer that the annual tax shall continue to be due annually until a certificate of cancellation is filed with the Secretary of State pursuant to Section 16954 or 16960 of the Corporations Code.",
     "(e) (1) (A) Every limited liability partnership doing business in this state as described in subdivision (a) that registers with the Secretary of the State pursuant to subdivision (b) on or after January 1, 2021, and before January 1, 2024, shall not be subject to the tax imposed under this section for its first taxable year.",
     "(B) This subdivision shall become operative only for a taxable year in which any budget measure appropriates one dollar ($1) or more to the Franchise Tax Board for the costs associated with administration of this subdivision.",
     "(2) For taxable years beginning on or after January 1, 2027, and before January 1, 2030, every limited liability partnership required to file a return under Section 18633 shall, instead of the amount specified in Section 23153, pay the annual tax to this state in the amount of four hundred dollars ($400) for its first taxable year."]
  -- CA:17948.2@RTC17948.2.199695220
  | .professionalShort =>
    ["A registered limited liability partnership or foreign limited liability partnership shall not be subject to the taxes and fees imposed by this chapter if the registered limited liability partnership or foreign limited liability partnership did no business in this state during the taxable year and the taxable year was 15 days or less."]
  -- CA:17948.3@RTC17948.3.200677353
  | .professionalFinal =>
    ["(a) A registered limited liability partnership shall not be subject to the taxes imposed by this chapter for a taxable year if the registered limited liability partnership does all of the following:",
     "(1) Files with the Franchise Tax Board a timely final annual tax return for the preceding taxable year.",
     "(2) Does not do business within this state after the end of the taxable year for which the final annual tax return was filed.",
     "(3) Files a notice in accordance with subdivision (b) of Section 16954 or subdivision (b) of Section 16960 of the Corporations Code with the Secretary of State before the end of the 12-month period beginning with the date of the final annual tax return was filed.",
     "(b) For purposes of this section, a “final annual tax return” is a return described in Section 18633 that is filed on or before the due date of the return, as extended, that the taxpayer designates in the manner prescribed by the Franchise Tax Board as the taxpayer’s final annual tax return for purposes of the tax imposed under this chapter. For purposes of this chapter, a “final annual tax return” is a return filed pursuant to Section 18633 where the taxpayer is not required to file a subsequent return to reflect the imposition of tax under this chapter."]
  -- CA:17941@RTC17941.2026857
  | .liability =>
    ["(a) Except as provided in subdivision (g), for each taxable year beginning on or after January 1, 1997, a limited liability company doing business in this state (as defined in Section 23101) shall pay annually to this state a tax for the privilege of doing business in this state in an amount equal to the applicable amount specified in subdivision (d) of Section 23153 for the taxable year.",
     "(b) (1) In addition to any limited liability company that is doing business in this state and is therefore subject to the tax imposed by subdivision (a), for each taxable year beginning on or after January 1, 1997, a limited liability company shall pay annually the tax prescribed in subdivision (a) if articles of organization have been accepted, or a certificate of registration has been issued, by the office of the Secretary of State. The tax shall be paid for each taxable year, or part thereof, until a certificate of cancellation of registration or of articles of organization is filed on behalf of the limited liability company with the office of the Secretary of State.",
     "(2) If a taxpayer files a return with the Franchise Tax Board that is designated as its final return, the Franchise Tax Board shall notify the taxpayer that the annual tax shall continue to be due annually until a certificate of dissolution is filed with the Secretary of State pursuant to Section 17707.08 of the Corporations Code or a certificate of cancellation is filed with the Secretary of State pursuant to Section 17708.06 of the Corporations Code.",
     "(c) The tax assessed under this section shall be due and payable on or before the 15th day of the fourth month of the taxable year.",
     "(d) For purposes of this section, “limited liability company” means an organization, other than a limited liability company that is exempt from the tax and fees imposed under this chapter pursuant to Section 23701h or Section 23701x, that is formed by one or more persons under the law of this state, any other country, or any other state, as a “limited liability company” and that is not taxable as a corporation for California tax purposes.",
     "(e) Notwithstanding anything in this section to the contrary, if the office of the Secretary of State files a certificate of cancellation pursuant to Section 17707.02 of the Corporations Code for any limited liability company, then paragraph (1) of subdivision (f) of Section 23153 shall apply to that limited liability company as if the limited liability company were properly treated as a corporation for that limited purpose only, and paragraph (2) of subdivision (f) of Section 23153 shall not apply. Nothing in this subdivision entitles a limited liability company to receive a reimbursement for any annual taxes or fees already paid.",
     "(f) (1) Notwithstanding any provision of this section to the contrary, for taxable years beginning on or after January 1, 2020, a limited liability company that is a small business solely owned by a deployed member of the United States Armed Forces shall not be subject to the tax imposed under this section for any taxable year the owner is deployed and the limited liability company operates at a loss or ceases operation.",
     "(2) The Franchise Tax Board may promulgate regulations as necessary or appropriate to carry out the purposes of this subdivision, including a definition for “ceases operation.”",
     "(3) For the purposes of this subdivision, all of the following definitions apply:",
     "(A) “Deployed” means being called to active duty or active service during a period when a Presidential Executive order specifies that the United States is engaged in combat or homeland defense. “Deployed” does not include either of the following:",
     "(i) Temporary duty for the sole purpose of training or processing.",
     "(ii) A permanent change of station.",
     "(B) “Operates at a loss” means a limited liability company’s expenses exceed its receipts.",
     "(C) “Small business” means a limited liability company with total income from all sources derived from, or attributable to, the state of two hundred fifty thousand dollars ($250,000) or less.",
     "(4) This subdivision shall become inoperative for taxable years beginning on or after January 1, 2030.",
     "(g) (1) (A) Every limited liability company doing business in this state as described in subdivision (a) that organizes or registers with the Secretary of the State pursuant to subdivision (b) on or after January 1, 2021, and before January 1, 2024, shall not be subject to the tax imposed under this section for its first taxable year.",
     "(B) This subdivision shall become operative only for a taxable year in which any budget measure appropriates one dollar ($1) or more to the Franchise Tax Board for the costs associated with administration of this subdivision.",
     "(2) For taxable years beginning on or after January 1, 2027, and before January 1, 2030, every limited liability company required to file a return under Section 18633.5 shall, instead of the amount specified in Section 23153, pay the annual tax to this state in the amount of four hundred dollars ($400) for its first taxable year."]
  -- CA:17951@RTC17951.2004621
  | .nonresident =>
    ["(a) For purposes of computing “taxable income of a nonresident or part-year resident” under paragraph (1) of subdivision (i) of Section 17041, in the case of nonresident taxpayers the gross income includes only the gross income from sources within this state.",
     "(b) Notwithstanding subdivision (a), the gross income of a nonresident taxpayer does not include income not subject to the Personal Income Tax Law (Part 10 (commencing with Section 17001) of Division 2) by operation of the following federal laws:",
     "(1) Section 11108 of Title 46, United States Code, relating to compensation for the performance of duties of certain merchant seamen.",
     "(2) Section 11502 of Title 49, United States Code, relating to compensation of an employee of a rail carrier.",
     "(3) Section 14503 of Title 49, United States Code, relating to compensation of an employee of a motor carrier.",
     "(4) Section 40116 of Title 49, United States Code, relating to the pay of an employee of an air carrier.",
     "(5) Section 571 of Title 50, Appendix, United States Code, relating to military compensation of service members."]
  -- CA:17952@RTC17952.200192020
  | .brokerage =>
    ["For purposes of computing “taxable income of a nonresident or part-year resident” under paragraph (1) of subdivision (i) of Section 17041, income of nonresidents from stocks, bonds, notes, or other intangible personal property is not income from sources within this state unless the property has acquired a business situs in this state, except that if a nonresident buys or sells such property in this state or places orders with brokers in this state to buy or sell such property so regularly, systematically, and continuously as to constitute doing business in this state, the profit or gain derived from such activity is income from sources within this state irrespective of the situs of the property."]
  -- CA:17955@RTC17955.200192024
  | .securities =>
    ["(a) For purposes of computing “taxable income of a nonresident or part-year resident” under paragraph (1) of subdivision (i) of Section 17041, notwithstanding Sections 17951, 17952, and 17953, gross income of a nonresident (as defined in Section 17015) from sources within this state shall not include dividends, interest, or gains and losses from qualifying investment securities if any of the following apply:",
     "(1) In the case of an individual, with respect to the qualifying investment securities, the taxpayer’s only contact with this state is through a broker, dealer, or investment adviser located in this state.",
     "(2) In the case of a partner’s distributive share of income from qualifying investment securities, the partnership qualifies as an investment partnership, whether or not the partnership has a usual place of business located in this state.",
     "(3) In the case of a beneficiary of a qualifying estate or trust, the taxpayer’s only contact with this state is through an investment account managed by a corporate fiduciary located in this state.",
     "(4) In the case of a unit holder in a regulated investment company (as defined in Section 851 of the Internal Revenue Code), to the extent of the dividends distributed by the regulated investment company, whether or not the regulated investment company has a principal place of business in this state.",
     "(b) This section shall not apply to income derived from investment activity that is interrelated with any trade or business activity of the nonresident or an entity in which the nonresident owns an interest in this state, whose primary activities are separate and distinct from the acts of acquiring, managing, or disposing of qualified investment securities, or if those securities were acquired with working capital of a trade or business activity conducted in this state in which the nonresident owns an interest.",
     "(c) For purposes of this section:",
     "(1) “Investment partnership” means a partnership that meets both of the following requirements:",
     "(A) No less than 90 percent of the partnership’s cost of its total assets consist of qualifying investment securities, deposits at banks or other financial institutions, and office space and equipment reasonably necessary to carry on its activities as an investment partnership.",
     "(B) No less than 90 percent of its gross income consists of interest, dividends, and gains from the sale or exchange of qualifying investment securities.",
     "(2) “Qualifying estate or trust” means an estate or trust that meets both of the following requirements:",
     "(A) No less than 90 percent of the estate’s or trust’s cost of its total assets consist of qualifying investment securities, deposits at banks or other financial institutions, and office space and equipment reasonably necessary to carry on its investment activities.",
     "(B) No less than 90 percent of its gross income consists of interest, dividends, and gains from the sale or exchange of qualifying investment securities.",
     "(3) (A) “Qualifying investment securities” include all of the following:",
     "(i) Common stock, including preferred or debt securities convertible into common stock, and preferred stock.",
     "(ii) Bonds, debentures, and other debt securities.",
     "(iii) Foreign and domestic currency deposits or equivalents and securities convertible into foreign securities.",
     "(iv) Mortgage- or asset-backed securities secured by federal, state, or local governmental agencies.",
     "(v) Repurchase agreements and loan participations.",
     "(vi) Foreign currency exchange contracts and forward and futures contracts on foreign currencies.",
     "(vii) Stock and bond index securities and futures contracts, and other similar financial securities and futures contracts on those securities.",
     "(viii) Options for the purchase or sale of any of the securities, currencies, contracts, or financial instruments described in clauses (i) to (vii), inclusive.",
     "(ix) Regulated futures contracts.",
     "(B) “Qualifying investment securities” does not include an interest in a partnership unless that partnership is itself an investment partnership."]
  -- CA:17952.5@RTC17952.5.20101435
  | .retirement =>
    ["(a) For purposes of computing “taxable income of a nonresident or part-year resident” under paragraph (1) of subdivision (i) of Section 17041, gross income of a nonresident, as defined in Section 17015, from sources within this state shall not include “qualified retirement income” received on or after January 1, 1996, for any part of the taxable year during which the taxpayer was not a resident of this state.",
     "(b) For purposes of this section, “qualified retirement income” means income from any of the following:",
     "(1) A qualified trust under Section 401(a) of the Internal Revenue Code that is exempt under Section 501(a) of the Internal Revenue Code from taxation.",
     "(2) A simplified employee pension as defined in Section 408(k) of the Internal Revenue Code.",
     "(3) An annuity plan described in Section 403(a) of the Internal Revenue Code.",
     "(4) An annuity contract described in Section 403(b) of the Internal Revenue Code.",
     "(5) An individual retirement plan described in Section 7701(a)(37) of the Internal Revenue Code.",
     "(6) An eligible deferred compensation plan as defined in Section 457 of the Internal Revenue Code.",
     "(7) A governmental plan as defined in Section 414(d) of the Internal Revenue Code.",
     "(8) A trust described in Section 501(c)(18) of the Internal Revenue Code.",
     "(9) Any plan, program, or arrangement described in Section 3121(v)(2)(C) of the Internal Revenue Code, or any plan, program, or arrangement that is in writing, that provides for retirement payments in recognition of prior service to be made to a retired partner, and that is in effect immediately before retirement begins, if that income is either of the following:",
     "(A) Part of a series of substantially equal periodic payments (not less frequently than annually), which may include income described in paragraphs (1) to (8), inclusive, made for either of the following:",
     "(i) The life or the life expectancy of the recipient (or the joint lives or joint life expectancies of the recipient and the designated beneficiary of the recipient).",
     "(ii) A period of not less than 10 years.",
     "(B) A payment received after termination of employment, under a plan, program, or arrangement to which that employment relates, maintained solely for the purpose of providing retirement benefits for employees in excess of the limitation imposed by Section 401(a)(17), 401(k), 401(m), 402(g), 403(b), 408(k), or 415 of the Internal Revenue Code, or any combination of those sections, or any other limitation on contributions or benefits in the Internal Revenue Code on plans to which any of those sections apply.",
     "(C) The fact that payments may be adjusted, from time to time, pursuant to this plan, program, or arrangement to limit total disbursements under a predetermined formula, or to provide cost-of-living or similar adjustments, will not cause the periodic payments provided under that plan, program, or arrangement to fail the “substantially-equal-periodic-payments” test.",
     "(10) Any retired or retainer pay of a member or former member of a uniform service computed under Section 1401 and following of Title 10 of the United States Code.",
     "(c) For purposes of this section, the term “retired partner” is an individual who is described as a partner in Section 7701(a)(2) of the Internal Revenue Code and who is retired under that individual’s partnership agreement.",
     "(d) This section shall apply only to any taxable year, or portion thereof, that the provisions of Section 114 of Title 4 of the United States Code, relating to limitation on state income taxation of certain pension income, are effective.",
     "(e) Except as otherwise provided, references to the Internal Revenue Code are subject to paragraph (1) of subdivision (a) of Section 17024.5."]
  -- CA:17953@RTC17953.200192022
  | .trustAsset =>
    ["For purposes of computing “taxable income of a nonresident or part-year resident” under paragraph (1) of subdivision (i) of Section 17041, income of estates and trusts distributed or distributable to nonresident beneficiaries is income from sources within this state only if distributed or distributable out of income of the estate or trust derived from sources within this state. For the purposes of this section, the nonresident beneficiary shall be deemed to be the owner of intangible personal property from which the income of the estate or trust is derived."]
  -- CA:17954@RTC17954.200192023
  | .allocation =>
    ["For purposes of computing “taxable income of a nonresident or part-year resident” under paragraph (1) of subdivision (i) of Section 17041, except as provided in Section 25141, gross income from sources within and without this state shall be allocated and apportioned under rules and regulations prescribed by the Franchise Tax Board."]
  -- CA:25141@RTC25141.2000862226
  | .homeBase =>
    ["(a) For purposes of this section, the following definitions shall apply:",
     "(1) “Entity” means an individual, corporation, association, partnership, limited liability company, estate, trust, or any combination thereof.",
     "(2) “Person” means an individual or corporation.",
     "(3) “Professional athletic team” means any entity which has all of the following characteristics:",
     "(A) Employs concurrently during the taxable year five or more persons, who are compensated for being participating members of an athletic team engaging in public contests.",
     "(B) Is a member of a league composed of at least five entities which are engaged in the operation of an athletic team and which are located in this and other states or in other countries.",
     "(C) Has total minimum paid attendance in the aggregate for all contests wherever played during the taxable year of 40,000 persons.",
     "(D) Has minimum gross income in the taxable year of one hundred thousand dollars ($100,000).",
     "(b) For purposes of this chapter, a team shall be considered to have its operations based in the state or country in which the team derives its territorial rights under the rules of the league of which it is a member.",
     "(c) The business income of a professional athletic team derived directly or indirectly from its operations as a professional athletic team shall be allocated to this state pursuant to the following three-factor formula:",
     "(1) Computation of the property factor under Section 25129:",
     "(A) For a team that has its operations based in this state, the average value of all real and tangible personal property, wherever located, and owned or rented and used during the taxable year, shall be deemed to have been owned or rented and used in this state during the taxable year.",
     "(B) For a team that has its operations based outside of this state, the average value of all real and tangible personal property, wherever located, and owned or rented and used during the taxable year, shall be deemed to have been owned or rented and used outside this state during the taxable year.",
     "(2) Computation of the payroll factor under Section 25132:",
     "(A) For a team that has its operations based in this state, the total compensation paid everywhere during the taxable year shall be deemed to have been paid in this state during the taxable year.",
     "(B) For a team that has its operations based outside of this state, the total compensation paid everywhere during the taxable year shall be deemed to have been paid outside this state during the taxable year.",
     "(3) Computation of the sales factor under Section 25134:",
     "(A) For a team that has its operations based in this state, the total sales everywhere during the taxable year shall be deemed to have been made in this state during the taxable year.",
     "(B) For a team that has its operations based outside of this state, the total sales everywhere during the taxable year shall be deemed to have been made outside this state during the taxable year.",
     "(d) If any team that has its operations based in this state is required to allocate or apportion a part of its business income derived directly or indirectly from its operations as a professional athletic team to another state or country by the laws, regulations, or requirements of the other state or country and pays an income or franchise tax measured by income thereon as a result of the allocation or apportionment, then all of the following shall apply:",
     "(1) The business income of the team otherwise subject to this section shall be reduced for purposes of this section by the amount of the business income which is allocated or apportioned to and taxed by the other state or country.",
     "(2) This section shall not apply to any team in the same league that has its operations based in the other state or country, and the business income of any such team derived directly or indirectly from its operations as a professional athletic team shall be allocated or apportioned to this state in a manner consistent with the method of allocation or apportionment imposed by the other state or country on the business income of the team that has its operations based in this state.",
     "(e) For purposes of the minimum tax imposed under Sections 23151 and 23151.1, an entity which operates a professional athletic team shall be treated as a corporation. The liability under Sections 23151 and 23151.1 of any corporation owning any portion or share of an entity shall be satisfied by payment of the minimum tax by that entity, if the corporation is not otherwise doing business in this state."]
  -- US:701
  | .liabilityUS =>
    ["A partnership as such shall not be subject to the income tax imposed by this chapter. Persons carrying on business as partners shall be liable for income tax only in their separate or individual capacities."]
  -- US:761
  | .definition =>
    ["For purposes of this subtitle, the term “partnership” includes a syndicate, group, pool, joint venture, or other unincorporated organization through or by means of which any business, financial operation, or venture is carried on, and which is not, within the meaning of this title, a corporation or a trust or estate. Under regulations the Secretary may, at the election of all the members of an unincorporated organization, exclude such organization from the application of all or part of this subchapter, if it is availed of—",
     "for investment purposes only and not for the active conduct of a business,",
     "for the joint production, extraction, or use of property, but not for the purpose of selling services or property produced or extracted, or",
     "by dealers in securities for a short period for the purpose of underwriting, selling, or distributing a particular issue of securities,",
     "if the income of the members of the organization may be adequately determined without the computation of partnership taxable income.",
     "For purposes of this subtitle, the term “partner” means a member of a partnership. In the case of a capital interest in a partnership in which capital is a material income-producing factor, whether a person is a partner with respect to such interest shall be determined without regard to whether such interest was derived by gift from any other person.",
     "For purposes of this subchapter, a partnership agreement includes any modifications of the partnership agreement made prior to, or at, the time prescribed by law for the filing of the partnership return for the taxable year (not including extensions) which are agreed to by all the partners, or which are adopted in such other manner as may be provided by the partnership agreement.",
     "For purposes of this subchapter, the term “liquidation of a partner’s interest” means the termination of a partner’s entire interest in a partnership by means of a distribution, or a series of distributions, to the partner by the partnership.",
     "Except as otherwise provided in regulations, for purposes of—",
     "section 708 (relating to continuation of partnership),",
     "section 743 (relating to optional adjustment to basis of partnership property), and",
     "any other provision of this subchapter specified in regulations prescribed by the Secretary,",
     "any distribution of an interest in a partnership (not otherwise treated as an exchange) shall be treated as an exchange.",
     "In the case of a qualified joint venture conducted by a husband and wife who file a joint return for the taxable year, for purposes of this title—",
     "such joint venture shall not be treated as a partnership,",
     "all items of income, gain, loss, deduction, and credit shall be divided between the spouses in accordance with their respective interests in the venture, and",
     "each spouse shall take into account such spouse’s respective share of such items as if they were attributable to a trade or business conducted by such spouse as a sole proprietor.",
     "For purposes of paragraph (1), the term “qualified joint venture” means any joint venture involving the conduct of a trade or business if—",
     "the only members of such joint venture are a husband and wife,",
     "both spouses materially participate (within the meaning of section 469(h) without regard to paragraph (5) thereof) in such trade or business, and",
     "both spouses elect the application of this subsection.",
     "For rules in the case of the sale, exchange, liquidation, or reduction of a partner’s interest, see sections 704(b) and 706(c)(2)."]
  -- US:702
  | .report =>
    ["In determining his income tax, each partner shall take into account separately his distributive share of the partnership’s—",
     "gains and losses from sales or exchanges of capital assets held for not more than 1 year,",
     "gains and losses from sales or exchanges of capital assets held for more than 1 year,",
     "gains and losses from sales or exchanges of property described in section 1231 (relating to certain property used in a trade or business and involuntary conversions),",
     "charitable contributions (as defined in section 170(c)),",
     "dividends with respect to which section 1(h)(11) or part VIII of subchapter B applies,",
     "taxes, described in section 901, paid or accrued to foreign countries and to possessions of the United States,",
     "other items of income, gain, loss, deduction, or credit, to the extent provided by regulations prescribed by the Secretary, and",
     "taxable income or loss, exclusive of items requiring separate computation under other paragraphs of this subsection.",
     "The character of any item of income, gain, loss, deduction, or credit included in a partner’s distributive share under paragraphs (1) through (7) of subsection (a) shall be determined as if such item were realized directly from the source from which realized by the partnership, or incurred in the same manner as incurred by the partnership.",
     "In any case where it is necessary to determine the gross income of a partner for purposes of this title, such amount shall include his distributive share of the gross income of the partnership.",
     "For rules relating to procedures for determining the tax treatment of partnership items see subchapter C of chapter 63 (section 6221 and following)."]
  -- US:703
  | .entityExpenses =>
    ["The taxable income of a partnership shall be computed in the same manner as in the case of an individual except that—",
     "the items described in section 702(a) shall be separately stated, and",
     "the following deductions shall not be allowed to the partnership:",
     "the deductions for personal exemptions provided in section 151,",
     "the deduction for taxes provided in section 164(a) with respect to taxes, described in section 901, paid or accrued to foreign countries and to possessions of the United States,",
     "the deduction for charitable contributions provided in section 170,",
     "the net operating loss deduction provided in section 172,",
     "the additional itemized deductions for individuals provided in part VII of subchapter B (sec. 211 and following), and",
     "the deduction for depletion under section 611 with respect to oil and gas wells.",
     "Any election affecting the computation of taxable income derived from a partnership shall be made by the partnership, except that any election under—",
     "subsection (b)(5) or (c)(3) of section 108 (relating to income from discharge of indebtedness),",
     "section 617 (relating to deduction and recapture of certain mining exploration expenditures), or",
     "section 901 (relating to taxes of foreign countries and possessions of the United States),",
     "shall be made by each partner separately."]
  -- CA:17853@RTC17853.199998749
  | .otherExpense =>
    ["Section 703(a)(2) of the Internal Revenue Code is modified to additionally provide that the deduction for taxes provided in Section 164(a) of the Internal Revenue Code with respect to taxes, described in Section 18006, paid to another state shall not be allowed to the partnership."]
  -- CA:17858@RTC17858.1992129512
  | .stateDep =>
    ["For purposes of this part and Part 11 (commencing with Section 23001), any election relating to the computation of depreciation shall be made by the partnership and each partner shall take into account his or her distributive share of the depreciation amount computed in accordance with that election."]
  -- US:704
  | .distribution =>
    ["A partner’s distributive share of income, gain, loss, deduction, or credit shall, except as otherwise provided in this chapter, be determined by the partnership agreement.",
     "A partner’s distributive share of income, gain, loss, deduction, or credit (or item thereof) shall be determined in accordance with the partner’s interest in the partnership (determined by taking into account all facts and circumstances), if—",
     "the partnership agreement does not provide as to the partner’s distributive share of income, gain, loss, deduction, or credit (or item thereof), or",
     "the allocation to a partner under the agreement of income, gain, loss, deduction, or credit (or item thereof) does not have substantial economic effect.",
     "Under regulations prescribed by the Secretary—",
     "income, gain, loss, and deduction with respect to property contributed to the partnership by a partner shall be shared among the partners so as to take account of the variation between the basis of the property to the partnership and its fair market value at the time of contribution,",
     "if any property so contributed is distributed (directly or indirectly) by the partnership (other than to the contributing partner) within 7 years of being contributed—",
     "the contributing partner shall be treated as recognizing gain or loss (as the case may be) from the sale of such property in an amount equal to the gain or loss which would have been allocated to such partner under subparagraph (A) by reason of the variation described in subparagraph (A) if the property had been sold at its fair market value at the time of the distribution,",
     "the character of such gain or loss shall be determined by reference to the character of the gain or loss which would have resulted if such property had been sold by the partnership to the distributee, and",
     "appropriate adjustments shall be made to the adjusted basis of the contributing partner’s interest in the partnership and to the adjusted basis of the property distributed to reflect any gain or loss recognized under this subparagraph, and",
     "if any property so contributed has a built-in loss—",
     "such built-in loss shall be taken into account only in determining the amount of items allocated to the contributing partner, and",
     "except as provided in regulations, in determining the amount of items allocated to other partners, the basis of the contributed property in the hands of the partnership shall be treated as being equal to its fair market value at the time of contribution.",
     "For purposes of subparagraph (C), the term “built-in loss” means the excess of the adjusted basis of the property (determined without regard to subparagraph (C)(ii)) over its fair market value at the time of contribution.",
     "Under regulations prescribed by the Secretary, if—",
     "property contributed by a partner (hereinafter referred to as the “contributing partner”) is distributed by the partnership to another partner, and",
     "other property of a like kind (within the meaning of section 1031) is distributed by the partnership to the contributing partner not later than the earlier of—",
     "the 180th day after the date of the distribution described in subparagraph (A), or",
     "the due date (determined with regard to extensions) for the contributing partner’s return of the tax imposed by this chapter for the taxable year in which the distribution described in subparagraph (A) occurs,",
     "then to the extent of the value of the property described in subparagraph (B), paragraph (1)(B) shall be applied as if the contributing partner had contributed to the partnership the property described in subparagraph (B).",
     "Under regulations prescribed by the Secretary, rules similar to the rules of paragraph (1) shall apply to contributions by a partner (using the cash receipts and disbursements method of accounting) of accounts payable and other accrued but unpaid items. Any reference in paragraph (1) or (2) to the contributing partner shall be treated as including a reference to any successor of such partner.",
     "A partner’s distributive share of partnership loss (including capital loss) shall be allowed only to the extent of the adjusted basis of such partner’s interest in the partnership at the end of the partnership year in which such loss occurred.",
     "Any excess of such loss over such basis shall be allowed as a deduction at the end of the partnership year in which such excess is repaid to the partnership.",
     "In determining the amount of any loss under paragraph (1), there shall be taken into account the partner’s distributive share of amounts described in paragraphs (4) and (6) of section 702(a).",
     "In the case of a charitable contribution of property whose fair market value exceeds its adjusted basis, subparagraph (A) shall not apply to the extent of the partner’s distributive share of such excess.",
     "In the case of any partnership interest created by gift, the distributive share of the donee under the partnership agreement shall be includible in his gross income, except to the extent that such share is determined without allowance of reasonable compensation for services rendered to the partnership by the donor, and except to the extent that the portion of such share attributable to donated capital is proportionately greater than the share of the donor attributable to the donor’s capital. The distributive share of a partner in the earnings of the partnership shall not be diminished because of absence due to military service.",
     "For purposes of this subsection, an interest purchased by one member of a family from another shall be considered to be created by gift from the seller, and the fair market value of the purchased interest shall be considered to be donated capital. The “family” of any individual shall include only his spouse, ancestors, and lineal descendants, and any trusts for the primary benefit of such persons.",
     "For rules in the case of the sale, exchange, liquidation, or reduction of a partner’s interest, see section 706(c)(2)."]
  -- US:705
  | .adjusted =>
    ["The adjusted basis of a partner’s interest in a partnership shall, except as provided in subsection (b), be the basis of such interest determined under section 722 (relating to contributions to a partnership) or section 742 (relating to transfers of partnership interests)—",
     "increased by the sum of his distributive share for the taxable year and prior taxable years of—",
     "taxable income of the partnership as determined under section 703(a),",
     "income of the partnership exempt from tax under this title, and",
     "the excess of the deductions for depletion over the basis of the property subject to depletion;",
     "decreased (but not below zero) by distributions by the partnership as provided in section 733 and by the sum of his distributive share for the taxable year and prior taxable years of—",
     "losses of the partnership, and",
     "expenditures of the partnership not deductible in computing its taxable income and not properly chargeable to capital account; and",
     "decreased (but not below zero) by the amount of the partner’s deduction for depletion for any partnership oil and gas property to the extent such deduction does not exceed the proportionate share of the adjusted basis of such property allocated to such partner under section 613A(c)(7)(D).",
     "The Secretary shall prescribe by regulations the circumstances under which the adjusted basis of a partner’s interest in a partnership may be determined by reference to his proportionate share of the adjusted basis of partnership property upon a termination of the partnership."]
  -- US:706
  | .partnerYear =>
    ["In computing the taxable income of a partner for a taxable year, the inclusions required by section 702 and section 707(c) with respect to a partnership shall be based on the income, gain, loss, deduction, or credit of the partnership for any taxable year of the partnership ending within or with the taxable year of the partner.",
     "The taxable year of a partnership shall be determined as though the partnership were a taxpayer.",
     "Except as provided in subparagraph (C), a partnership shall not have a taxable year other than—",
     "the majority interest taxable year (as defined in paragraph (4)),",
     "if there is no taxable year described in clause (i), the taxable year of all the principal partners of the partnership, or",
     "if there is no taxable year described in clause (i) or (ii), the calendar year unless the Secretary by regulations prescribes another period.",
     "A partnership may have a taxable year not described in subparagraph (B) if it establishes, to the satisfaction of the Secretary, a business purpose therefor. For purposes of this subparagraph, any deferral of income to partners shall not be treated as a business purpose.",
     "A partner may not change to a taxable year other than that of a partnership in which he is a principal partner unless he establishes, to the satisfaction of the Secretary, a business purpose therefor.",
     "For the purpose of this subsection, a principal partner is a partner having an interest of 5 percent or more in partnership profits or capital.",
     "For purposes of paragraph (1)(B)(i)—",
     "The term “majority interest taxable year” means the taxable year (if any) which, on each testing day, constituted the taxable year of 1 or more partners having (on such day) an aggregate interest in partnership profits and capital of more than 50 percent.",
     "The testing days shall be—",
     "the 1st day of the partnership taxable year (determined without regard to clause (i)), or",
     "the days during such representative period as the Secretary may prescribe.",
     "Except as provided in regulations necessary to prevent the avoidance of this section, if, by reason of paragraph (1)(B)(i), the taxable year of a partnership is changed, such partnership shall not be required to change to another taxable year for either of the 2 taxable years following the year of change.",
     "Except as provided in regulations, for purposes of determining the taxable year to which a partnership is required to change by reason of this subsection, changes in taxable years of other persons required by this subsection, section 441(i), section 584(i), section 644, or section 1378(a) shall be taken into account.",
     "Except in the case of a termination of a partnership and except as provided in paragraph (2) of this subsection, the taxable year of a partnership shall not close as the result of the death of a partner, the entry of a new partner, the liquidation of a partner’s interest in the partnership, or the sale or exchange of a partner’s interest in the partnership.",
     "The taxable year of a partnership shall close with respect to a partner whose entire interest in the partnership terminates (whether by reason of death, liquidation, or otherwise).",
     "The taxable year of a partnership shall not close (other than at the end of a partnership’s taxable year as determined under subsection (b)(1)) with respect to a partner who sells or exchanges less than his entire interest in the partnership or with respect to a partner whose interest is reduced (whether by entry of a new partner, partial liquidation of a partner’s interest, gift, or otherwise).",
     "Except as provided in paragraphs (2) and (3), if during any taxable year of the partnership there is a change in any partner’s interest in the partnership, each partner’s distributive share of any item of income, gain, loss, deduction, or credit of the partnership for such taxable year shall be determined by the use of any method prescribed by the Secretary by regulations which takes into account the varying interests of the partners in the partnership during such taxable year.",
     "If during any taxable year of the partnership there is a change in any partner’s interest in the partnership, then (except to the extent provided in regulations) each partner’s distributive share of any allocable cash basis item shall be determined—",
     "by assigning the appropriate portion of such item to each day in the period to which it is attributable, and",
     "by allocating the portion assigned to any such day among the partners in proportion to their interests in the partnership at the close of such day.",
     "For purposes of this paragraph, the term “allocable cash basis item” means any of the following items with respect to which the partnership uses the cash receipts and disbursements method of accounting:",
     "Interest.",
     "Taxes.",
     "Payments for services or for the use of property.",
     "Any other item of a kind specified in regulations prescribed by the Secretary as being an item with respect to which the application of this paragraph is appropriate to avoid significant misstatements of the income of the partners.",
     "If any portion of any allocable cash basis item is attributable to—",
     "any period before the beginning of the taxable year, such portion shall be assigned under subparagraph (A)(i) to the first day of the taxable year, or",
     "any period after the close of the taxable year, such portion shall be assigned under subparagraph (A)(i) to the last day of the taxable year.",
     "If any portion of a deductible cash basis item is assigned under subparagraph (C)(i) to the first day of any taxable year—",
     "such portion shall be allocated among persons who are partners in the partnership during the period to which such portion is attributable in accordance with their varying interests in the partnership during such period, and",
     "any amount allocated under clause (i) to a person who is not a partner in the partnership on such first day shall be capitalized by the partnership and treated in the manner provided for in section 755.",
     "If—",
     "during any taxable year of the partnership there is a change in any partner’s interest in the partnership (hereinafter in this paragraph referred to as the “upper tier partnership”), and",
     "such partnership is a partner in another partnership (hereinafter in this paragraph referred to as the “lower tier partnership”),",
     "then (except to the extent provided in regulations) each partner’s distributive share of any item of the upper tier partnership attributable to the lower tier partnership shall be determined by assigning the appropriate portion (determined by applying principles similar to the principles of subparagraphs (C) and (D) of paragraph (2)) of each such item to the appropriate days during which the upper tier partnership is a partner in the lower tier partnership and by allocating the portion assigned to any such day among the partners in proportion to their interests in the upper tier partnership at the close of such day.",
     "For purposes of this subsection, the taxable year of a partnership shall be determined without regard to subsection (c)(2)(A)."]
  -- US:708
  | .survivor =>
    ["For purposes of this subchapter, an existing partnership shall be considered as continuing if it is not terminated.",
     "For purposes of subsection (a), a partnership shall be considered as terminated only if no part of any business, financial operation, or venture of the partnership continues to be carried on by any of its partners in a partnership.",
     "In the case of the merger or consolidation of two or more partnerships, the resulting partnership shall, for purposes of this section, be considered the continuation of any merging or consolidating partnership whose members own an interest of more than 50 percent in the capital and profits of the resulting partnership.",
     "In the case of a division of a partnership into two or more partnerships, the resulting partnerships (other than any resulting partnership the members of which had an interest of 50 percent or less in the capital and profits of the prior partnership) shall, for purposes of this section, be considered a continuation of the prior partnership."]
  -- CA:17859@RTC17859.20193916
  | .transition =>
    ["(a) The amendments made by Section 13504 of the Tax Cuts and Jobs Act (Public Law 115-97) to Section 708 of the Internal Revenue Code, relating to the continuation of a partnership, shall apply, except as otherwise provided.",
     "(b) The amendments made by Section 13504 of the Tax Cuts and Jobs Act (Public Law 115-97) to Section 743(e) of the Internal Revenue Code, relating to alternative rules for electing investment partnerships, shall apply, except as otherwise provided.",
     "(c) The amendments made by Section 13504 of the Tax Cuts and Jobs Act (Public Law 115-97) to Section 168(i)(7)(B) of the Internal Revenue Code, relating to transactions covered, shall apply, except as otherwise provided.",
     "(d) (1) A partnership may elect to have subdivision (a) apply to partnership taxable years beginning after December 31, 2017, and before January 1, 2019, in which case subdivisions (b) and (c) shall also apply to the election.",
     "(2) The Franchise Tax Board shall specify the form and manner in which the election under paragraph (1) shall be made, as well as whether an amended return or any other information shall be required.",
     "(3) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any rule, procedure, or guideline established or issued by the Franchise Tax Board pursuant to paragraph (2)."]
  -- US:709
  | .startCost =>
    ["Except as provided in subsection (b), no deduction shall be allowed under this chapter to the partnership or to any partner for any amounts paid or incurred to organize a partnership or to promote the sale of (or to sell) an interest in such partnership.",
     "If a partnership elects the application of this subsection (in accordance with regulations prescribed by the Secretary) with respect to any organizational expenses—",
     "the partnership shall be allowed a deduction for the taxable year in which the partnership begins business in an amount equal to the lesser of—",
     "the amount of organizational expenses with respect to the partnership, or",
     "$5,000, reduced (but not below zero) by the amount by which such organizational expenses exceed $50,000, and",
     "the remainder of such organizational expenses shall be allowed as a deduction ratably over the 180-month period beginning with the month in which the partnership begins business.",
     "In any case in which a partnership is liquidated before the end of the period to which paragraph (1)(B) applies, any deferred expenses attributable to the partnership which were not allowed as a deduction by reason of this section may be deducted to the extent allowable under section 165.",
     "The organizational expenses to which paragraph (1) applies, are expenditures which—",
     "are incident to the creation of the partnership;",
     "are chargeable to capital account; and",
     "are of a character which, if expended incident to the creation of a partnership having an ascertainable life, would be amortized over such life."]
  -- CA:17935@RTC17935.202089
  | .formerLP =>
    ["(a) Except as provided in subdivision (f), for each taxable year beginning on or after January 1, 1997, every limited partnership doing business in this state (as defined by Section 23101) and required to file a return under Section 18633 shall pay annually to this state a tax for the privilege of doing business in this state in an amount equal to the applicable amount specified in Section 23153.",
     "(b) (1) In addition to any limited partnership that is doing business in this state and therefore is subject to the tax imposed by subdivision (a), for each taxable year beginning on or after January 1, 1997, every limited partnership that has executed, acknowledged, and filed a certificate of limited partnership with the Secretary of State pursuant to Section 15621 or 15902.01 of the Corporations Code, and every foreign limited partnership that has registered with the Secretary of State pursuant to Section 15692 or 15909.01 of the Corporations Code, shall pay annually the tax prescribed in subdivision (a). The tax shall be paid for each taxable year, or part thereof, until a certificate of cancellation is filed on behalf of the limited partnership with the office of the Secretary of State pursuant to Section 15623, 15696, 15902.03, or 15909.07 of the Corporations Code.",
     "(2) If a taxpayer files a return with the Franchise Tax Board that is designated its final return, that board shall notify the taxpayer that the tax imposed by this chapter is due annually until a certificate of cancellation is filed with the Secretary of State pursuant to Section 15623, 15696, 15902.03, or 15909.07 of the Corporations Code.",
     "(c) The tax imposed by this chapter shall be due and payable on the date the return is required to be filed under former Section 18432 or 18633.",
     "(d) For purposes of this section, “limited partnership” means any partnership formed by two or more persons under the laws of this state or any other jurisdiction and having one or more general partners and one or more limited partners.",
     "(e) Notwithstanding subdivision (b), any limited partnership that ceased doing business prior to January 1, 1997, filed a final return with the Franchise Tax Board for a taxable year ending before January 1, 1997, and filed a certificate of dissolution with the Secretary of State pursuant to Section 15623 of the Corporations Code prior to January 1, 1997, shall not be subject to the tax imposed by this chapter for any period following the date the certificate of dissolution was filed with the Secretary of State, but only if the limited partnership files a certificate of cancellation with the Secretary of State pursuant to Section 15623 of the Corporations Code. In the case where a notice of proposed deficiency assessment of tax or a notice of tax due (whichever is applicable) is mailed after January 1, 2001, the first sentence of this subdivision shall not apply unless the certificate of cancellation is filed with the Secretary of State not later than 60 days after the date of the mailing of the notice.",
     "(f) (1) Every limited partnership doing business in this state as described in subdivision (a) that files a certificate of limited partnership or registers with the Secretary of the State pursuant to subdivision (b) on or after January 1, 2021, and before January 1, 2024, shall not be subject to the tax imposed under this section for its first taxable year.",
     "(2) This subdivision shall become operative only for a taxable year in which any budget measure appropriates one dollar ($1) or more to the Franchise Tax Board for the costs associated with administration of this subdivision."]
  -- CA:17941@RTC17941.2020810
  | .formerLLC =>
    ["(a) Except as provided in subdivision (g), for each taxable year beginning on or after January 1, 1997, a limited liability company doing business in this state (as defined in Section 23101) shall pay annually to this state a tax for the privilege of doing business in this state in an amount equal to the applicable amount specified in subdivision (d) of Section 23153 for the taxable year.",
     "(b) (1) In addition to any limited liability company that is doing business in this state and is therefore subject to the tax imposed by subdivision (a), for each taxable year beginning on or after January 1, 1997, a limited liability company shall pay annually the tax prescribed in subdivision (a) if articles of organization have been accepted, or a certificate of registration has been issued, by the office of the Secretary of State. The tax shall be paid for each taxable year, or part thereof, until a certificate of cancellation of registration or of articles of organization is filed on behalf of the limited liability company with the office of the Secretary of State.",
     "(2) If a taxpayer files a return with the Franchise Tax Board that is designated as its final return, the Franchise Tax Board shall notify the taxpayer that the annual tax shall continue to be due annually until a certificate of dissolution is filed with the Secretary of State pursuant to Section 17707.08 of the Corporations Code or a certificate of cancellation is filed with the Secretary of State pursuant to Section 17708.06 of the Corporations Code.",
     "(c) The tax assessed under this section shall be due and payable on or before the 15th day of the fourth month of the taxable year.",
     "(d) For purposes of this section, “limited liability company” means an organization, other than a limited liability company that is exempt from the tax and fees imposed under this chapter pursuant to Section 23701h or Section 23701x, that is formed by one or more persons under the law of this state, any other country, or any other state, as a “limited liability company” and that is not taxable as a corporation for California tax purposes.",
     "(e) Notwithstanding anything in this section to the contrary, if the office of the Secretary of State files a certificate of cancellation pursuant to Section 17707.02 of the Corporations Code for any limited liability company, then paragraph (1) of subdivision (f) of Section 23153 shall apply to that limited liability company as if the limited liability company were properly treated as a corporation for that limited purpose only, and paragraph (2) of subdivision (f) of Section 23153 shall not apply. Nothing in this subdivision entitles a limited liability company to receive a reimbursement for any annual taxes or fees already paid.",
     "(f) (1) Notwithstanding any provision of this section to the contrary, for taxable years beginning on or after January 1, 2020, a limited liability company that is a small business solely owned by a deployed member of the United States Armed Forces shall not be subject to the tax imposed under this section for any taxable year the owner is deployed and the limited liability company operates at a loss or ceases operation.",
     "(2) The Franchise Tax Board may promulgate regulations as necessary or appropriate to carry out the purposes of this subdivision, including a definition for “ceases operation.”",
     "(3) For the purposes of this subdivision, all of the following definitions apply:",
     "(A) “Deployed” means being called to active duty or active service during a period when a Presidential Executive order specifies that the United States is engaged in combat or homeland defense. “Deployed” does not include either of the following:",
     "(i) Temporary duty for the sole purpose of training or processing.",
     "(ii) A permanent change of station.",
     "(B) “Operates at a loss” means a limited liability company’s expenses exceed its receipts.",
     "(C) “Small business” means a limited liability company with total income from all sources derived from, or attributable to, the state of two hundred fifty thousand dollars ($250,000) or less.",
     "(4) This subdivision shall become inoperative for taxable years beginning on or after January 1, 2030.",
     "(g) (1) Every limited liability company doing business in this state as described in subdivision (a) that organizes or registers with the Secretary of the State pursuant to subdivision (b) on or after January 1, 2021, and before January 1, 2024, shall not be subject to the tax imposed under this section for its first taxable year.",
     "(2) This subdivision shall become operative only for a taxable year in which any budget measure appropriates one dollar ($1) or more to the Franchise Tax Board for the costs associated with administration of this subdivision."]
  -- CA:17948@RTC17948.2020811
  | .formerLLP =>
    ["(a) Except as provided in subdivision (e), for each taxable year beginning on or after January 1, 1997, every limited liability partnership doing business in this state (as defined in Section 23101) and required to file a return under Section 18633 shall pay annually to the Franchise Tax Board a tax for the privilege of doing business in this state in an amount equal to the applicable amount specified in paragraph (1) of subdivision (d) of Section 23153 for the taxable year.",
     "(b) In addition to any limited liability partnership that is doing business in this state and therefore is subject to the tax imposed by subdivision (a), for each taxable year beginning on or after January 1, 1997, every registered limited liability partnership that has registered with the Secretary of State pursuant to Section 16953 of the Corporations Code and every foreign limited liability partnership that has registered with the Secretary of State pursuant to Section 16959 of the Corporations Code shall pay annually the tax prescribed in subdivision (a). The tax shall be paid for each taxable year, or part thereof, until any of the following occurs:",
     "(1) A notice of cessation is filed with the Secretary of State pursuant to subdivision (b) of Section 16954 or 16960 of the Corporations Code.",
     "(2) A foreign limited liability partnership withdraws its registration pursuant to subdivision (a) of Section 16960 of the Corporations Code.",
     "(3) The registered limited liability partnership or foreign limited liability partnership has been dissolved and finally wound up.",
     "(c) The tax assessed under this section shall be due and payable on the date the return is required to be filed under Section 18633.",
     "(d) If a taxpayer files a return with the Franchise Tax Board that is designated as its final return, the Franchise Tax Board shall notify the taxpayer that the annual tax shall continue to be due annually until a certificate of cancellation is filed with the Secretary of State pursuant to Section 16954 or 16960 of the Corporations Code.",
     "(e) (1) Every limited liability partnership doing business in this state as described in subdivision (a) that registers with the Secretary of the State pursuant to subdivision (b) on or after January 1, 2021, and before January 1, 2024, shall not be subject to the tax imposed under this section for its first taxable year.",
     "(2) This subdivision shall become operative only for a taxable year in which any budget measure appropriates one dollar ($1) or more to the Franchise Tax Board for the costs associated with administration of this subdivision."]
  -- CA:19900@RTC19900.2022314
  | .formerOwners =>
    ["(a) (1) For taxable years beginning on or after January 1, 2021, and before January 1, 2026, a qualified entity doing business in this state, as defined in Section 23101, and that is required to file a return under Section 18633, 18633.5, or subdivision (a) of Section 18601, may elect to annually pay an elective tax according to or measured by its qualified net income, defined in paragraph (2), computed at the rate of 9.3 percent for the taxable year for which the election is made.",
     "(2) For purposes of this section, the “qualified net income” of a qualified entity means the sum of the pro rata share or distributive share of income, and any guaranteed payments, as described by Section 707(c) of the Internal Revenue Code, relating to guaranteed payments, subject to tax under Part 10 (commencing with Section 17001) for the taxable year of each qualified taxpayer, as defined in Section 17052.10.",
     "(b) (1) The elective tax authorized by this part shall be in addition to, and not in place of, any other tax or fee required to be paid under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001).",
     "(2) The elective tax described in this part shall be assessed and collected under Part 10.2 (commencing with Section 18401).",
     "(3) Unless the context otherwise requires, the definitions set forth in this part and those in Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), or Part 11 (commencing with Section 23001) shall apply.",
     "(c) (1) The qualified entity may include in its qualified net income the pro rata share or distributive share of the income of any of its partners, shareholders, or members upon their consent. A partner, shareholder, or member that does not consent does not prevent the qualified entity from making an election to pay the elective tax.",
     "(2) All partners, shareholders, and members of the qualified entity shall be bound by the election made under this part for the taxable year.",
     "(d) The election shall be irrevocable and shall be made on an original, timely filed return required under Part 10.2 (commencing with Section 18401) for the taxable year of the election in the form and manner as prescribed by the Franchise Tax Board.",
     "(e) The amendments made to this section by the act adding this subdivision shall apply for taxable years beginning on or after January 1, 2021, and before January 1, 2026."]
  -- CA:17052.10@RTC17052.10.20227051
  | .formerCredit =>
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
     "(d) (1) Any disallowance of a credit under this section due to any of the following conditions shall be treated as a mathematical error appearing on the return:",
     "(A) Timely payment was not made under subdivision (b) of Section 19904.",
     "(B) Payments made for the taxable year exceed the elective tax computed under Part 10.4 (commencing with Section 19900).",
     "(C) No election was made or allowed under Part 10.4 (commencing with Section 19900).",
     "(2) Any amount of tax resulting from such disallowance may be assessed by the Franchise Tax Board in the same manner as provided by Section 19051.",
     "(e) (1) For each taxable year the credit is allowed, for purposes of Sections 18001 and 18002, “‘net tax’ (as defined by Section 17039) payable under this part” shall be increased by the amount of credit under this section that reduced the “net tax,” as defined in Section 17039, in that taxable year.",
     "(2) This subdivision shall apply for taxable years beginning on or after January 1, 2022, and before January 1, 2026.",
     "(3) Section 41 shall not apply to the expansion of existing tax expenditures resulting from application of this subdivision.",
     "(f) (1) The Franchise Tax Board may adopt regulations that are necessary or appropriate to implement this section.",
     "(2) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any regulation, rule, guideline, or procedure prescribed by the Franchise Tax Board pursuant to this section.",
     "(g) For the purposes of complying with Section 41, the Legislature finds and declares that the goal of this tax credit is to provide tax relief to small businesses facing unprecedented economic hurdles due to COVID-19.",
     "(h) The amendments made to this section by Chapter 3 of the Statutes of 2022 shall apply for taxable years beginning on or after January 1, 2021, and before January 1, 2026.",
     "(i) This section shall remain in effect only until December 1, 2026, and as of that date is repealed."]
end TaxLaw.MembersLaw
