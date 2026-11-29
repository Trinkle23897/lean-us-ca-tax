import TaxLaw.DirectorCertification
namespace TaxLaw.DamageLaw
open Lean
-- Compare complete normalized bodies. Only the listed questions have semantics here.
inductive Code where
  | wagerCA
  | committees
  | committeesCA
  | charter
  | thrift
  | charge
  | banks
  | financialCA
  | reserves
  | priorLoans
  | holder
  | debentures
  | subscribers
  | losses
  | exceptCA
  | loansPI
  | loansCo
  | governorPI
  | governorCo
  | eventsPI
  | eventsCo
  | humboldtPI
  | humboldtCo
  | imperialPI
  | imperialCo
  | wildfiresPI
  | wildfiresCo
  | wavePI
  | waveCo
  | gasPI
  | gasCo
  | stormPI
  | stormCo
  | windPI
  | windCo
  | borderPI
  | borderCo
  | rebuild
  | canyon
  | la
  | alternative
  | destroyed
  | mobile
  | deferrals
  | regular
  | extra
  | objectives
  | flood
  | second
  | normalCash
  | supplementCash
  | forwarded
  | returnCash
  | audit
  | finance
  | p195d101
  | p195d102
  | p195d103
  | p195d104
  | p195d105
  | p195d106
  | p195d107
  | p195d108
  | p195d109
  | p195d110
  | p195d111
  | p195d112
  | p195d116
  | p195d117
  | p195d118
  | p195d120
  | p195d121
  | p195d122
  | p195d123
  | p195d124
  | p195d125
  | p195d128
  | p195d129
  | p195d130
  | p195d131
  | p195d132
  | p195d133
  | p195d134
  | p195d135
  | p195d136
  | p195d137
  | p195d138
  | p195d139
  | p195d140
  | p195d141
  | p195d142
  | p195d143
  | p195d144
  | p195d145
  | p195d164
  | p195d165
  | p195d166
  | p195d167
  | p195d168
  | p195d169
  | p195d170
  | p195d171
  | p195d172
  | p195d176
  | p195d177
  | p195d178
  | p195d2
  | p195d3
  | p195d4
  | p195d5
  | p195d6
  | p195d7
  | p195d71
  | p195d72
  | p195d73
  | p195d77
  | p195d78
  | p195d79
  | p195d80
  | p195d81
  | p195d82
  | p195d83
  | p195d84
  | p195d85
  | p195d86
  | p195d87
  | p195d88
  | p195d89
  | p195d90
  | p195d91
  | p195d92
  | p195d93
  | p195d94
  | p195d95
  | p195d96
  | p195d97
  | p195d98
  | p195d99
  | p195d100
  | p196d1
  | p196d2
  | p196d3
  | p196d4
  | p196d5
  | p196d6
  | p196d61
  | p196d62
  | p196d63
  | p196d65
  | p196d66
  | p196d67
  | p196d7
  | p196d8
  | p196d9
  | p196d91
  | p196d92
  | p196d9333
  | p196d9343
  | p196d9353
  | p196d94
  | p196d95
  | p196d96
  | p196d97
  | p196d98
  | p196d99
  | beforeWagers
  | stateWagers
  deriving DecidableEq,Repr,ToJson,FromJson
def Code.words : Code → List String
  -- CA:17204.2@RTC17204.2.202523131
  | .wagerCA =>
    ["The amendments made by Section 11050 of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) to Section 165(d) of the Internal Revenue Code, relating to wagering losses, shall not apply."]
  -- US:271
  | .committees =>
    ["In the case of a taxpayer (other than a bank as defined in section 581) no deduction shall be allowed under section 166 (relating to bad debts) or under section 165(g) (relating to worthlessness of securities) by reason of the worthlessness of any debt owed by a political party.",
     "For purposes of subsection (a), the term “political party” means—",
     "a political party;",
     "a national, State, or local committee of a political party; or",
     "a committee, association, or organization which accepts contributions or makes expenditures for the purpose of influencing or attempting to influence the election of presidential or vice-presidential electors or of any individual whose name is presented for election to any Federal, State, or local elective public office, whether or not such individual is elected.",
     "For purposes of paragraph (1)(C), the term “contributions” includes a gift, subscription, loan, advance, or deposit, of money, or anything of value, and includes a contract, promise, or agreement to make a contribution, whether or not legally enforceable.",
     "For purposes of paragraph (1)(C), the term “expenditures” includes a payment, distribution, loan, advance, deposit, or gift, of money, or anything of value, and includes a contract, promise, or agreement to make an expenditure, whether or not legally enforceable.",
     "In the case of a taxpayer who uses an accrual method of accounting, subsection (a) shall not apply to a debt which accrued as a receivable on a bona fide sale of goods or services in the ordinary course of the taxpayer’s trade or business if—",
     "for the taxable year in which such receivable accrued, more than 30 percent of all receivables which accrued in the ordinary course of the trades and businesses of the taxpayer were due from political parties, and",
     "the taxpayer made substantial continuing efforts to collect on the debt."]
  -- CA:24434@RTC24434.2000862166
  | .committeesCA =>
    ["(a) In the case of a taxpayer (other than a bank as defined in Section 23039) no deduction shall be allowed under Section 24347 or 24348 by reason of the worthlessness of any debt owed by a political party.",
     "(b) (1) For purposes of subdivision (a), the term “political party” means any of the following:",
     "(A) A political party.",
     "(B) A national, state, or local committee of a political party.",
     "(C) A committee, association, or organization which accepts contributions or makes expenditures for the purpose of influencing or attempting to influence the election of presidential or vice presidential electors or of any individual whose name is presented for election to any federal, state, or local elective public office, whether or not such individual is elected.",
     "(2) For purposes of paragraph (1)(C), the term “contributions” includes a gift, subscription, loan, advance, or deposit, of money, or anything of value, and includes a contract, promise, or agreement to make a contribution, whether or not legally enforceable.",
     "(3) For purposes of paragraph (1)(C), the term “expenditures” includes a payment, distribution, loan, advance, deposit, or gift, of money, or anything of value, and includes a contract, promise, or agreement to make an expenditure, whether or not legally enforceable.",
     "(c) In the case of a taxpayer who uses an accrual method of accounting, subdivision (a) shall not apply to a debt which accrued as a receivable on a bona fide sale of goods or services in the ordinary course of a taxpayer’s trade or business if both of the following apply:",
     "(1) For the taxable year in which the receivable accrued, more than 30 percent of all receivables which accrued in the ordinary course of the trades or businesses of the taxpayer were due from political parties.",
     "(2) The taxpayer made substantial continuing efforts to collect on the debt."]
  -- US:581
  | .charter =>
    ["For purposes of sections 582 and 584, the term “bank” means a bank or trust company incorporated and doing business under the laws of the United States (including laws relating to the District of Columbia) or of any State, a substantial part of the business of which consists of receiving deposits and making loans and discounts, or of exercising fiduciary powers similar to those permitted to national banks under authority of the Comptroller of the Currency, and which is subject by law to supervision and examination by State or Federal authority having supervision over banking institutions. Such term also means a domestic building and loan association."]
  -- US:591
  | .thrift =>
    ["In the case of mutual savings banks, cooperative banks, domestic building and loan associations, and other savings institutions chartered and supervised as savings and loan or similar associations under Federal or State law, there shall be allowed as deductions in computing taxable income amounts paid to, or credited to the accounts of, depositors or holders of accounts as dividends or interest on their deposits or withdrawable accounts, if such amounts paid or credited are withdrawable on demand subject only to customary notice of intention to withdraw.",
     "For purposes of this part, the term “mutual savings bank” includes any bank—",
     "which has capital stock represented by shares, and",
     "which is subject to, and operates under, Federal or State laws relating to mutual savings bank."]
  -- US:166
  | .charge =>
    ["There shall be allowed as a deduction any debt which becomes worthless within the taxable year.",
     "When satisfied that a debt is recoverable only in part, the Secretary may allow such debt, in an amount not in excess of the part charged off within the taxable year, as a deduction.",
     "For purposes of subsection (a), the basis for determining the amount of the deduction for any bad debt shall be the adjusted basis provided in section 1011 for determining the loss from the sale or other disposition of property.",
     "",
     "In the case of a taxpayer other than a corporation—",
     "subsection (a) shall not apply to any nonbusiness debt; and",
     "where any nonbusiness debt becomes worthless within the taxable year, the loss resulting therefrom shall be considered a loss from the sale or exchange, during the taxable year, of a capital asset held for not more than 1 year.",
     "For purposes of paragraph (1), the term “nonbusiness debt” means a debt other than—",
     "a debt created or acquired (as the case may be) in connection with a trade or business of the taxpayer; or",
     "a debt the loss from the worthlessness of which is incurred in the taxpayer’s trade or business.",
     "This section shall not apply to a debt which is evidenced by a security as defined in section 165(g)(2)(C).",
     "For disallowance of deduction for worthlessness of debts owed by political parties and similar organizations, see section 271.",
     "For special rule for banks with respect to worthless securities, see section 582."]
  -- US:582
  | .banks =>
    ["Notwithstanding sections 165(g)(1) and 166(e), subsections (a) and (b) of section 166 (relating to allowance of deduction for bad debts) shall apply in the case of a bank to a debt which is evidenced by a security as defined in section 165(g)(2)(C).",
     "For purposes of section 165(g)(1), where the taxpayer is a bank and owns directly at least 80 percent of each class of stock of another bank, stock in such other bank shall not be treated as a capital asset.",
     "For purposes of this subtitle, in the case of a financial institution referred to in paragraph (2), the sale or exchange of a bond, debenture, note, or certificate or other evidence of indebtedness shall not be considered a sale or exchange of a capital asset. For purposes of the preceding sentence, any regular or residual interest in a REMIC shall be treated as an evidence of indebtedness.",
     "For purposes of paragraph (1), the financial institutions referred to in this paragraph are—",
     "any bank (and any corporation which would be a bank except for the fact it is a foreign corporation),",
     "any financial institution referred to in section 591,",
     "any small business investment company operating under the Small Business Investment Act of 1958, and",
     "any business development corporation.",
     "For purposes of subparagraph (A), the term “business development corporation” means a corporation which was created by or pursuant to an act of a State legislature for purposes of promoting, maintaining, and assisting the economy and industry within such State on a regional or statewide basis by making loans to be used in trades and businesses which would generally not be made by banks within such region or State in the ordinary course of their business (except on the basis of a partial participation), and which is operated primarily for such purposes.",
     "In the case of a foreign corporation referred to in subparagraph (A)(i), paragraph (1) shall only apply to gains and losses which are effectively connected with the conduct of a banking business in the United States."]
  -- CA:24347@RTC24347.2000862130
  | .financialCA =>
    ["For taxable years beginning on or after January 1, 1990, all of the following shall apply:",
     "(a) Section 165 of the Internal Revenue Code, relating to losses.",
     "(b) Section 166 of the Internal Revenue Code, relating to bad debts, except that the deduction of a savings and loan association, bank or financial corporation shall be determined under Section 24348.",
     "(c) (1) Section 582 of the Internal Revenue Code, relating to bad debts, losses, and gains with respect to securities held by financial institutions.",
     "(2) Section 582(c)(2)(C) of the Internal Revenue Code, relating to limitations on foreign banks, but only to foreign corporations that have in effect for the taxable year a water’s edge election under Section 25110."]
  -- US:585
  | .reserves =>
    ["Except as provided in subsection (c), a bank shall be allowed a deduction for a reasonable addition to a reserve for bad debts. Such deduction shall be in lieu of any deduction under section 166(a).",
     "For purposes of this section—",
     "The term “bank” means any bank (as defined in section 581).",
     "The term “bank” also includes any corporation to which subparagraph (A) would apply except for the fact that it is a foreign corporation. In the case of any such foreign corporation, this section shall apply only with respect to loans outstanding the interest on which is effectively connected with the conduct of a banking business within the United States.",
     "For purposes of subsection (a), the reasonable addition to the reserve for bad debts of any financial institution to which this section applies shall be an amount determined by the taxpayer which shall not exceed the addition to the reserve for losses on loans determined under the experience method as provided in paragraph (2).",
     "The amount determined under this paragraph for a taxable year shall be the amount necessary to increase the balance of the reserve for losses on loans (at the close of the taxable year) to the greater of—",
     "the amount which bears the same ratio to loans outstanding at the close of the taxable year as (i) the total bad debts sustained during the taxable year and the 5 preceding taxable years (or, with the approval of the Secretary, a shorter period), adjusted for recoveries of bad debts during such period, bears to (ii) the sum of the loans outstanding at the close of such 6 or fewer taxable years, or",
     "the lower of—",
     "the balance of the reserve at the close of the base year, or",
     "if the amount of loans outstanding at the close of the taxable year is less than the amount of loans outstanding at the close of the base year, the amount which bears the same ratio to loans outstanding at the close of the taxable year as the balance of the reserve at the close of the base year bears to the amount of loans outstanding at the close of the base year.",
     "For purposes of this paragraph, the base year shall be the last taxable year before the most recent adoption of the experience method, except that for taxable years beginning after 1987 the base year shall be the last taxable year beginning before 1988.",
     "The Secretary shall define the term loan and prescribe such regulations as may be necessary to carry out the purposes of this section.",
     "In the case of a large bank, this section shall not apply (and no deduction shall be allowed under any other provision of this subtitle for any addition to a reserve for bad debts).",
     "For purposes of this subsection, a bank is a large bank if, for the taxable year (or for any preceding taxable year beginning after December 31, 1986 )—",
     "the average adjusted bases of all assets of such bank exceeded $500,000,000, or",
     "such bank was a member of a parent-subsidiary controlled group and the average adjusted bases of all assets of such group exceeded $500,000,000.",
     "Except as provided in paragraph (4), in the case of any bank which for its last taxable year before the disqualification year maintained a reserve for bad debts—",
     "the provisions of this subsection shall be treated as a change in the method of accounting of such bank for the disqualification year,",
     "such change shall be treated as having been made with the consent of the Secretary, and",
     "the net amount of adjustments required by section 481(a) to be taken into account by the taxpayer shall be taken into account in each of the 4 taxable years beginning with the disqualification year with—",
     "the amount taken into account for the 1st of such taxable years being the greater of 10 percent of such net amount or such higher percentage of such net amount as the taxpayer may elect, and",
     "the amount taken into account in each of the 3 succeeding taxable years being equal to the applicable fraction (determined in accordance with the following table for the taxable year involved) of the portion of such net amount not taken into account under subclause (I). The applicable If the case of the— fraction is— 1st succeeding year 2 ⁄ 9 2nd succeeding year ⅓ 3rd succeeding year 4 ⁄ 9 .",
     "In the case of a bank which is a financially troubled bank for any taxable year—",
     "no adjustment shall be taken into account under subparagraph (A) for such taxable year, and",
     "such taxable year shall be disregarded in determining whether any other taxable year is a taxable year for which an adjustment is required to be taken into account under subparagraph (A) or the amount of such adjustment.",
     "Clause (i) shall not apply to the 1st taxable year referred to in subparagraph (A)(iii)(I) if the taxpayer elects a higher percentage in accordance with such subparagraph.",
     "For purposes of clause (i), the term “financially troubled bank” means any bank if, for the taxable year, the nonperforming loan percentage of such bank exceeds 75 percent.",
     "For purposes of clause (iii), the term “nonperforming loan percentage” means the percentage determined by dividing—",
     "the sum of the outstanding balances of nonperforming loans of the bank as of the close of each quarter of the taxable year, by",
     "the sum of the amounts of equity of the bank as of the close of each such quarter.",
     "In the case of a bank which is a member of a parent-subsidiary controlled group for the taxable year, the preceding sentence shall be applied with respect to such group.",
     "For purposes of this subparagraph—",
     "The term “nonperforming loan” means any loan which is considered to be nonperforming by the primary Federal regulatory agency with respect to the bank.",
     "The term “equity” means the equity of the bank as determined for Federal regulatory purposes.",
     "For purposes of applying section 6655(e)(2)(A)(i) with respect to any installment, the determination under subparagraph (B) of whether an adjustment is required to be taken into account under subparagraph (A) shall be made as of the last day prescribed for payment of such installment.",
     "If a bank makes an election under this paragraph for the disqualification year—",
     "the provisions of this subsection shall not be treated as a change in the method of accounting of the taxpayer for purposes of section 481,",
     "the taxpayer shall continue to maintain its reserve for loans held by the bank as of the 1st day of the disqualification year and charge against such reserve any losses resulting from loans held by the bank as of such 1st day, and",
     "no deduction shall be allowed under this section (or any other provision of this subtitle) for any addition to such reserve for the disqualification year or any subsequent taxable year.",
     "If the amount of the reserve referred to in subparagraph (B) as of the close of any taxable year exceeds the outstanding balance (as of such time) of the loans referred to in subparagraph (B), such excess shall be included in gross income for such taxable year.",
     "For purposes of this subsection—",
     "The term “parent-subsidiary controlled group” means any controlled group of corporations described in section 1563(a)(1). In determining the average adjusted bases of assets held by such a group, interests held by one member of such group in another member of such group shall be disregarded.",
     "The term “disqualification year” means, with respect to any bank, the 1st taxable year beginning after December 31, 1986 , for which such bank was a large bank if such bank maintained a reserve for bad debts for the preceding taxable year.",
     "In the case of a parent-subsidiary controlled group, any election under this section shall be made separately by each member of such group."]
  -- CA:24348@RTC24348.20024889
  | .priorLoans =>
    ["(a) There shall be allowed as a deduction either of the following:",
     "(1) Debts which become worthless within the taxable year in an amount not in excess of the part charged off within that taxable year.",
     "(2) In the case of a bank (as defined in Section 581 of the Internal Revenue Code), in lieu of any deduction under paragraph (1), in the discretion of the Franchise Tax Board, a reasonable addition to a reserve for bad debts determined in accordance with Section 585 of the Internal Revenue Code, relating to reserves for losses on loans of banks, except as otherwise provided.",
     "(b) When satisfied that a debt is recoverable in part only, the Franchise Tax Board may allow that debt, in an amount not in excess of the part charged off within the taxable year, as a deduction; provided, however, that if a portion of a debt is claimed and allowed as a deduction in any year, no deduction shall be allowed in any subsequent year for any portion of the debt which in any prior year was charged off, regardless of whether claimed as a deduction in that prior year.",
     "(c) (1) The amendments to this section made by the act adding this subdivision shall apply only to taxable years beginning on or after January 1, 2002.",
     "(2) In the case of any bank, savings and loan association, or financial corporation (whether a taxpayer or a member of a combined reporting group) that maintained a reserve for bad debts for the last taxable year beginning before January 1, 2002, and that is required by the amendments to this section made by the act adding this subdivision to change its method of computing reserves for bad debts, all of the following shall apply:",
     "(A) That change shall be treated as a change in a method of accounting.",
     "(B) That change shall be treated as initiated by the bank, savings and loan association, or financial corporation (whether a taxpayer or a member of a combined reporting group).",
     "(C) That change shall be treated as made with the consent of the Franchise Tax Board.",
     "(D) The net amount of adjustments required by Article 6 (commencing with Section 24721) of Chapter 13 to be taken into account by the bank, savings and loan association, or financial corporation (whether a taxpayer or a member of a combined reporting group):",
     "(i) Shall be determined by taking into account only 50 percent of the “applicable excess reserves” (as defined in subdivision (d)), and",
     "(ii) As so determined, shall be taken into account on the last day of the first taxable year beginning on or after January 1, 2002.",
     "(iii) The amount of “applicable excess reserves” in excess of the amount taken into account under clause (i) of this subparagraph shall be reduced to zero and shall not be taken into account for purposes of this part.",
     "(d) (1) In the case of a large bank (as defined in Section 585(c)(2) of the Internal Revenue Code), or a financial corporation that is not allowed to use the reserve for bad debts under Section 585 of the Internal Revenue Code, the term “applicable excess reserves” means the balance of the reserves described in former subparagraph (B) of paragraph (1) of subdivision (a) (prior to the amendments made by the act adding this subdivision) as of the close of the last taxable year beginning before January 1, 2002.",
     "(2) In all other cases, the term “applicable excess reserves” shall be zero and shall not be taken into account for purposes of this part.",
     "(e) The amount of “applicable excess reserves” not taken into account pursuant to clause (iii) of subparagraph (D) of paragraph (2) of subdivision (c) or paragraph (2) of subdivision (d) shall not affect the amount of the allowable deduction under paragraph (1) of subdivision (a)."]
  -- US:1242
  | .holder =>
    ["If—",
     "a loss is on stock in a small business investment company operating under the Small Business Investment Act of 1958, and",
     "such loss would (but for this section) be a loss from the sale or exchange of a capital asset,",
     "then such loss shall be treated as an ordinary loss. For purposes of section 172 (relating to the net operating loss deduction) any amount of loss treated by reason of this section as an ordinary loss shall be treated as attributable to a trade or business of the taxpayer."]
  -- US:1243
  | .debentures =>
    ["In the case of a small business investment company operating under the Small Business Investment Act of 1958, if—",
     "a loss is on stock received pursuant to the conversion privilege of convertible debentures acquired pursuant to section 304 of the Small Business Investment Act of 1958, and",
     "such loss would (but for this section) be a loss from the sale or exchange of a capital asset,",
     "then such loss shall be treated as an ordinary loss."]
  -- US:1244
  | .subscribers =>
    ["In the case of an individual, a loss on section 1244 stock issued to such individual or to a partnership which would (but for this section) be treated as a loss from the sale or exchange of a capital asset shall, to the extent provided in this section, be treated as an ordinary loss.",
     "For any taxable year the aggregate amount treated by the taxpayer by reason of this section as an ordinary loss shall not exceed—",
     "$50,000, or",
     "$100,000, in the case of a husband and wife filing a joint return for such year under section 6013.",
     "For purposes of this section, the term “section 1244 stock” means stock in a domestic corporation if—",
     "at the time such stock is issued, such corporation was a small business corporation,",
     "such stock was issued by such corporation for money or other property (other than stock and securities), and",
     "such corporation, during the period of its 5 most recent taxable years ending before the date the loss on such stock was sustained, derived more than 50 percent of its aggregate gross receipts from sources other than royalties, rents, dividends, interests, annuities, and sales or exchanges of stocks or securities.",
     "For purposes of paragraph (1)(C), if the corporation has not been in existence for 5 taxable years ending before the date the loss on the stock was sustained, there shall be substituted for such 5-year period—",
     "the period of the corporation’s taxable years ending before such date, or",
     "if the corporation has not been in existence for 1 taxable year ending before such date, the period such corporation has been in existence before such date.",
     "For purposes of paragraph (1)(C), gross receipts from the sales or exchanges of stock or securities shall be taken into account only to the extent of gains therefrom.",
     "Paragraph (1)(C) shall not apply with respect to any corporation if, for the period taken into account for purposes of paragraph (1)(C), the amount of the deductions allowed by this chapter (other than by sections 172, 243, and 245) exceeds the amount of gross income.",
     "For purposes of this section, a corporation shall be treated as a small business corporation if the aggregate amount of money and other property received by the corporation for stock, as a contribution to capital, and as paid-in surplus, does not exceed $1,000,000. The determination under the preceding sentence shall be made as of the time of the issuance of the stock in question but shall include amounts received for such stock and for all stock theretofore issued.",
     "For purposes of subparagraph (A), the amount taken into account with respect to any property other than money shall be the amount equal to the adjusted basis to the corporation of such property for determining gain, reduced by any liability to which the property was subject or which was assumed by the corporation. The determination under the preceding sentence shall be made as of the time the property was received by the corporation.",
     "If—",
     "section 1244 stock was issued in exchange for property,",
     "the basis of such stock in the hands of the taxpayer is determined by reference to the basis in his hands of such property, and",
     "the adjusted basis (for determining loss) of such property immediately before the exchange exceeded its fair market value at such time,",
     "then in computing the amount of the loss on such stock for purposes of this section the basis of such stock shall be reduced by an amount equal to the excess described in clause (iii).",
     "In computing the amount of the loss on stock for purposes of this section, any increase in the basis of such stock (through contributions to the capital of the corporation, or otherwise) shall be treated as allocable to stock which is not section 1244 stock.",
     "To the extent provided in regulations prescribed by the Secretary, stock in a corporation, the basis of which (in the hands of a taxpayer) is determined in whole or in part by reference to the basis in his hands of stock in such corporation which meets the requirements of subsection (c)(1) (other than subparagraph (C) thereof), or which is received in a reorganization described in section 368(a)(1)(F) in exchange for stock which meets such requirements, shall be treated as meeting such requirements. For purposes of paragraphs (1)(C) and (3)(A) of subsection (c), a successor corporation in a reorganization described in section 368(a)(1)(F) shall be treated as the same corporation as its predecessor.",
     "For purposes of section 172 (relating to the net operating loss deduction), any amount of loss treated by reason of this section as an ordinary loss shall be treated as attributable to a trade or business of the taxpayer.",
     "For purposes of this section, the term “individual” does not include a trust or estate.",
     "The Secretary shall prescribe such regulations as may be necessary to carry out the purposes of this section."]
  -- US:165
  | .losses =>
    ["There shall be allowed as a deduction any loss sustained during the taxable year and not compensated for by insurance or otherwise.",
     "For purposes of subsection (a), the basis for determining the amount of the deduction for any loss shall be the adjusted basis provided in section 1011 for determining the loss from the sale or other disposition of property.",
     "In the case of an individual, the deduction under subsection (a) shall be limited to—",
     "losses incurred in a trade or business;",
     "losses incurred in any transaction entered into for profit, though not connected with a trade or business; and",
     "except as provided in subsection (h), losses of property not connected with a trade or business or a transaction entered into for profit, if such losses arise from fire, storm, shipwreck, or other casualty, or from theft.",
     "For purposes of losses from wagering transactions, the amount allowed as a deduction for any taxable year—",
     "shall be equal to 90 percent of the amount of such losses during such taxable year, and",
     "shall be allowed only to the extent of the gains from such transactions during such taxable year.",
     "For purposes of paragraph (1), the term “losses from wagering transactions” includes any deduction otherwise allowable under this chapter incurred in carrying on any wagering transaction.",
     "For purposes of subsection (a), any loss arising from theft shall be treated as sustained during the taxable year in which the taxpayer discovers such loss.",
     "Losses from sales or exchanges of capital assets shall be allowed only to the extent allowed in sections 1211 and 1212.",
     "If any security which is a capital asset becomes worthless during the taxable year, the loss resulting therefrom shall, for purposes of this subtitle, be treated as a loss from the sale or exchange, on the last day of the taxable year, of a capital asset.",
     "For purposes of this subsection, the term “security” means—",
     "a share of stock in a corporation;",
     "a right to subscribe for, or to receive, a share of stock in a corporation; or",
     "a bond, debenture, note, or certificate, or other evidence of indebtedness, issued by a corporation or by a government or political subdivision thereof, with interest coupons or in registered form.",
     "For purposes of paragraph (1), any security in a corporation affiliated with a taxpayer which is a domestic corporation shall not be treated as a capital asset. For purposes of the preceding sentence, a corporation shall be treated as affiliated with the taxpayer only if—",
     "the taxpayer owns directly stock in such corporation meeting the requirements of section 1504(a)(2), and",
     "more than 90 percent of the aggregate of its gross receipts for all taxable years has been from sources other than royalties, rents (except rents derived from rental of properties to employees of the corporation in the ordinary course of its operating business), dividends, interest (except interest received on deferred purchase price of operating assets sold), annuities, and gains from sales or exchanges of stocks and securities.",
     "In computing gross receipts for purposes of the preceding sentence, gross receipts from sales or exchanges of stocks and securities shall be taken into account only to the extent of gains therefrom.",
     "Any loss of an individual described in subsection (c)(3) shall be allowed only to the extent that the amount of the loss to such individual arising from each casualty, or from each theft, exceeds $100 ($500 in the case of any qualified disaster-related personal casualty losses (as defined in paragraph (6)(C)) 1 1 So in original. Another closing parenthesis probably should appear. .",
     "If the personal casualty losses for any taxable year exceed the personal casualty gains for such taxable year, such losses shall be allowed for the taxable year only to the extent of the sum of—",
     "the amount of the personal casualty gains for the taxable year, plus",
     "so much of such excess as exceeds 10 percent of the adjusted gross income of the individual.",
     "If the personal casualty gains for any taxable year exceed the personal casualty losses for such taxable year—",
     "all such gains shall be treated as gains from sales or exchanges of capital assets, and",
     "all such losses shall be treated as losses from sales or exchanges of capital assets.",
     "For purposes of this subsection—",
     "The term “personal casualty gain” means the recognized gain from any involuntary conversion of property which is described in subsection (c)(3) arising from fire, storm, shipwreck, or other casualty, or from theft.",
     "The term “personal casualty loss” means any loss described in subsection (c)(3). For purposes of paragraph (2), the amount of any personal casualty loss shall be determined after the application of paragraph (1).",
     "In any case to which paragraph (2)(A) applies, the deduction for personal casualty losses for any taxable year shall be treated as a deduction allowable in computing adjusted gross income to the extent such losses do not exceed the personal casualty gains for the taxable year.",
     "For purposes of this subsection, a husband and wife making a joint return for the taxable year shall be treated as 1 individual.",
     "For purposes of paragraph (2), the adjusted gross income of an estate or trust shall be computed in the same manner as in the case of an individual, except that the deductions for costs paid or incurred in connection with the administration of the estate or trust shall be treated as allowable in arriving at adjusted gross income.",
     "No loss described in subsection (c)(3) shall be allowed if, at the time of filing the return, such loss has been claimed for estate tax purposes in the estate tax return.",
     "Any loss of an individual described in subsection (c)(3) to the extent covered by insurance shall be taken into account under this section only if the individual files a timely insurance claim with respect to such loss.",
     "In the case of an individual, except as provided in subparagraph (B), any personal casualty loss which (but for this paragraph) would be deductible in a taxable year beginning after December 31, 2017 , shall be allowed as a deduction under subsection (a) only to the extent it is attributable to a Federally declared disaster (as defined in subsection (i)(5)) or a State declared disaster.",
     "If a taxpayer has personal casualty gains for any taxable year to which subparagraph (A) applies—",
     "subparagraph (A) shall not apply to the portion of the personal casualty loss not attributable to a Federally declared disaster (as so defined) or a State declared disaster to the extent such loss does not exceed such gains, and",
     "in applying paragraph (2) for purposes of subparagraph (A) to the portion of personal casualty loss which is so attributable to such a disaster, the amount of personal casualty gains taken into account under paragraph (2)(A) shall be reduced by the portion of such gains taken into account under clause (i).",
     "For purposes of this paragraph—",
     "The term “State declared disaster” means, with respect to any State, any natural catastrophe (including any hurricane, tornado, storm, high water, wind-driven water, tidal wave, tsunami, earthquake, volcanic eruption, landslide, mudslide, snowstorm, or drought), or, regardless of cause, any fire, flood, or explosion, in any part of the State, which in the determination of the Governor of such State (or the Mayor, in the case of the District of Columbia) and the Secretary causes damage of sufficient severity and magnitude to warrant the application of the rules of this section.",
     "The term “State” includes the District of Columbia, the Commonwealth of Puerto Rico, the Virgin Islands, Guam, American Samoa, and the Commonwealth of the Northern Mariana Islands.",
     "If an individual has a qualified net disaster loss for any taxable year, the amount determined under paragraph (2)(A)(ii) shall be the sum of—",
     "such qualified net disaster loss, and",
     "so much of the excess referred to in the matter preceding clause (i) of paragraph (2)(A) (reduced by the amount in clause (i) of this subparagraph) as exceeds 10 percent of the adjusted gross income of the individual.",
     "For purposes of subparagraph (A), the term “qualified net disaster loss” means the excess (if any) of—",
     "qualified disaster-related personal casualty losses, over",
     "personal casualty gains reduced by the portion of such gains taken into account under paragraph (5)(B)(i).",
     "For purposes of this paragraph—",
     "The term “qualified disaster-related personal casualty losses” means losses described in subsection (c)(3) (determined after application of paragraph (1)) which arise in a qualified disaster area on or after the first day of the incident period of the qualified disaster to which such area relates, and which are attributable to such disaster.",
     "The term “qualified disaster area” means any area with respect to which a major disaster has been declared by the President under section 401 of the Robert T. Stafford Disaster Relief and Emergency Assistance Act if the incident period of the disaster with respect to which such declaration is made begins on or after December 28, 2019 , and before January 1, 2027 .",
     "The term “qualified disaster” means, with respect to any qualified disaster area, the disaster by reason of which a major disaster was declared with respect to such area.",
     "The term “incident period” means, with respect to any qualified disaster, the period specified by the Federal Emergency Management Agency as the period during which such disaster occurred.",
     "Notwithstanding the provisions of subsection (a), any loss occurring in a disaster area and attributable to a federally declared disaster may, at the election of the taxpayer, be taken into account for the taxable year immediately preceding the taxable year in which the disaster occurred.",
     "If an election is made under this subsection, the casualty resulting in the loss shall be treated for purposes of this title as having occurred in the taxable year for which the deduction is claimed.",
     "The amount of the loss taken into account in the preceding taxable year by reason of paragraph (1) shall not exceed the uncompensated amount determined on the basis of the facts existing at the date the taxpayer claims the loss.",
     "Nothing in this title shall be construed to prohibit the Secretary from prescribing regulations or other guidance under which an appraisal for the purpose of obtaining a loan of Federal funds or a loan guarantee from the Federal Government as a result of a federally declared disaster may be used to establish the amount of any loss described in paragraph (1) or (2).",
     "For purposes of this subsection—",
     "The term “Federally 2 2 So in original. Probably should not be capitalized. declared disaster” means any disaster subsequently determined by the President of the United States to warrant assistance by the Federal Government under the Robert T. Stafford Disaster Relief and Emergency Assistance Act.",
     "The term “disaster area” means the area so determined to warrant such assistance.",
     "Nothing in subsection (a) or in any other provision of law shall be construed to provide a deduction for any loss sustained on any registration-required obligation unless such obligation is in registered form (or the issuance of such obligation was subject to tax under section 4701).",
     "For purposes of this subsection—",
     "The term “registration-required obligation” has the meaning given to such term by section 163(f)(2).",
     "The term “registered form” has the same meaning as when used in section 163(f).",
     "The Secretary may, by regulations, provide that this subsection and section 1287 shall not apply with respect to obligations held by any person if—",
     "such person holds such obligations in connection with a trade or business outside the United States,",
     "such person holds such obligations as a broker dealer (registered under Federal or State law) for sale to customers in the ordinary course of his trade or business,",
     "such person complies with reporting requirements with respect to ownership, transfers, and payments as the Secretary may require, or",
     "such person promptly surrenders the obligation to the issuer for the issuance of a new obligation in registered form,",
     "but only if such obligations are held under arrangements provided in regulations or otherwise which are designed to assure that such obligations are not delivered to any United States person other than a person described in subparagraph (A), (B), or (C).",
     "In the case of a taxpayer whose residence is located in an area which has been determined by the President of the United States to warrant assistance by the Federal Government under the Robert T. Stafford Disaster Relief and Emergency Assistance Act, if—",
     "not later than the 120th day after the date of such determination, the taxpayer is ordered, by the government of the State or any political subdivision thereof in which such residence is located, to demolish or relocate such residence, and",
     "the residence has been rendered unsafe for use as a residence by reason of the disaster,",
     "any loss attributable to such disaster shall be treated as a loss which arises from a casualty and which is described in subsection (i).",
     "If—",
     "as of the close of the taxable year, it can reasonably be estimated that there is a loss on a qualified individual’s deposit in a qualified financial institution, and",
     "such loss is on account of the bankruptcy or insolvency of such institution,",
     "then the taxpayer may elect to treat the amount so estimated as a loss described in subsection (c)(3) incurred during the taxable year.",
     "For purposes of this subsection, the term “qualified individual” means any individual, except an individual—",
     "who owns at least 1 percent in value of the outstanding stock of the qualified financial institution,",
     "who is an officer of the qualified financial institution,",
     "who is a sibling (whether by the whole or half blood), spouse, aunt, uncle, nephew, niece, ancestor, or lineal descendant of an individual described in subparagraph (A) or (B), or",
     "who otherwise is a related person (as defined in section 267(b)) with respect to an individual described in subparagraph (A) or (B).",
     "For purposes of this subsection, the term “qualified financial institution” means—",
     "any bank (as defined in section 581),",
     "any institution described in section 591,",
     "any credit union the deposits or accounts in which are insured under Federal or State law or are protected or guaranteed under State law, or",
     "any similar institution chartered and supervised under Federal or State law.",
     "For purposes of this subsection, the term “deposit” means any deposit, withdrawable account, or withdrawable or repurchasable share.",
     "In lieu of any election under paragraph (1), the taxpayer may elect to treat the amount referred to in paragraph (1) for the taxable year as an ordinary loss described in subsection (c)(2) incurred during the taxable year.",
     "No election may be made under subparagraph (A) with respect to any loss on a deposit in a qualified financial institution if part or all of such deposit is insured under Federal law.",
     "With respect to each financial institution, the aggregate amount of losses attributable to deposits in such financial institution to which an election under subparagraph (A) may be made by the taxpayer for any taxable year shall not exceed $20,000 ($10,000 in the case of a separate return by a married individual). The limitation of the preceding sentence shall be reduced by the amount of any insurance proceeds under any State law which can reasonably be expected to be received with respect to losses on deposits in such institution.",
     "Any election by the taxpayer under this subsection for any taxable year—",
     "shall apply to all losses for such taxable year of the taxpayer on deposits in the institution with respect to which such election was made, and",
     "may be revoked only with the consent of the Secretary.",
     "Section 166 shall not apply to any loss to which an election under this subsection applies.",
     "For special rule for banks with respect to worthless securities, see section 582.",
     "For disallowance of deduction for worthlessness of securities to which subsection (g)(2)(C) applies, if issued by a political party or similar organization, see section 271.",
     "For special rule for losses on stock in a small business investment company, see section 1242.",
     "For special rule for losses of a small business investment company, see section 1243.",
     "For special rule for losses on small business stock, see section 1244."]
  -- CA:17204@RTC17204.202523130
  | .exceptCA =>
    ["(a) Section 165(h)(3) of the Internal Revenue Code, relating to special rules for losses in federally declared disasters, shall not apply.",
     "(b) Section 165(h)(5) of the Internal Revenue Code, relating to limitation for taxable years 2018 to 2025, shall not apply.",
     "(c) The amendments by Section 11028(c) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) to Section 165 of the Internal Revenue Code, relating to special rules for personal casualty losses related to 2016 major disaster, shall not apply.",
     "(d) The amendments made by Section 304 of Division EE of Title III of the Consolidated Appropriations Act, 2021 (Public Law 116-260) to Section 165(h) of the Internal Revenue Code, relating to qualified disaster-related personal casualty losses, shall not apply.",
     "(e) Section 2 of the Federal Disaster Tax Relief Act of 2023 (Public Law 118-148), relating to extension of rules for treatment of certain disaster-related personal casualty losses, shall not apply."]
  -- CA:17207.4@RTC17207.4.199876
  | .loansPI =>
    ["(a) Section 165(i) of the Internal Revenue Code is modified to additionally provide that an appraisal for the purpose of obtaining a loan of federal funds or a loan guarantee from the federal government as a result of a presidentially declared disaster, as defined by Section 1033(h)(3) of the Internal Revenue Code, may be used to establish the amount of any loss described in Section 165(i)(1) or (2) of the Internal Revenue Code to the extent provided in regulations or other guidance of the Secretary of the Treasury under Section 165(i)(4) of the Internal Revenue Code, as added by Section 912 of Public Law 105-34.",
     "(b) This section shall apply on and after August 5, 1997."]
  -- CA:24347.4@RTC24347.4.1998732
  | .loansCo =>
    ["(a) Section 165(i) of the Internal Revenue Code, relating to disaster losses, is modified to additionally provide that an appraisal for the purpose of obtaining a loan of federal funds or a loan guarantee from the federal government as a result of a presidentially declared disaster (as defined by Section 1033(h)(3) of the Internal Revenue Code) may be used to establish the amount of any loss described in Section 165(i)(1) or (2) of the Internal Revenue Code to the extent provided in regulations or other guidance of the Secretary of the Treasury under Section 165(i)(4) of the Internal Revenue Code (as added by Section 912 of Public Law 105-34).",
     "(b) This section shall apply on and after August 5, 1997."]
  -- CA:17207.14@RTC17207.14.20232851
  | .governorPI =>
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
  -- CA:24347.14@RTC24347.14.20232852
  | .governorCo =>
    ["(a) For taxable years beginning on or after January 1, 2014, and before January 1, 2029, Section 165(i) of the Internal Revenue Code, relating to disaster losses, shall be applicable to any loss sustained as a result of any disaster occurring in any city, county, or city and county in this state that is proclaimed by the Governor to be in a state of emergency.",
     "(b) (1) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code, relating to disaster losses, may be made on a return or amended return filed on or before the due date of the return, determined with regard to any extension of time for filing the return, for the taxable year in which the disaster occurred.",
     "(2) Notwithstanding Section 18572, this subdivision shall apply to any loss described in subdivision (a).",
     "(c) Unless specifically provided otherwise, any law, other than Section 24416, that suspends, defers, reduces, or otherwise diminishes the deduction of a net operating loss shall not apply to a net operating loss attributable to the loss described in subdivision (a).",
     "(d) This section shall remain in effect only until December 1, 2029, and as of that date is repealed."]
  -- CA:17207@RTC17207.20092992
  | .eventsPI =>
    ["(a) An excess disaster loss, as defined in subdivision (c), shall be carried to other taxable years as provided in subdivision (b), with respect to losses resulting from any of the following disasters:",
     "(1) Forest fire or any other related casualty occurring in 1985 in California.",
     "(2) Storm, flooding, or any other related casualty occurring in 1986 in California.",
     "(3) Any loss sustained during 1987 as a result of a forest fire or any other related casualty.",
     "(4) Earthquake, aftershock, or any other related casualty occurring in 1987 in California.",
     "(5) Earthquake, aftershock, or any other related casualty occurring in 1989 in California.",
     "(6) Any loss sustained during 1990 as a result of fire or any other related casualty in California.",
     "(7) Any loss sustained as a result of the Oakland/Berkeley Fire of 1991, or any other related casualty.",
     "(8) Any loss sustained as a result of storm, flooding, or any other related casualty occurring in February 1992 in California.",
     "(9) Earthquake, aftershock, or any other related casualty occurring in April 1992 in the County of Humboldt.",
     "(10) Riots, arson, or any other related casualty occurring in April or May 1992 in California.",
     "(11) Any loss sustained as a result of the earthquakes that occurred in the County of San Bernardino in June and July of 1992, or any other related casualty.",
     "(12) Any loss sustained as a result of the Fountain Fire that occurred in the County of Shasta, or as a result of either of the fires in the Counties of Calaveras and Trinity that occurred in August 1992, or any other related casualty.",
     "(13) Any loss sustained as a result of storm, flooding, or any other related casualty that occurred in the Counties of Alpine, Contra Costa, Fresno, Humboldt, Imperial, Lassen, Los Angeles, Madera, Mendocino, Modoc, Monterey, Napa, Orange, Plumas, Riverside, San Bernardino, San Diego, Santa Barbara, Sierra, Siskiyou, Sonoma, Tehama, Trinity, and Tulare, and the City of Fillmore in January 1993.",
     "(14) Any loss sustained as a result of a fire that occurred in the Counties of Los Angeles, Orange, Riverside, San Bernardino, San Diego, and Ventura, during October or November of 1993, or any other related casualty.",
     "(15) Any loss sustained as a result of the earthquake, aftershocks, or any other related casualty that occurred in the Counties of Los Angeles, Orange, and Ventura on or after January 17, 1994.",
     "(16) Any loss sustained as a result of a fire that occurred in the County of San Luis Obispo during August of 1994, or any other related casualty.",
     "(17) Any loss sustained as a result of the storms or flooding occurring in 1995, or any other related casualty, sustained in any county of this state subject to a disaster declaration with respect to the storms and flooding.",
     "(18) Any loss sustained as a result of the storms or flooding occurring in December 1996 or January 1997, or any related casualty, sustained in any county of this state subject to a disaster declaration with respect to the storms or flooding.",
     "(19) Any loss sustained as a result of the storms or flooding occurring in February 1998, or any related casualty, sustained in any county of this state subject to a disaster declaration with respect to the storms or flooding.",
     "(20) Any loss sustained as a result of a freeze occurring in the winter of 1998–99, or any related casualty, sustained in any county of this state subject to a disaster declaration with respect to the freeze.",
     "(21) Any loss sustained as a result of an earthquake occurring in September 2000, that was included in the Governor’s proclamation of a state of emergency for the County of Napa.",
     "(22) Any loss sustained as a result of the Middle River levee break in San Joaquin County occurring in June 2004.",
     "(23) Any losses sustained as a result of the fires that occurred in the Counties of Los Angeles, Riverside, San Bernardino, San Diego, and Ventura in October and November 2003, or as a result of floods, mudflows, and debris flows, directly related to fires.",
     "(24) Any losses sustained in the Counties of Santa Barbara and San Luis Obispo as a result of the San Simeon earthquake, aftershocks, and any other related casualties.",
     "(25) Any losses sustained as a result of the wildfires that occurred in Shasta County, commencing August 11, 2004, and any other related casualty.",
     "(26) Any loss sustained in the Counties of Kern, Los Angeles, Orange, Riverside, San Bernardino, San Diego, Santa Barbara, and Ventura as a result of the severe rainstorms, related flooding and slides, and any other related casualties, that occurred in December 2004, January 2005, February 2005, March 2005, or June 2005.",
     "(27) Any loss sustained in the Counties of Alameda, Alpine, Amador, Butte, Calaveras, Colusa, Contra Costa, Del Norte, El Dorado, Fresno, Humboldt, Kings, Lake, Lassen, Madera, Marin, Mariposa, Mendocino, Merced, Monterey, Napa, Nevada, Placer, Plumas, Sacramento, San Joaquin, San Luis Obispo, San Mateo, Santa Cruz, Shasta, Sierra, Siskiyou, Solano, Sonoma, Stanislaus, Sutter, Trinity, Tulare, Tuolumne, Yolo, and Yuba as a result of the severe rainstorms, related flooding and slides, and any other related casualties, that occurred in December 2005, January 2006, March 2006, or April 2006.",
     "(28) Any loss sustained in the County of San Bernardino as a result of the wildfires that occurred in July 2006.",
     "(29) Any loss sustained in the Counties of Riverside and Ventura as a result of wildfires that occurred during the 2006 calendar year.",
     "(30) Any loss sustained in the Counties of El Dorado, Fresno, Imperial, Kern, Kings, Madera, Merced, Monterey, Riverside, San Bernardino, San Diego, San Luis Obispo, Santa Barbara, Santa Clara, Stanislaus, Tulare, Ventura, and Yuba that were the subject of the Governor’s proclamations of a state of emergency for the severe freezing conditions that occurred in January 2007.",
     "(31) Any loss sustained in the County of El Dorado as a result of wildfires that occurred in June 2007.",
     "(32) Any loss sustained in the Counties of Santa Barbara and Ventura as a result of the Zaca Fire that occurred during the 2007 calendar year.",
     "(33) Any loss sustained in the County of Inyo as a result of wildfires that commenced in July 2007.",
     "(34) Any loss sustained in the Counties of Los Angeles, Orange, Riverside, San Bernardino, San Diego, Santa Barbara, and Ventura as a result of wildfires that occurred during the 2007 calendar year that were the subject of the Governor’s disaster proclamations of September 15, 2007, and October 21, 2007.",
     "(35) Any loss sustained in the County of Riverside as a result of extremely strong and damaging winds that occurred in October 2007.",
     "(36) Any loss sustained in the Counties of Butte, Kern, Mariposa, Mendocino, Monterey, Plumas, Santa Clara, Santa Cruz, Shasta, and Trinity as a result of wildfires that occurred in May or June 2008 that were the subject of the Governor’s proclamations of a state of emergency.",
     "(37) Any loss sustained in the County of Santa Barbara as a result of wildfires that occurred in July 2008.",
     "(38) Any loss sustained in the County of Inyo as a result of the severe rainstorms, related flooding and landslides, and any other related casualties, that occurred in July 2008.",
     "(39) Any loss sustained in the County of Humboldt as a result of wildfires that commenced in May 2008.",
     "(40) Any loss sustained in the County of Santa Barbara as a result of wildfires that commenced in November 2008.",
     "(41) Any loss sustained in the Counties of Los Angeles and Ventura as a result of wildfires that commenced in October 2008 or November 2008 that were the subject of the Governor’s proclamations of a state of emergency.",
     "(42) Any loss sustained in the Counties of Orange, Riverside, and San Bernardino as a result of wildfires that commenced in November 2008.",
     "(43) Any loss sustained in the County of Santa Barbara as a result of wildfires that commenced in May 2009.",
     "(b) (1) In the case of any loss allowed under Section 165(c) of the Internal Revenue Code, relating to limitation of losses of individuals, any excess disaster loss shall be carried forward to each of the five taxable years following the taxable year for which the loss is claimed. However, if there is any excess disaster loss remaining after the five-year period, then the applicable percentage, as set forth in paragraph (1) of subdivision (b) of Section 17276, of that excess disaster loss shall be carried forward to each of the next 10 taxable years.",
     "(2) The entire amount of any excess disaster loss as defined in subdivision (c) shall be carried to the earliest of the taxable years to which, by reason of subdivision (b), the loss may be carried. The portion of the loss which shall be carried to each of the other taxable years shall be the excess, if any, of the amount of excess disaster loss over the sum of the adjusted taxable income for each of the prior taxable years to which that excess disaster loss is carried.",
     "(c) “Excess disaster loss” means a disaster loss computed pursuant to Section 165 of the Internal Revenue Code which exceeds the adjusted taxable income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the adjusted taxable income of the year preceding the loss.",
     "(d) The provisions of this section and Section 165(i) of the Internal Revenue Code shall be applicable to any of the losses listed in subdivision (a) sustained in any county or city in this state which was proclaimed by the Governor to be in a state of disaster.",
     "(e) Losses allowable under this section may not be taken into account in computing a net operating loss deduction under Section 172 of the Internal Revenue Code.",
     "(f) For purposes of this section, “adjusted taxable income” shall be defined by Section 1212(b)(2)(B) of the Internal Revenue Code.",
     "(g) For losses described in paragraphs (15) to (43), inclusive, of subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return (determined with regard to extension) for the taxable year in which the disaster occurred."]
  -- CA:24347.5@RTC24347.5.20092993
  | .eventsCo =>
    ["(a) An excess disaster loss, as defined in subdivision (c), shall be carried to other taxable years as provided in subdivision (b), with respect to losses resulting from any of the following disasters:",
     "(1) Forest fire or any other related casualty occurring in 1985 in California.",
     "(2) Storm, flooding, or any other related casualty occurring in 1986 in California.",
     "(3) Any loss sustained during 1987 as a result of a forest fire or any other related casualty.",
     "(4) Earthquake, aftershock, or any other related casualty occurring in October 1987 in California.",
     "(5) Earthquake, aftershock, or any other related casualty occurring in October 1989 in California.",
     "(6) Any loss sustained during 1990 as a result of fire or any other related casualty in California.",
     "(7) Any loss sustained as a result of the Oakland/Berkeley Fire of 1991, or any other related casualty.",
     "(8) Any loss sustained as a result of storm, flooding, or any other related casualty occurring in February 1992 in California.",
     "(9) Earthquake, aftershock, or any other related casualty occurring in April 1992 in the County of Humboldt.",
     "(10) Riots, arson, or any other related casualty occurring in April or May 1992 in California.",
     "(11) Any loss sustained as a result of the earthquakes or any other related casualty that occurred in the County of San Bernardino in June and July of 1992.",
     "(12) Any loss sustained as a result of the Fountain Fire that occurred in the County of Shasta, or as a result of either of the fires in the Counties of Calaveras and Trinity that occurred in August 1992, or any other related casualty.",
     "(13) Any loss sustained as a result of storm, flooding, or any other related casualty that occurred in the Counties of Alpine, Contra Costa, Fresno, Humboldt, Imperial, Lassen, Los Angeles, Madera, Mendocino, Modoc, Monterey, Napa, Orange, Plumas, Riverside, San Bernardino, San Diego, Santa Barbara, Sierra, Siskiyou, Sonoma, Tehama, Trinity, and Tulare, and the City of Fillmore in January 1993.",
     "(14) Any loss sustained as a result of a fire that occurred in the Counties of Los Angeles, Orange, Riverside, San Bernardino, San Diego, and Ventura, during October or November of 1993, or any other related casualty.",
     "(15) Any loss sustained as a result of the earthquake, aftershocks, or any other related casualty that occurred in the Counties of Los Angeles, Orange, and Ventura on or after January 17, 1994.",
     "(16) Any loss sustained as a result of a fire that occurred in the County of San Luis Obispo during August of 1994, or any other related casualty.",
     "(17) Any loss sustained as a result of the storms or flooding occurring in 1995, or any other related casualty, sustained in any county of this state subject to a disaster declaration with respect to the storms and flooding.",
     "(18) Any loss sustained as a result of the storms or flooding occurring in December 1996 or January 1997, or any related casualty, sustained in any county of this state subject to a disaster declaration with respect to the storms or flooding.",
     "(19) Any loss sustained as a result of the storms or flooding occurring in February 1998, or any related casualty, sustained in any county of this state subject to a disaster declaration with respect to the storms or flooding.",
     "(20) Any loss sustained as a result of a freeze occurring in the winter of 1998–99, or any related casualty, sustained in any county of this state subject to a disaster declaration with respect to the freeze.",
     "(21) Any loss sustained as a result of an earthquake occurring in September 2000, that was included in the Governor’s proclamation of a state of emergency for the County of Napa.",
     "(22) Any loss sustained as a result of the Middle River levee break in San Joaquin County occurring in June 2004.",
     "(23) Any losses sustained as a result of the fires that occurred in the Counties of Los Angeles, Riverside, San Bernardino, San Diego, and Ventura in October and November 2003, or as a result of floods, mudflows, and debris flows, directly related to fires.",
     "(24) Any losses sustained in the Counties of Santa Barbara and San Luis Obispo as a result of the San Simeon earthquake, aftershocks, and any other related casualties.",
     "(25) Any losses sustained as a result of the wildfires that occurred in Shasta County, commencing August 11, 2004, and any other related casualty.",
     "(26) Any loss sustained in the Counties of Kern, Los Angeles, Orange, Riverside, San Bernardino, San Diego, Santa Barbara, and Ventura as a result of the severe rainstorms, related flooding and slides, and any other related casualties, that occurred in December 2004, January 2005, February 2005, March 2005, or June 2005.",
     "(27) Any loss sustained in the Counties of Alameda, Alpine, Amador, Butte, Calaveras, Colusa, Contra Costa, Del Norte, El Dorado, Fresno, Humboldt, Kings, Lake, Lassen, Madera, Marin, Mariposa, Mendocino, Merced, Monterey, Napa, Nevada, Placer, Plumas, Sacramento, San Joaquin, San Luis Obispo, San Mateo, Santa Cruz, Shasta, Sierra, Siskiyou, Solano, Sonoma, Stanislaus, Sutter, Trinity, Tulare, Tuolumne, Yolo, and Yuba as a result of the severe rainstorms, related flooding and slides, and any other related casualties, that occurred in December 2005, January 2006, March 2006, or April 2006.",
     "(28) Any loss sustained in the County of San Bernardino as a result of the wildfires that occurred in July 2006.",
     "(29) Any loss sustained in the Counties of Riverside and Ventura as a result of wildfires that occurred during the 2006 calendar year.",
     "(30) Any loss sustained in the Counties of El Dorado, Fresno, Imperial, Kern, Kings, Madera, Merced, Monterey, Riverside, San Bernardino, San Diego, San Luis Obispo, Santa Barbara, Santa Clara, Stanislaus, Tulare, Ventura, and Yuba that were the subject of the Governor’s proclamations of a state of emergency for the severe freezing conditions that occurred in January 2007.",
     "(31) Any loss sustained in the County of El Dorado as a result of wildfires that occurred in June 2007.",
     "(32) Any loss sustained in the Counties of Santa Barbara and Ventura as a result of the Zaca Fire that occurred during the 2007 calendar year.",
     "(33) Any loss sustained in the County of Inyo as a result of wildfires that commenced in July 2007.",
     "(34) Any loss sustained in the Counties of Los Angeles, Orange, Riverside, San Bernardino, San Diego, Santa Barbara, and Ventura as a result of wildfires that occurred during the 2007 calendar year that were the subject of the Governor’s disaster proclamations of September 15, 2007, and October 21, 2007.",
     "(35) Any loss sustained in the County of Riverside as a result of extremely strong and damaging winds that occurred in October 2007.",
     "(36) Any loss sustained in the Counties of Butte, Kern, Mariposa, Mendocino, Monterey, Plumas, Santa Clara, Santa Cruz, Shasta, and Trinity as a result of wildfires that occurred in May or June 2008 that were the subject of the Governor’s proclamations of a state of emergency.",
     "(37) Any loss sustained in the County of Santa Barbara as a result of wildfires that occurred in July 2008.",
     "(38) Any loss sustained in the County of Inyo as a result of the severe rainstorms, related flooding and landslides, and any other related casualties, that occurred in July 2008.",
     "(39) Any loss sustained in the County of Humboldt as a result of wildfires that commenced in May 2008.",
     "(40) Any loss sustained in the County of Santa Barbara as a result of wildfires that commenced in November 2008.",
     "(41) Any loss sustained in the Counties of Los Angeles and Ventura as a result of wildfires that commenced in October 2008 or November 2008 that were the subject of the Governor’s proclamations of a state of emergency.",
     "(42) Any loss sustained in the Counties of Orange, Riverside, and San Bernardino as a result of wildfires that commenced in November 2008.",
     "(43) Any loss sustained in the County of Santa Barbara as a result of wildfires that commenced in May 2009.",
     "(b) (1) In the case of any loss allowed under Section 165 of the Internal Revenue Code, relating to losses, any excess disaster loss shall be carried forward to each of the five taxable years following the taxable year for which the loss is claimed. However, if there is any excess disaster loss remaining after the five-year period, then the applicable percentage, as set forth in paragraph (1) of subdivision (b) of Section 24416, of that excess disaster loss shall be carried forward to each of the next 10 taxable years.",
     "(2) The entire amount of any excess disaster loss as defined in subdivision (c) shall be carried to the earliest of the taxable years to which, by reason of subdivision (b), the loss may be carried. The portion of the loss which shall be carried to each of the other taxable years shall be the excess, if any, of the amount of excess disaster loss over the sum of the net income for each of the prior taxable years to which that excess disaster loss is carried.",
     "(c) “Excess disaster loss” means a disaster loss computed pursuant to Section 165 of the Internal Revenue Code, which exceeds the net income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the net income of the year preceding the loss.",
     "(d) The provisions of this section and Section 165(i) of the Internal Revenue Code shall be applicable to any of the losses listed in subdivision (a) sustained in any county or city in this state which was proclaimed by the Governor to be in a state of disaster.",
     "(e) Any corporation subject to the provisions of Section 25101 or 25101.15 that has disaster losses pursuant to this section, shall determine the excess disaster loss to be carried to other taxable years under the principles specified in Section 25108 relating to net operating losses.",
     "(f) Losses allowable under this section may not be taken into account in computing a net operating loss deduction under Section 172 of the Internal Revenue Code.",
     "(g) For losses described in paragraphs (15) to (43), inclusive, of subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return (determined with regard to extension) for the taxable year in which the disaster occurred."]
  -- CA:17207.2@RTC17207.2.20104495
  | .humboldtPI =>
    ["(a) An excess disaster loss, as defined in subdivision (c), shall be carried to other taxable years as provided in subdivision (b), with respect to losses sustained in the County of Humboldt as a result of the earthquake that occurred in January 2010.",
     "(b) (1) In the case of any loss allowed under Section 165(c) of the Internal Revenue Code, relating to limitation of losses of individuals, any excess disaster loss shall be carried forward to each of the five taxable years following the taxable year for which the loss is claimed. However, if there is any excess disaster loss remaining after the five-year period, then the applicable percentage, as set forth in paragraph (1) of subdivision (b) of Section 17276, of that excess disaster loss shall be carried forward to each of the next 10 taxable years.",
     "(2) The entire amount of any excess disaster loss as defined in subdivision (c) shall be carried to the earliest of the taxable years to which, by reason of subdivision (b), the loss may be carried. The portion of the loss which shall be carried to each of the other taxable years shall be the excess, if any, of the amount of excess disaster loss over the sum of the adjusted taxable income for each of the prior taxable years to which that excess disaster loss is carried.",
     "(c) “Excess disaster loss” means a disaster loss computed pursuant to Section 165 of the Internal Revenue Code which exceeds the adjusted taxable income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the adjusted taxable income of the year preceding the loss.",
     "(d) The provisions of this section and Section 165(i) of the Internal Revenue Code shall be applicable to any of the losses listed in subdivision (a) sustained in any county or city in this state which was proclaimed by the Governor to be in a state of disaster.",
     "(e) Losses allowable under this section may not be taken into account in computing a net operating loss deduction under Section 172 of the Internal Revenue Code.",
     "(f) For purposes of this section, “adjusted taxable income” shall be defined by Section 1212(b)(2)(B) of the Internal Revenue Code.",
     "(g) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return (determined with regard to extension) for the taxable year in which the disaster occurred."]
  -- CA:24347.7@RTC24347.7.20104496
  | .humboldtCo =>
    ["(a) An excess disaster loss, as defined in subdivision (c), shall be carried to other taxable years as provided in subdivision (b), with respect to losses sustained in the County of Humboldt as a result of the earthquake that occurred in January 2010.",
     "(b) (1) In the case of any loss allowed under Section 165 of the Internal Revenue Code, relating to losses, any excess disaster loss shall be carried forward to each of the five taxable years following the taxable year for which the loss is claimed. However, if there is any excess disaster loss remaining after the five-year period, then the applicable percentage, as set forth in paragraph (1) of subdivision (b) of Section 24416, of that excess disaster loss shall be carried forward to each of the next 10 taxable years.",
     "(2) The entire amount of any excess disaster loss as defined in subdivision (c) shall be carried to the earliest of the taxable years to which, by reason of subdivision (b), the loss may be carried. The portion of the loss which shall be carried to each of the other taxable years shall be the excess, if any, of the amount of excess disaster loss over the sum of the net income for each of the prior taxable years to which that excess disaster loss is carried.",
     "(c) “Excess disaster loss” means a disaster loss computed pursuant to Section 165 of the Internal Revenue Code, which exceeds the net income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the net income of the year preceding the loss.",
     "(d) The provisions of this section and Section 165(i) of the Internal Revenue Code shall be applicable to any of the losses listed in subdivision (a) sustained in any county or city in this state which was proclaimed by the Governor to be in a state of disaster.",
     "(e) Any corporation subject to the provisions of Section 25101 or 25101.15 that has disaster losses pursuant to this section, shall determine the excess disaster loss to be carried to other taxable years under the principles specified in Section 25108 relating to net operating losses.",
     "(f) Losses allowable under this section may not be taken into account in computing a net operating loss deduction under Section 172 of the Internal Revenue Code.",
     "(g) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return (determined with regard to extension) for the taxable year in which the disaster occurred."]
  -- CA:17207.3@RTC17207.3.20104616
  | .imperialPI =>
    ["(a) An excess disaster loss, as defined in subdivision (c), shall be carried to other taxable years as provided in subdivision (b), with respect to losses sustained in the County of Imperial as a result of the earthquake that occurred in April 2010.",
     "(b) (1) In the case of any loss allowed under Section 165(c) of the Internal Revenue Code, relating to limitation of losses of individuals, any excess disaster loss shall be carried forward to each of the five taxable years following the taxable year for which the loss is claimed. However, if there is any excess disaster loss remaining after the five-year period, then the applicable percentage, as set forth in paragraph (1) of subdivision (b) of Section 17276, of that excess disaster loss shall be carried forward to each of the next 10 taxable years.",
     "(2) The entire amount of any excess disaster loss as defined in subdivision (c) shall be carried to the earliest of the taxable years to which, by reason of subdivision (b), the loss may be carried. The portion of the loss which shall be carried to each of the other taxable years shall be the excess, if any, of the amount of excess disaster loss over the sum of the adjusted taxable income for each of the prior taxable years to which that excess disaster loss is carried.",
     "(c) “Excess disaster loss” means a disaster loss computed pursuant to Section 165 of the Internal Revenue Code which exceeds the adjusted taxable income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the adjusted taxable income of the year preceding the loss.",
     "(d) The provisions of this section and Section 165(i) of the Internal Revenue Code shall be applicable to any of the losses listed in subdivision (a) sustained in any county or city in this state which was proclaimed by the Governor to be in a state of disaster.",
     "(e) Losses allowable under this section may not be taken into account in computing a net operating loss deduction under Section 172 of the Internal Revenue Code.",
     "(f) For purposes of this section, “adjusted taxable income” shall be defined by Section 1212(b)(2)(B) of the Internal Revenue Code.",
     "(g) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return (determined with regard to extension) for the taxable year in which the disaster occurred."]
  -- CA:24347.8@RTC24347.8.20104617
  | .imperialCo =>
    ["(a) An excess disaster loss, as defined in subdivision (c), shall be carried to other taxable years as provided in subdivision (b), with respect to losses sustained in the County of Imperial as a result of the earthquake that occurred in April 2010.",
     "(b) (1) In the case of any loss allowed under Section 165 of the Internal Revenue Code, relating to losses, any excess disaster loss shall be carried forward to each of the five taxable years following the taxable year for which the loss is claimed. However, if there is any excess disaster loss remaining after the five-year period, then the applicable percentage, as set forth in paragraph (1) of subdivision (b) of Section 24416, of that excess disaster loss shall be carried forward to each of the next 10 taxable years.",
     "(2) The entire amount of any excess disaster loss as defined in subdivision (c) shall be carried to the earliest of the taxable years to which, by reason of subdivision (b), the loss may be carried. The portion of the loss which shall be carried to each of the other taxable years shall be the excess, if any, of the amount of excess disaster loss over the sum of the net income for each of the prior taxable years to which that excess disaster loss is carried.",
     "(c) “Excess disaster loss” means a disaster loss computed pursuant to Section 165 of the Internal Revenue Code, which exceeds the net income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the net income of the year preceding the loss.",
     "(d) The provisions of this section and Section 165(i) of the Internal Revenue Code shall be applicable to any of the losses listed in subdivision (a) sustained in any county or city in this state which was proclaimed by the Governor to be in a state of disaster.",
     "(e) Any corporation subject to the provisions of Section 25101 or 25101.15 that has disaster losses pursuant to this section, shall determine the excess disaster loss to be carried to other taxable years under the principles specified in Section 25108 relating to net operating losses.",
     "(f) Losses allowable under this section may not be taken into account in computing a net operating loss deduction under Section 172 of the Internal Revenue Code.",
     "(g) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return (determined with regard to extension) for the taxable year in which the disaster occurred."]
  -- CA:17207.6@RTC17207.6.20104475
  | .wildfiresPI =>
    ["(a) An excess disaster loss, as defined in subdivision (c), shall be carried to other taxable years as provided in subdivision (b), with respect to losses resulting from any of the following disasters:",
     "(1) Any loss sustained in the Counties of Los Angeles and Monterey as a result of wildfires that commenced in August 2009.",
     "(2) Any loss sustained in the County of Placer as a result of wildfires that commenced in August 2009.",
     "(3) Any loss sustained in the Counties of Calaveras, Imperial, Los Angeles, Orange, Riverside, San Bernardino, San Francisco, and Siskiyou as a result of winter storms that commenced in January 2010.",
     "(4) Any loss sustained in the County of Kern as a result of the wildfires that commenced in July 2010.",
     "(b) (1) In the case of any loss allowed under Section 165(c) of the Internal Revenue Code, relating to limitation of losses of individuals, any excess disaster loss shall be carried forward to each of the five taxable years following the taxable year for which the loss is claimed. However, if there is any excess disaster loss remaining after the five-year period, then the applicable percentage, as set forth in paragraph (1) of subdivision (b) of Section 17276, of that excess disaster loss shall be carried forward to each of the next 10 taxable years.",
     "(2) The entire amount of any excess disaster loss as defined in subdivision (c) shall be carried to the earliest of the taxable years to which, by reason of subdivision (b), the loss may be carried. The portion of the loss which shall be carried to each of the other taxable years shall be the excess, if any, of the amount of excess disaster loss over the sum of the adjusted taxable income for each of the prior taxable years to which that excess disaster loss is carried.",
     "(c) “Excess disaster loss” means a disaster loss computed pursuant to Section 165 of the Internal Revenue Code which exceeds the adjusted taxable income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the adjusted taxable income of the year preceding the loss.",
     "(d) The provisions of this section and Section 165(i) of the Internal Revenue Code shall be applicable to any of the losses listed in subdivision (a) sustained in any county or city in this state which was proclaimed by the Governor to be in a state of disaster.",
     "(e) Losses allowable under this section may not be taken into account in computing a net operating loss deduction under Section 172 of the Internal Revenue Code.",
     "(f) For purposes of this section, “adjusted taxable income” shall be defined by Section 1212(b)(2)(B) of the Internal Revenue Code.",
     "(g) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return (determined with regard to extension) for the taxable year in which the disaster occurred."]
  -- CA:24347.9@RTC24347.9.20104476
  | .wildfiresCo =>
    ["(a) An excess disaster loss, as defined in subdivision (c), shall be carried to other taxable years as provided in subdivision (b), with respect to losses resulting from any of the following disasters:",
     "(1) Any loss sustained in the Counties of Los Angeles and Monterey as a result of wildfires that commenced in August 2009.",
     "(2) Any loss sustained in the County of Placer as a result of wildfires that commenced in August 2009.",
     "(3) Any loss sustained in the Counties of Calaveras, Imperial, Los Angeles, Orange, Riverside, San Bernardino, San Francisco, and Siskiyou as a result of winter storms that commenced in January 2010.",
     "(4) Any loss sustained in the County of Kern as a result of the wildfires that commenced in July 2010.",
     "(b) (1) In the case of any loss allowed under Section 165 of the Internal Revenue Code, relating to losses, any excess disaster loss shall be carried forward to each of the five taxable years following the taxable year for which the loss is claimed. However, if there is any excess disaster loss remaining after the five-year period, then the applicable percentage, as set forth in paragraph (1) of subdivision (b) of Section 24416, of that excess disaster loss shall be carried forward to each of the next 10 taxable years.",
     "(2) The entire amount of any excess disaster loss as defined in subdivision (c) shall be carried to the earliest of the taxable years to which, by reason of subdivision (b), the loss may be carried. The portion of the loss which shall be carried to each of the other taxable years shall be the excess, if any, of the amount of excess disaster loss over the sum of the net income for each of the prior taxable years to which that excess disaster loss is carried.",
     "(c) “Excess disaster loss” means a disaster loss computed pursuant to Section 165 of the Internal Revenue Code, which exceeds the net income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the net income of the year preceding the loss.",
     "(d) The provisions of this section and Section 165(i) of the Internal Revenue Code shall be applicable to any of the losses listed in subdivision (a) sustained in any county or city in this state which was proclaimed by the Governor to be in a state of disaster.",
     "(e) Any corporation subject to the provisions of Section 25101 or 25101.15 that has disaster losses pursuant to this section, shall determine the excess disaster loss to be carried to other taxable years under the principles specified in Section 25108 relating to net operating losses.",
     "(f) Losses allowable under this section may not be taken into account in computing a net operating loss deduction under Section 172 of the Internal Revenue Code.",
     "(g) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return (determined with regard to extension) for the taxable year in which the disaster occurred."]
  -- CA:17207.7@RTC17207.7.2015303469
  | .wavePI =>
    ["(a) An excess disaster loss, as defined in subdivision (c), shall be carried to other taxable years as provided in subdivision (b), with respect to losses sustained in the County of Mendocino as a result of the tsunami that occurred in March 2011.",
     "(b) (1) In the case of any loss allowed under Section 165(c) of the Internal Revenue Code, relating to limitation of losses of individuals, any excess disaster loss shall be carried forward to each of the five taxable years following the taxable year for which the loss is claimed. However, if there is any excess disaster loss remaining after the five-year period, then the applicable percentage, as set forth in paragraph (1) of subdivision (b) of Section 17276, of that excess disaster loss shall be carried forward to each of the next 10 taxable years.",
     "(2) The entire amount of any excess disaster loss as defined in subdivision (c) shall be carried to the earliest of the taxable years to which, by reason of subdivision (b), the loss may be carried. The portion of the loss which shall be carried to each of the other taxable years shall be the excess, if any, of the amount of excess disaster loss over the sum of the adjusted taxable income for each of the prior taxable years to which that excess disaster loss is carried.",
     "(c) “Excess disaster loss” means a disaster loss computed pursuant to Section 165 of the Internal Revenue Code which exceeds the adjusted taxable income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the adjusted taxable income of the year preceding the loss.",
     "(d) This section and Section 165(i) of the Internal Revenue Code apply to any of the losses listed in subdivision (a) sustained in any county or city in this state which was proclaimed by the Governor to be in a state of disaster.",
     "(e) Losses allowable under this section shall not be taken into account in computing a net operating loss deduction under Section 172 of the Internal Revenue Code.",
     "(f) For purposes of this section, “adjusted taxable income” shall be defined by Section 1212(b)(2)(B) of the Internal Revenue Code.",
     "(g) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return (determined with regard to extension) for the taxable year in which the disaster occurred."]
  -- CA:24347.6@RTC24347.6.2015303491
  | .waveCo =>
    ["(a) An excess disaster loss, as defined in subdivision (c), shall be carried to other taxable years as provided in subdivision (b), with respect to losses sustained in the County of Mendocino as a result of the tsunami that occurred in March 2011.",
     "(b) (1) In the case of any loss allowed under Section 165 of the Internal Revenue Code, relating to losses, any excess disaster loss shall be carried forward to each of the five taxable years following the taxable year for which the loss is claimed. However, if there is any excess disaster loss remaining after the five-year period, then the applicable percentage, as set forth in paragraph (1) of subdivision (b) of Section 24416, of that excess disaster loss shall be carried forward to each of the next 10 taxable years.",
     "(2) The entire amount of any excess disaster loss as defined in subdivision (c) shall be carried to the earliest of the taxable years to which, by reason of subdivision (b), the loss may be carried. The portion of the loss which shall be carried to each of the other taxable years shall be the excess, if any, of the amount of excess disaster loss over the sum of the net income for each of the prior taxable years to which that excess disaster loss is carried.",
     "(c) “Excess disaster loss” means a disaster loss computed pursuant to Section 165 of the Internal Revenue Code, which exceeds the net income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the net income of the year preceding the loss.",
     "(d) This section and Section 165(i) of the Internal Revenue Code apply to any of the losses listed in subdivision (a) sustained in any county or city in this state which was proclaimed by the Governor to be in a state of disaster.",
     "(e) A corporation subject to Section 25101 or 25101.15 that has disaster losses pursuant to this section shall determine the excess disaster loss to be carried to other taxable years under the principles specified in Section 25108 relating to net operating losses.",
     "(f) Losses allowable under this section shall not be taken into account in computing a net operating loss deduction under Section 172 of the Internal Revenue Code.",
     "(g) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return (determined with regard to extension) for the taxable year in which the disaster occurred."]
  -- CA:17207.8@RTC17207.8.2015303470
  | .gasPI =>
    ["(a) An excess disaster loss, as defined in subdivision (c), shall be carried to other taxable years as provided in subdivision (b), with respect to losses sustained in the County of San Mateo as a result of the explosion and fire that occurred in September 2010.",
     "(b) (1) In the case of any loss allowed under Section 165(c) of the Internal Revenue Code, relating to limitation of losses of individuals, any excess disaster loss shall be carried forward to each of the five taxable years following the taxable year for which the loss is claimed. However, if there is any excess disaster loss remaining after the five-year period, then the applicable percentage, as set forth in paragraph (1) of subdivision (b) of Section 17276, of that excess disaster loss shall be carried forward to each of the next 10 taxable years.",
     "(2) The entire amount of any excess disaster loss as defined in subdivision (c) shall be carried to the earliest of the taxable years to which, by reason of subdivision (b), the loss may be carried. The portion of the loss which shall be carried to each of the other taxable years shall be the excess, if any, of the amount of excess disaster loss over the sum of the adjusted taxable income for each of the prior taxable years to which that excess disaster loss is carried.",
     "(c) “Excess disaster loss” means a disaster loss computed pursuant to Section 165 of the Internal Revenue Code which exceeds the adjusted taxable income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the adjusted taxable income of the year preceding the loss.",
     "(d) This section and Section 165(i) of the Internal Revenue Code apply to any of the losses listed in subdivision (a) sustained in any county or city in this state which was proclaimed by the Governor to be in a state of disaster.",
     "(e) Losses allowable under this section shall not be taken into account in computing a net operating loss deduction under Section 172 of the Internal Revenue Code.",
     "(f) For purposes of this section, “adjusted taxable income” shall be defined by Section 1212(b)(2)(B) of the Internal Revenue Code.",
     "(g) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return (determined with regard to extension) for the taxable year in which the disaster occurred."]
  -- CA:24347.10@RTC24347.10.2015303492
  | .gasCo =>
    ["(a) An excess disaster loss, as defined in subdivision (c), shall be carried to other taxable years as provided in subdivision (b), with respect to losses sustained in the County of San Mateo as a result of the explosion and fire that occurred in September 2010.",
     "(b) (1) In the case of any loss allowed under Section 165 of the Internal Revenue Code, relating to losses, any excess disaster loss shall be carried forward to each of the five taxable years following the taxable year for which the loss is claimed. However, if there is any excess disaster loss remaining after the five-year period, then the applicable percentage, as set forth in paragraph (1) of subdivision (b) of Section 24416, of that excess disaster loss shall be carried forward to each of the next 10 taxable years.",
     "(2) The entire amount of any excess disaster loss as defined in subdivision (c) shall be carried to the earliest of the taxable years to which, by reason of subdivision (b), the loss may be carried. The portion of the loss which shall be carried to each of the other taxable years shall be the excess, if any, of the amount of excess disaster loss over the sum of the net income for each of the prior taxable years to which that excess disaster loss is carried.",
     "(c) “Excess disaster loss” means a disaster loss computed pursuant to Section 165 of the Internal Revenue Code, which exceeds the net income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the net income of the year preceding the loss.",
     "(d) This section and Section 165(i) of the Internal Revenue Code apply to any of the losses listed in subdivision (a) sustained in any county or city in this state which was proclaimed by the Governor to be in a state of disaster.",
     "(e) A corporation subject to Section 25101 or 25101.15 that has disaster losses pursuant to this section shall determine the excess disaster loss to be carried to other taxable years under the principles specified in Section 25108 relating to net operating losses.",
     "(f) Losses allowable under this section shall not be taken into account in computing a net operating loss deduction under Section 172 of the Internal Revenue Code.",
     "(g) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return (determined with regard to extension) for the taxable year in which the disaster occurred."]
  -- CA:17207.11@RTC17207.11.20122031
  | .stormPI =>
    ["(a) Section 165(i) of the Internal Revenue Code shall be applicable to any losses sustained in the County of Santa Cruz as a result of the severe storms that occurred in March 2011.",
     "(b) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return, determined with regard to extension, for the taxable year in which the disaster occurred.",
     "(c) Unless specifically provided otherwise, any law that suspends, defers, reduces, or otherwise diminishes the deduction of a net operating loss shall not apply to a net operating loss attributable to the loss described in subdivision (a)."]
  -- CA:24347.11@RTC24347.11.20122032
  | .stormCo =>
    ["(a) Section 165(i) of the Internal Revenue Code shall be applicable to any losses sustained in the County of Santa Cruz as a result of the severe storms that occurred in March 2011.",
     "(b) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return, determined with regard to extension, for the taxable year in which the disaster occurred.",
     "(c) Unless specifically provided otherwise, any law that suspends, defers, reduces, or otherwise diminishes the deduction of a net operating loss shall not apply to a net operating loss attributable to the loss described in subdivision (a)."]
  -- CA:17207.12@RTC17207.12.20122841
  | .windPI =>
    ["(a) Section 165(i) of the Internal Revenue Code shall be applicable to any losses sustained in the Counties of Los Angeles and San Bernardino as a result of the severe winds that occurred in November 2011.",
     "(b) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return, determined with regard to extension, for the taxable year in which the disaster occurred.",
     "(c) Unless specifically provided otherwise, any law that suspends, defers, reduces, or otherwise diminishes the deduction of a net operating loss shall not apply to a net operating loss attributable to the loss described in subdivision (a)."]
  -- CA:24347.12@RTC24347.12.20122842
  | .windCo =>
    ["(a) Section 165(i) of the Internal Revenue Code shall be applicable to any losses sustained in the Counties of Los Angeles and San Bernardino as a result of the severe winds that occurred in November 2011.",
     "(b) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return, determined with regard to extension, for the taxable year in which the disaster occurred.",
     "(c) Unless specifically provided otherwise, any law that suspends, defers, reduces, or otherwise diminishes the deduction of a net operating loss shall not apply to a net operating loss attributable to the loss described in subdivision (a)."]
  -- CA:17207.13@RTC17207.13.20143521
  | .borderPI =>
    ["(a) Section 165(i) of the Internal Revenue Code shall be applicable to any losses sustained in the County of San Diego as a result of the wildfires that occurred in May 2014.",
     "(b) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return, determined with regard to extension, for the taxable year in which the disaster occurred.",
     "(c) Unless specifically provided otherwise, any law that suspends, defers, reduces, or otherwise diminishes the deduction of a net operating loss shall not apply to a net operating loss attributable to the loss described in subdivision (a)."]
  -- CA:24347.13@RTC24347.13.20143522
  | .borderCo =>
    ["(a) Section 165(i) of the Internal Revenue Code shall be applicable to any losses sustained in the County of San Diego as a result of the wildfires that occurred in May 2014.",
     "(b) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return, determined with regard to extension, for the taxable year in which the disaster occurred.",
     "(c) Unless specifically provided otherwise, any law that suspends, defers, reduces, or otherwise diminishes the deduction of a net operating loss shall not apply to a net operating loss attributable to the loss described in subdivision (a)."]
  -- CA:170@RTC170.20255492
  | .rebuild =>
    ["(a) Notwithstanding any other law, the board of supervisors, by ordinance, may provide that every assessee of any taxable property, or any person liable for the taxes thereon, whose property was damaged or destroyed without the assessee’s or liable person’s fault, may apply for reassessment of that property as provided in this section. The ordinance may also specify that the assessor shall have the discretion to determine the appropriate date of damage and may initiate the reassessment where the assessor determines that within the preceding 12 months taxable property located in the county was damaged or destroyed.",
     "To be eligible for reassessment the damage or destruction to the property shall have been caused by any of the following:",
     "(1) A major misfortune or calamity, in an area or region subsequently proclaimed by the Governor to be in a state of disaster, if that property was damaged or destroyed by the major misfortune or calamity that caused the Governor to proclaim the area or region to be in a state of emergency, pursuant to Section 8625 of the Government Code, or a state of disaster. As used in this paragraph, “damage” includes a diminution in the value of property as a result of restricted access to the property where that restricted access was caused by the major misfortune or calamity.",
     "(2) A misfortune or calamity.",
     "(3) A misfortune or calamity that, with respect to a possessory interest in land owned by the state or federal government, has caused the permit or other right to enter upon the land to be suspended or restricted. As used in this paragraph, “misfortune or calamity” includes a drought condition such as existed in this state in 1976 and 1977.",
     "The application for reassessment may be filed within the time specified in the ordinance or within 12 months of the misfortune or calamity, whichever is later, by delivering to the assessor a written application requesting reassessment showing the condition and value, if any, of the property immediately after the damage or destruction, and the dollar amount of the damage. The application shall be executed under penalty of perjury, or if executed outside the State of California, verified by affidavit.",
     "An ordinance may be made applicable to a major misfortune or calamity specified in paragraph (1) or to any misfortune or calamity specified in paragraph (2), or to both, as the board of supervisors determines. An ordinance shall not be made applicable to a misfortune or calamity specified in paragraph (3), unless an ordinance making paragraph (2) applicable is operative in the county. The ordinance may specify a period of time within which the ordinance shall be effective, and, if no period of time is specified, it shall remain in effect until repealed.",
     "(b) Upon receiving a proper application, the assessor shall appraise the property and determine separately the full cash value of land, improvements and personalty immediately before and after the damage or destruction. If the sum of the full cash values of the land, improvements and personalty before the damage or destruction exceeds the sum of the values after the damage by ten thousand dollars ($10,000) or more, the assessor shall also separately determine the percentage reductions in value of land, improvements and personalty due to the damage or destruction. The assessor shall reduce the values appearing on the assessment roll by the percentages of damage or destruction computed pursuant to this subdivision, and the taxes due on the property shall be adjusted as provided in subdivision (e). However, the amount of the reduction shall not exceed the actual loss.",
     "(c) (1) As used in this subdivision, “board” means either the county board of supervisors acting as the county board of equalization, or an assessment appeals board established by the county board of supervisors in accordance with Section 1620, as applicable.",
     "(2) The assessor shall notify the applicant in writing of the amount of the proposed reassessment. The notice shall state that the applicant may appeal the proposed reassessment to the board within six months of the date of mailing the notice. If an appeal is requested within the six-month period, the board shall hear and decide the matter as if the proposed reassessment had been entered on the roll as an assessment made outside the regular assessment period. The decision of the board regarding the damaged value of the property shall be final, provided that a decision of the board regarding any reassessment made pursuant to this section shall create no presumption as regards the value of the affected property subsequent to the date of the damage.",
     "(3) Those reassessed values resulting from reductions in full cash value of amounts, as determined above, shall be forwarded to the auditor by the assessor or the clerk of the board, as the case may be. The auditor shall enter the reassessed values on the roll. After being entered on the roll, those reassessed values shall not be subject to review, except by a court of competent jurisdiction.",
     "(d) (1) If no application is made and the assessor determines that within the preceding 12 months a property has suffered damage caused by misfortune or calamity that may qualify the property owner for relief under an ordinance adopted under this section, the assessor shall provide the last known owner of the property with an application for reassessment. The property owner shall file the completed application within 12 months after the occurrence of that damage. Upon receipt of a properly completed, timely filed application, the property shall be reassessed in the same manner as required in subdivision (b).",
     "(2) This subdivision does not apply where the assessor initiated reassessment as provided in subdivision (a) or (l).",
     "(e) The tax rate fixed for property on the roll on which the property so reassessed appeared at the time of the misfortune or calamity, shall be applied to the amount of the reassessment as determined in accordance with this section and the assessee shall be liable for: (1) a prorated portion of the taxes that would have been due on the property for the current fiscal year had the misfortune or calamity not occurred, to be determined on the basis of the number of months in the current fiscal year prior to the misfortune or calamity; plus, (2) a proration of the tax due on the property as reassessed in its damaged or destroyed condition, to be determined on the basis of the number of months in the fiscal year after the damage or destruction, including the month in which the damage was incurred. For purposes of applying the preceding calculation in prorating supplemental taxes, the term “fiscal year” means that portion of the tax year used to determine the adjusted amount of taxes due pursuant to subdivision (b) of Section 75.41. If the damage or destruction occurred after January 1 and before the beginning of the next fiscal year, the reassessment shall be utilized to determine the tax liability for the next fiscal year. However, if the property is fully restored during the next fiscal year, taxes due for that year shall be prorated based on the number of months in the year before and after the completion of restoration.",
     "(f) Any tax paid in excess of the total tax due shall be refunded to the taxpayer pursuant to Chapter 5 (commencing with Section 5096) of Part 9, as an erroneously collected tax or by order of the board of supervisors without the necessity of a claim being filed pursuant to Chapter 5.",
     "(g) The assessed value of the property in its damaged condition, as determined pursuant to subdivision (b) compounded annually by the inflation factor specified in subdivision (a) of Section 51, shall be the taxable value of the property until it is restored, repaired, reconstructed or other provisions of the law require the establishment of a new base year value.",
     "If partial reconstruction, restoration, or repair has occurred on any subsequent lien date, the taxable value shall be increased by an amount determined by multiplying the difference between its factored base year value immediately before the calamity and its assessed value in its damaged condition by the percentage of the repair, reconstruction, or restoration completed on that lien date.",
     "(h) (1) When the property is fully repaired, restored, or reconstructed, the assessor shall make an additional assessment or assessments in accordance with subparagraph (A) or (B) upon completion of the repair, restoration, or reconstruction:",
     "(A) If the completion of the repair, restoration, or reconstruction occurs on or after January 1, but on or before May 31, then there shall be two additional assessments. The first additional assessment shall be the difference between the new taxable value as of the date of completion and the taxable value on the current roll. The second additional assessment shall be the difference between the new taxable value as of the date of completion and the taxable value to be enrolled on the roll being prepared.",
     "(B) If the completion of the repair, restoration, or reconstruction occurs on or after June 1, but before the succeeding January 1, then the additional assessment shall be the difference between the new taxable value as of the date of completion and the taxable value on the current roll.",
     "(2) On the lien date following completion of the repair, restoration, or reconstruction, the assessor shall enroll the new taxable value of the property as of that lien date.",
     "(3) For purposes of this subdivision, “new taxable value” shall mean the lesser of the property’s (A) full cash value, or (B) factored base year value or its factored base year value as adjusted pursuant to subdivision (c) of Section 70.",
     "(i) The assessor may apply Chapter 3.5 (commencing with Section 75) of Part 0.5 in implementing this section, to the extent that chapter is consistent with this section.",
     "(j) This section applies to all counties, whether operating under a charter or under the general laws of this state.",
     "(k) Any ordinance in effect pursuant to former Section 155.1, 155.13, or 155.14 shall remain in effect according to its terms as if that ordinance was adopted pursuant to this section, subject to the limitations of subdivision (b).",
     "(l) When the assessor does not have the general authority pursuant to subdivision (a) to initiate reassessments, if no application is made and the assessor determines that within the preceding 12 months a property has suffered damage caused by misfortune or calamity, that may qualify the property owner for relief under an ordinance adopted under this section, the assessor, with the approval of the board of supervisors, may reassess the particular property for which approval was granted as provided in subdivision (b) and notify the last known owner of the property of the reassessment.",
     "(m) Notwithstanding subdivision (a), in the case of property damaged or destroyed by the 2025 Palisades Fire, Eaton Fire, Hurst Fire, Lidia Fire, Sunset Fire, or Woodley Fire, or the 2024 Mountain Fire or Franklin Fire, for which the Governor proclaimed a state of emergency, the application for reassessment may be filed within the time specified in the ordinance or within 24 months of the misfortune or calamity, whichever is later."]
  -- CA:170.1@RTC170.1.20251741
  | .canyon =>
    ["(a) Notwithstanding any law, as authorized by subdivision (b) of Section 2 of Article XIII A of the California Constitution and paragraph (2) of subdivision (a) of Section 51, each property located within a five-mile radius of the center of the Chiquita Canyon Landfill in the County of Los Angeles shall be reassessed so that the full cash value base of the property reflects any decline in value of the property arising from the Chiquita Canyon elevated temperature landfill event.",
     "(b) Reassessments pursuant to this section shall be retroactive to the January 1, 2022, lien date. Following reassessment, the assessor shall send notice of the assessment value change to the taxpayer. The notice shall state both the amount of the assessment value change and, if property taxes were paid at the higher assessment value, that a refund claim may be filed with the auditor-controller pursuant to Chapter 5 (commencing with Section 5096) of Part 9.",
     "(c) For purposes of this subdivision, “Chiquita Canyon elevated temperature landfill event” means the elevated temperature landfill event that occurred beneath the Chiquita Canyon Landfill in the County of Los Angeles."]
  -- CA:171@RTC171.199591153
  | .la =>
    ["(a) Notwithstanding any other provision of law, no interest or penalties shall be imposed or collected with respect to any delinquent installments of property taxes levied for the 1992–93 fiscal year on qualified residential real property.",
     "(b) The county treasurer or tax collector shall not take any collection action, and shall cease any collection action that has commenced, with respect to any delinquent property taxes for the 1992–93 fiscal year that were levied on qualified real property, until on or after January 1, 1994. The treasurer or tax collector may impose any applicable interest and penalties on any delinquent property taxes levied on qualified real property for the 1992–93 fiscal year beginning on or after January 1, 1994, if those taxes or any portion thereof remain delinquent on or after that date.",
     "(c) For purposes of this section:",
     "(1) “Qualified residential real property” means any residential real property that meets all of the following conditions:",
     "(A) No amount of property taxes levied on that property was delinquent at the close of the 1991–92 fiscal year.",
     "(B) The owner of the property suffered economic hardship as a result of the civil unrest that occurred in Los Angeles in April and May 1992.",
     "(C) The property is eligible for a homeowner’s exemption.",
     "(2) An owner shall be deemed to have suffered “economic hardship” if both of the following occur:",
     "(A) The owner signs a declaration under penalty of perjury under the laws of this state that he or she suffered economic hardship as a result of the civil unrest that occurred in Los Angeles in April and May 1992.",
     "(B) A business owned by the taxpayer, the taxpayer’s primary place of work, or the taxpayer’s residence that qualifies for the homeowner’s exemption is located in the area designated as the Los Angeles Revitalization Zone pursuant to Government Code Section 7102.",
     "(d) A claim for relief under this section shall be filed by an owner on a form and in the manner as the treasurer or tax collector shall prescribe.",
     "(e) The treasurer or tax collector shall permit any individual entitled to relief under this section who has paid any interest or penalties in connection with delinquent taxes levied for the 1992–93 fiscal year on qualified residential real property prior to filing a claim for relief to also file a claim for refund of the interest and penalties paid on a form and in the manner as the treasurer or tax collector shall prescribe."]
  -- CA:171.5@RTC171.5.20255302
  | .alternative =>
    ["(a) Notwithstanding Section 51, for purposes of determining the full cash value of qualified real property, the fair market value of that qualified real property on January 1, 2025, shall be its full cash value as of the date the property was damaged or destroyed, taking into account reductions in value due to damage, destruction, depreciation, obsolescence, removal of property, or other factors causing a decline in value.",
     "(b) For purposes of this section, “qualified real property” shall mean real property impacted by the 2025 Palisades Fire, Eaton Fire, Hurst Fire, Lidia Fire, Sunset Fire, or Woodley Fire, for which the Governor proclaimed a state of emergency, if the sum of the full cash values of the land, improvements, and personality before the damage or destruction exceeds the sum of the values after the damage by ten thousand dollars ($10,000) or more, and if the property is not eligible for relief under Section 170."]
  -- CA:172@RTC172.20027759
  | .destroyed =>
    ["Whenever a manufactured home is destroyed on or after January 1, 1982, as the result of a disaster declared by the Governor, the owner shall be entitled to relief from local property taxation or vehicle license fees in accordance with the provisions of this chapter."]
  -- CA:172.1@RTC172.1.200277510
  | .mobile =>
    ["(a) To claim tax relief in accordance with the provisions of this chapter, the owner shall execute a declaration under penalty of perjury that the replaced manufactured home was destroyed by a disaster declared by the Governor and shall furnish with that declaration any other information, prescribed by the Department of Housing and Community Development after consultation with the California Assessors’ Association, as is necessary to establish eligibility for relief under this chapter.",
     "To be eligible for relief under this chapter, the replacement manufactured home must be comparable in size, utility, and location, as determined by the county assessor, with the destroyed manufactured home.",
     "For purpose of this section, “destroyed” means damaged to such an extent that the cost of repair to the manufactured home would exceed its value at that time immediately preceding its destruction, or the manufactured home is declared a total loss for insurance purposes.",
     "(b) If the replacement manufactured home is subject to local property taxation, the affidavit and documentation required by subdivision (a) shall be forwarded to the assessor of the county of situs. If the assessor determines that the owner of the replacement manufactured home is eligible for tax relief in accordance with the provisions of this chapter, the assessor shall, notwithstanding any other provision of law, do either of the following:",
     "(1) If the destroyed manufactured home was subject to the vehicle license fee, enroll the replacement manufactured home with an assessed valuation so that the local property taxes paid shall be the same amount as the vehicle license fee and registration fee due on the destroyed manufactured home for the year prior to its destruction.",
     "(2) If the destroyed manufactured home was subject to local property taxation, enroll the replacement manufactured home at a taxable value equal to the taxable value of the destroyed manufactured home at the time of its destruction.",
     "(c) If the assessor determines that the owner of the replacement manufactured home is not eligible for tax relief in accordance with the provisions of this chapter, the replacement manufactured home shall be assessed in accordance with Part 13 (commencing with Section 5800).",
     "(d) If the replacement manufactured home is subject to the vehicle license fee, the affidavit and documentation required by subdivision (a) shall be forwarded to the Department of Housing and Community Development. If the department determines that the owner is eligible for tax relief in accordance with the provisions of this chapter, the department shall do either of the following:",
     "(1) If the destroyed manufactured home was subject to the vehicle license fee, assign an in-lieu taxation classification and rating year for determination of depreciation such that the owner of the replacement manufactured home will be charged registration and license fees no greater than those he or she would have been charged for the destroyed manufactured home.",
     "(2) If the destroyed manufactured home was subject to local property taxation, assign an in-lieu taxation classification and rating year for determination of depreciation such that the owner of the replacement manufactured home will be charged registration and license fees equal to local property taxes paid on the destroyed manufactured home for the year prior to its destruction.",
     "(e) If the department determines that a replacement manufactured home subject to the vehicle license fee is not eligible for tax relief in accordance with the provisions of this chapter, the vehicle license fee for the replacement manufactured home shall be determined in accordance with the provisions of Sections 18115 and 18115.5 of the Health and Safety Code.",
     "(f) If the tax on a replacement manufactured home determined in accordance with subdivision (b) or (d) is greater than the tax would be if determined without reference to this chapter, the lesser amount shall be levied.",
     "(g) If a manufactured home subject to tax relief in accordance with the provisions of this chapter is subsequently sold or transferred to another party, the subsequent owner shall not receive this tax relief unless he or she is eligible in his or her own right for that relief."]
  -- CA:194@RTC194.20034719
  | .deferrals =>
    ["As used in this chapter:",
     "(a) “Eligible county” means a county that meets both of the following requirements:",
     "(1) Has been proclaimed by the Governor to be in a state of emergency.",
     "(2) Has adopted an ordinance providing property tax relief for disaster victims as provided in Section 170.",
     "(b) “Eligible property” means real property and any manufactured home, including any new construction that was completed or any change in ownership that occurred prior to the date of the disaster that meets both of the following requirements:",
     "(1) Is located in an eligible county.",
     "(2) Has sustained substantial disaster damage and the disaster resulted in the issuance of a state of emergency proclamation by the Governor.",
     "“Eligible property” does not include any real property or any manufactured home, whether or not it otherwise qualifies as eligible property, if that real property or manufactured home was purchased or otherwise acquired by a claimant for relief under this chapter after the last date on which the disaster occurred.",
     "(c) “Fair market value” means “full cash value” or “fair market value” as defined in Section 110.",
     "(d) “Next property tax installment payment date” means December 10 or April 10, whichever date occurs first after the last date on which the eligible property was damaged.",
     "(e) “Property tax deferral claim” means a claim filed by the owner of eligible property in conjunction with, or in addition to, the filing of an application for reassessment of that property pursuant to Section 170, that enables the owner to defer payment of the next installment of taxes on property on the regular secured roll for the current fiscal year, as provided in Section 194.1 or to defer payment of taxes on property on the supplemental roll for the current fiscal year, as provided in Section 194.9.",
     "(f) “Substantial disaster damage,” as to real property located in a county declared to be a disaster by the Governor, means, with respect to real property and any manufactured home that has received the homeowners’ exemption or is eligible for the exemption as of the most recent lien date, damage amounting to at least 10 percent of its fair market value or ten thousand dollars ($10,000), whichever is less; and, with respect to other property, damage to the parcel of at least 20 percent of its fair market value immediately preceding the disaster causing the damage."]
  -- CA:194.1@RTC194.1.20181491
  | .regular =>
    ["(a) Any owner of eligible property who files on or before the next property tax installment payment date, as defined in Section 194, a claim for reassessment pursuant to Section 170, or whose property is otherwise reassessed pursuant to Section 170, may, in conjunction with the claim for reassessment, apply to the county assessor to defer payment of that installment of property taxes on the regular secured roll for the current fiscal year with respect to that property which are due no later than that date which immediately follows the disaster which resulted in substantial disaster damage.",
     "(b) If, pursuant to Section 170, a timely claim for deferral is filed, the payment shall be deferred without penalty or interest until one of the following occur:",
     "(1) The assessor has reassessed the property and a corrected bill prepared pursuant to Section 170 has been sent to the property owner. Taxes on the corrected tax bill deferred pursuant to this paragraph are due and payable for the current year taxes on either December 10 for the first installment or April 10 for the second installment, or 30 days after the date that the bill is mailed or electronically transmitted to the owner, whichever is later. If the taxes on the corrected bill are unpaid thereafter, the taxes become delinquent as provided in Section 2610.5 and shall be subject to the penalty provided by law.",
     "(2) The assessor has determined that the property is not eligible to be reassessed pursuant to Section 170, and the assessor has so notified the property owner. Taxes deferred pursuant to this paragraph are due and payable for the current year taxes on either December 10 for the first installment or April 10 for the second installment, or within 30 days of the latter of the date of mailing printed on the assessor’s notice or the postmark date on the assessor’s notice, whichever is later. If deferred taxes are unpaid thereafter, the taxes become delinquent as provided in Section 2610.5 and shall be subject to the penalty provided by law.",
     "(c) If, following reassessment pursuant to subdivision (a), the assessor determines that an owner who applied and was granted a deferral of property taxes did not file the claim in good faith, the owner shall be assessed a delinquency penalty for the nonpayment of the deferred taxes.",
     "(d) This section does not apply to property taxes paid through impound accounts."]
  -- CA:194.9@RTC194.9.1988150714
  | .extra =>
    ["Each eligible county may adopt an ordinance to permit the deferral of unpaid nondelinquent current fiscal year supplemental roll taxes on eligible property reassessed pursuant to Chapter 3.5 (commencing with Section 75) of Part 0. 5 if the owner files with the assessor a claim for deferral on or before the next property tax installment payment date. Taxes deferred pursuant to this section shall be due on the last day of the month following the month in which the corrected bill is mailed or the delinquent date of the next installment of the original bill, whichever is later."]
  -- CA:190@RTC190.198611106
  | .objectives =>
    ["It is the intent of this chapter to provide immediate tax relief where property was damaged during the February 1986 storms and floods and to ensure that local governments receive the property tax revenues necessary to carry out their operations in the 1985–86 fiscal year."]
  -- CA:191@RTC191.198611107
  | .flood =>
    ["Each eligible county may adopt an ordinance to permit the deferral of unpaid nondelinquent supplemental roll taxes on eligible property reassessed pursuant to Chapter 3.5 (commencing with Section 75) of Part 0.5 which has sustained ten thousand dollars ($10,000) or more in damage as the result of floods or storms occurring in February 1986 if the owner files a claim for deferral on or before April 10, 1986, with the assessor. The corrected supplemental bill shall be due on the last day of the month following the month in which the corrected bill is mailed or the delinquent date of the second installment of the original bill, whichever is later."]
  -- CA:195.1@RTC195.1.19993875
  | .second =>
    ["Any eligible county may adopt an ordinance providing for the temporary postponement of the second consecutive installment of taxes on property on the regular secured roll until the next property tax installment payment date, and, notwithstanding any other provision of this chapter, also for the further postponement of the preceding installment of taxes on property on the regular secured roll which was deferred pursuant to Section 194.1, until that date. The state shall provide no reimbursement payments to local jurisdictions for the postponement of property taxes pursuant to this section, unless the Governor specifies otherwise in the proclamation of the emergency with respect to which the postponement was implemented."]
  -- CA:194.2@RTC194.2.19993871
  | .normalCash =>
    ["On or before January 15 or May 15, whichever date is sooner, the tax collector of an eligible county shall certify to the Director of Finance the total amount of the most recent installment of property taxes for all eligible property on both the regular secured roll that were deferred pursuant to Section 194.1 or pursuant to an ordinance adopted by the eligible county pursuant to Section 195.1."]
  -- CA:194.3@RTC194.3.1988150714
  | .supplementCash =>
    ["If an eligible county has adopted an ordinance in accordance with Section 194.9, the tax collector shall certify to the Director of Finance on or before January 31 or May 31, whichever date is sooner, the total amount of supplemental roll property tax deferral claims submitted pursuant to Section 194.9 to the county by 5 p.m. on the most recent property tax installment payment date."]
  -- CA:194.4@RTC194.4.19993872
  | .forwarded =>
    ["After the tax collector of an eligible county has certified an amount to the Director of Finance pursuant to Section 194.2 or Section 194.3, the director shall, within 30 days and after verification, certify this amount to the Controller for allocation to the county. Upon receipt of certification by the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:194.5@RTC194.5.19993873
  | .returnCash =>
    ["On or before the December 31 or April 30 next following an eligible county’s receipt of an allocation pursuant to Section 194.4, whichever date is sooner, the eligible county shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount of that allocation."]
  -- CA:194.8@RTC194.8.1988150714
  | .audit =>
    ["The allocation of funds to, and the repayment of funds by, counties made pursuant to this chapter shall be subject to review and audit by the Controller."]
  -- CA:195@RTC195.1988150714
  | .finance =>
    ["The Department of Finance shall establish guidelines in carrying out this chapter. These guidelines shall include a procedure for the review of claims submitted by an eligible county to the Department of Finance."]
  -- CA:195.101@RTC195.101.20068962
  | .p195d101 =>
    ["(a) In fiscal year 2005–06, the auditors of the Counties of Del Norte, Humboldt, Lake, Mendocino, Napa, Sonoma, and Trinity, which counties were the subject of the Governor’s proclamations of a state of emergency for the severe rainstorms that occurred from December 19, 2005, to January 3, 2006, and caused flash floods, mudslides, the accumulation of debris, and that washed-out and damaged roads in those counties, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2005–06 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.102@RTC195.102.20068963
  | .p195d102 =>
    ["After the county auditor of an eligible county, as described in Section 195.101, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.103@RTC195.103.20068964
  | .p195d103 =>
    ["(a) On or before June 30, 2007, each eligible county, as described in Section 195.101, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.102, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.101 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.102, the Controller shall allocate the amount of that excess to that eligible county.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.104@RTC195.104.20068972
  | .p195d104 =>
    ["(a) By September 30, 2006, the auditors of the Counties of Alameda, Alpine, Amador, Butte, Calaveras, Colusa, Contra Costa, El Dorado, Fresno, Kings, Lake, Lassen, Madera, Marin, Mariposa, Merced, Monterey, Napa, Nevada, Placer, Plumas, Sacramento, San Joaquin, San Luis Obispo, San Mateo, Santa Cruz, Shasta, Sierra, Siskiyou, Solano, Sonoma, Stanislaus, Sutter, Tulare, Tuolumne, Yolo, and Yuba, which were the subject of the Governor’s proclamations of a state of emergency for the severe rainstorms that occurred during the period from December 19, 2005, to April 16, 2006, inclusive, that caused flooding, mudslides, the accumulation of debris, and that washed-out and damaged roads in those counties, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2005–06 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
     "(b) By September 30, 2006, the auditor of the County of San Bernardino, which was the subject of the Governor’s proclamation of a state of emergency for the wildfires that commenced on July 9, 2006, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2005–06 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
     "(c) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.105@RTC195.105.20068973
  | .p195d105 =>
    ["After the county auditor of an eligible county, as described in Section 195.104, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.106@RTC195.106.20068974
  | .p195d106 =>
    ["(a) On or before June 30, 2007, each eligible county, as described in Section 195.104, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.105, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.104 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.105, the Controller shall allocate the amount of that excess to that eligible county.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.107@RTC195.107.20072241
  | .p195d107 =>
    ["(a) By October 31, 2007, the auditor of the County of Ventura, which was the subject of the Governor’s proclamations of a state of emergency during the 2006 calendar year, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2006–07 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of those disasters, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.108@RTC195.108.20072242
  | .p195d108 =>
    ["After the county auditor of the eligible county, as described in Section 195.107, has made the applicable certification to the Director of Finance pursuant to that section, the director shall within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.109@RTC195.109.20072243
  | .p195d109 =>
    ["(a) On or before June 30, 2008, the eligible county, as described in Section 195.107, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.108, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.107 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.108, the Controller shall allocate the amount of that excess to that eligible county.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.110@RTC195.110.20072221
  | .p195d110 =>
    ["(a) By October 31, 2007, the auditor of the County of Riverside, which was the subject of the Governor’s proclamation of a state of emergency for the wildfires that commenced on October 26, 2006, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2006–07 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.111@RTC195.111.20072222
  | .p195d111 =>
    ["After the county auditor of an eligible county, as described in Section 195.110, has made the applicable certification to the Director of Finance pursuant to that section, the director shall within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.112@RTC195.112.20072223
  | .p195d112 =>
    ["(a) On or before June 30, 2008, each eligible county, as described in Section 195.110, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.111, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.110 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.111, the Controller shall allocate the amount of that excess to that eligible county.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.116@RTC195.116.20072231
  | .p195d116 =>
    ["(a) By October 31, 2007, the auditors of the Counties of El Dorado, Fresno, Imperial, Kern, Kings, Madera, Merced, Monterey, Riverside, San Bernardino, San Diego, San Luis Obispo, Santa Barbara, Santa Clara, Stanislaus, Tulare, Ventura, and Yuba that were the subject of the Governor’s proclamations of a state of emergency for the severe freezing conditions that commenced January 11, 2007, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2006–07 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.117@RTC195.117.20072232
  | .p195d117 =>
    ["After the county auditor of an eligible county, as described in Section 195.116, has made the applicable certification to the Director of Finance pursuant to that section, the director shall within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.118@RTC195.118.20072233
  | .p195d118 =>
    ["(a) On or before June 30, 2008, each eligible county, as described in Section 195.116, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.117, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.116 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.117, the Controller shall allocate the amount of that excess to that eligible county.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.120@RTC195.120.20083861
  | .p195d120 =>
    ["(a) By October 31, 2008, the auditor of the County of El Dorado, which was the subject of the Governor’s proclamation of a state of emergency for the wildfires that commenced on June 24, 2007, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2007–08 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.121@RTC195.121.20072245
  | .p195d121 =>
    ["After the county auditor of the eligible county, as described in Section 195.120, has made the applicable certification to the Director of Finance pursuant to that section, the director shall within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.122@RTC195.122.20083862
  | .p195d122 =>
    ["(a) On or before June 30, 2009, the eligible county, as described in Section 195.120, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.121, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.120 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by the eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.121, the Controller shall allocate the amount of that excess to that eligible county.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.123@RTC195.123.20072247
  | .p195d123 =>
    ["(a) By September 30, 2008, the auditors of the Counties of Santa Barbara and Ventura, which were the subject of the Governor’s proclamation of a state of emergency for the Zaca Fire that commenced on July 4, 2007, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2007–08 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.124@RTC195.124.20072248
  | .p195d124 =>
    ["After the county auditor of the eligible county, as described in Section 195.123, has made the applicable certification to the Director of Finance pursuant to that section, the director shall within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.125@RTC195.125.20072249
  | .p195d125 =>
    ["(a) On or before June 30, 2009, the eligible county, as described in Section 195.123, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.124, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.123 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by the eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.124, the Controller shall allocate the amount of that excess to that eligible county.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.128@RTC195.128.20083863
  | .p195d128 =>
    ["(a) By October 30, 2008, the auditors of the Counties of Los Angeles, Orange, Riverside, San Bernardino, San Diego, Santa Barbara, and Ventura, which were the subject of the Governor’s disaster proclamations of September 15, 2007, and October 21, 2007, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2008–09 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of those disasters, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.129@RTC195.129.20083864
  | .p195d129 =>
    ["After the county auditor of the eligible county, as described in Section 195.128, has made the applicable certification to the Director of Finance pursuant to that section, the director shall within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.130@RTC195.130.20083865
  | .p195d130 =>
    ["(a) On or before June 30, 2009, the eligible county, as described in Section 195.128, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.129, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.128 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.129, the Controller shall allocate the amount of that excess to that eligible county.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.131@RTC195.131.20083866
  | .p195d131 =>
    ["(a) By October 30, 2008, the auditor of the County of Riverside, which was the subject of the Governor’s proclamation of a state of emergency for the extremely strong and damaging winds that commenced on October 20, 2007, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2008–09 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of those disasters, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.132@RTC195.132.20083867
  | .p195d132 =>
    ["After the county auditor of the eligible county, as described in Section 195.131, has made the applicable certification to the Director of Finance pursuant to that section, the director shall within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.133@RTC195.133.20083868
  | .p195d133 =>
    ["(a) On or before June 30, 2009, the eligible county, as described in Section 195.131, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.132, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.131 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.132, the Controller shall allocate the amount of that excess to that eligible county.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.134@RTC195.134.20083869
  | .p195d134 =>
    ["(a) By September 30, 2009, the auditors of the Counties of Butte, Kern, Mariposa, Mendocino, Monterey, Plumas, Santa Clara, Santa Cruz, Shasta, and Trinity, which were the subject of the Governor’s proclamations of a state of emergency for the wildfires that occurred during May or June 2008, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2008–09 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of those disasters, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.135@RTC195.135.200838610
  | .p195d135 =>
    ["After the county auditor of the eligible county, as described in Section 195.134, has made the applicable certification to the Director of Finance pursuant to that section, the director shall within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.136@RTC195.136.200838611
  | .p195d136 =>
    ["(a) On or before June 30, 2010, the eligible county, as described in Section 195.134, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.135, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.134 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.135, the Controller shall allocate the amount of that excess to that eligible county.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.137@RTC195.137.200838612
  | .p195d137 =>
    ["(a) By September 30, 2009, the auditor of the County of Santa Barbara, which was the subject of the Governor’s proclamation of a state of emergency for wildfires that commenced on July 1, 2008, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2008–09 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of those disasters, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.138@RTC195.138.200838613
  | .p195d138 =>
    ["After the county auditor of the eligible county, as described in Section 195.137, has made the applicable certification to the Director of Finance pursuant to that section, the director shall within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.139@RTC195.139.200838614
  | .p195d139 =>
    ["(a) On or before June 30, 2010, an eligible county, as described in Section 195.137, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.138, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.137 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.138, the Controller shall allocate the amount of that excess to that eligible county.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.140@RTC195.140.200838615
  | .p195d140 =>
    ["(a) By September 30, 2009, the auditor of the County of Inyo, which was the subject of the Governor’s proclamations of a state of emergency for wildfires that commenced on July 6, 2007, and the severe rainstorms that commenced on July 12, 2008, and caused flash floods, landslides, the accumulation of debris, and that washed-out and damaged roads in that county, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2008–09 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.141@RTC195.141.200838616
  | .p195d141 =>
    ["After the county auditor of an eligible county, as described in Section 195.140, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.142@RTC195.142.200838617
  | .p195d142 =>
    ["(a) On or before June 30, 2010, each eligible county, as described in Section 195.140, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.141, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.140 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.141, the Controller shall allocate the amount of that excess to that eligible county.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.143@RTC195.143.200838618
  | .p195d143 =>
    ["(a) By September 30, 2009, the auditor of the County of Humboldt, which was the subject of the Governor’s proclamation of a state of emergency for wildfires that commenced on May 22, 2008, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2008–09 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of those disasters, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.144@RTC195.144.200838619
  | .p195d144 =>
    ["After the county auditor of the eligible county, as described in Section 195.143, has made the applicable certification to the Director of Finance pursuant to that section, the director shall within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.145@RTC195.145.200838620
  | .p195d145 =>
    ["(a) On or before June 30, 2010, an eligible county, as described in Section 195.143, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.144, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.143 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.144, the Controller shall allocate the amount of that excess to that eligible county.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.164@RTC195.164.20104491
  | .p195d164 =>
    ["(a) By October 30, 2010, the auditor of the County of Humboldt, which was the subject of the Governor’s proclamation of a state of emergency for the earthquake that occurred on January 9, 2010, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2009–10 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.165@RTC195.165.20104492
  | .p195d165 =>
    ["After the county auditor of the eligible county, as described in Section 195.164, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.166@RTC195.166.20104493
  | .p195d166 =>
    ["(a) On or before June 30, 2011, an eligible county, as described in Section 195.164, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.165, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.164 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.165, the Controller shall allocate the amount of that excess to that eligible county.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.167@RTC195.167.20104471
  | .p195d167 =>
    ["(a) By October 30, 2010, the auditors of the Counties of Calaveras, Imperial, Los Angeles, Orange, Riverside, San Bernardino, San Francisco, and Siskiyou, which were the subject of the Governor’s proclamations of a state of emergency for the severe winter storms that commenced in January 2010 that caused damage by the severe rainstorms, heavy snows, floods, or mudslides, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2009–10 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of those disasters, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.168@RTC195.168.20104472
  | .p195d168 =>
    ["After the county auditor of the eligible county, as described in Section 195.167, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.169@RTC195.169.20104473
  | .p195d169 =>
    ["(a) On or before June 30, 2011, an eligible county, as described in Section 195.167, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.168, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.167 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.168, the Controller shall allocate the amount of that excess to that eligible county.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.170@RTC195.170.20104612
  | .p195d170 =>
    ["(a) By October 30, 2010, the auditor of the County of Imperial, which was the subject of the Governor’s proclamation of a state of emergency for the earthquake that occurred on April 4, 2010, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2009–10 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.171@RTC195.171.20104613
  | .p195d171 =>
    ["After the county auditor of the eligible county, as described in Section 195.170, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.172@RTC195.172.20104614
  | .p195d172 =>
    ["(a) On or before June 30, 2011, an eligible county, as described in Section 195.170, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.171, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.170 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.171, the Controller shall allocate the amount of that excess to that eligible county.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.176@RTC195.176.201021
  | .p195d176 =>
    ["(a) By October 30, 2011, the auditor of the County of San Mateo, which was the subject of the Governor’s proclamation of a state of emergency for the explosion and fire that occurred on September 9, 2010, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2010–11 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of the explosion and fire, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.177@RTC195.177.201022
  | .p195d177 =>
    ["After the county auditor of the County of San Mateo has made the applicable certification to the Director of Finance pursuant to Section 195.176, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.178@RTC195.178.201023
  | .p195d178 =>
    ["(a) On or before June 30, 2012, the County of San Mateo shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.177, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.176 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by the County of San Mateo in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.177, the Controller shall allocate the amount of that excess to that county.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.2@RTC195.2.1992191
  | .p195d2 =>
    ["In the 1991–92 fiscal year or as soon as possible thereafter during the 1992–93 fiscal year, the county auditor of an eligible county, proclaimed by the Governor to be in a state of disaster as a result of the floods that occurred in California in February 1992, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for that fiscal year resulting from the reassessment of eligible properties by the county assessor pursuant to Section 170, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts), county offices of education, and community college districts."]
  -- CA:195.3@RTC195.3.1992192
  | .p195d3 =>
    ["After the county auditor of an eligible county described in Section 195.2 has made the applicable certification to the Director of Finance pursuant to Section 195.2, the director shall, within 30 days and after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:195.4@RTC195.4.1992193
  | .p195d4 =>
    ["On or before December 31, 1992, each eligible county described in Section 195.2 shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.3, less the actual amount of its property tax revenue lost in the immediately preceding fiscal year on the regular secured and supplemental rolls with respect to eligible properties as a result of the reassessment of those properties pursuant to Section 170, excluding any property tax revenue lost by school districts (other than basic state aid districts), county offices of education, and community college districts. If the amount computed pursuant to this section for an eligible county is less than zero, the Controller shall allocate that amount to the county."]
  -- CA:195.5@RTC195.5.1992201
  | .p195d5 =>
    ["In the 1991–92 fiscal year or as soon as possible thereafter, the county auditor of an eligible county, proclaimed by the Governor to be in a state of disaster as a result of the earthquakes that occurred in California in April 1992, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 1992–93 fiscal year resulting from the reassessment of eligible properties by the county assessor pursuant to Section 170, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts), county offices of education, and community college districts. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.6@RTC195.6.1992202
  | .p195d6 =>
    ["After the county auditor of an eligible county described in Section 195.5 has made the applicable certification to the Director of Finance pursuant to Section 195.5, the director shall, within 30 days and after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:195.7@RTC195.7.1992203
  | .p195d7 =>
    ["On or before December 31, 1993, each eligible county described in Section 195.5 shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.6, less the actual amount of its property tax revenue lost in the 1992–93 fiscal year on the regular secured roll and on the supplemental roll, with respect to eligible properties as a result of the reassessment of those properties pursuant to Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts), county offices of education, and community college districts. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution. If the amount computed pursuant to this section for an eligible county is less than zero, the Controller shall allocate that amount to the county."]
  -- CA:195.71@RTC195.71.1994171
  | .p195d71 =>
    ["In the 1993–94 fiscal year, or as soon as possible thereafter, the county auditor of an eligible county, proclaimed by the Governor to be in a state of disaster as a result of earthquake, aftershock, or any other related casualty that occurred in the Counties of Los Angeles, Orange, and Ventura, on or after January 17 in 1994, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for that fiscal year resulting from the reassessment of eligible properties by the county assessor pursuant to Section 170, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts) and county offices of education. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.72@RTC195.72.1994172
  | .p195d72 =>
    ["After the county auditor of an eligible county, as described in Section 195.71, has made the applicable certification to the Director of Finance pursuant to Section 195.71, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:195.73@RTC195.73.1995101
  | .p195d73 =>
    ["On or before December 31, 1995, each eligible county, as described in Section 195.71, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.71, less the actual amount of its property tax revenue lost in the 1993–94 fiscal year on the regular secured and supplemental rolls with respect to eligible properties as a result of the reassessment of those properties pursuant to Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts) and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the 1993–94 fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.72, the Controller shall allocate the amount of that excess to that eligible county. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.77@RTC195.77.199731
  | .p195d77 =>
    ["In the 1996–97 fiscal year, or as soon as possible thereafter, the county auditor of an eligible county, proclaimed by the Governor to be in a state of disaster as a result of storm, flooding, or any other related casualty that occurred in that county during December 1996 or January 1997, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 1996–97 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts) and county offices of education. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.78@RTC195.78.199732
  | .p195d78 =>
    ["After the county auditor of an eligible county, as described in Section 195.77, has made the applicable certification to the Director of Finance pursuant to that same section, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:195.79@RTC195.79.199733
  | .p195d79 =>
    ["On or before July 1, 1998, each eligible county, as described in Section 195.77, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.78, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.77 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts) and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.78, the Controller shall allocate the amount of that excess to that eligible county. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.80@RTC195.80.19987491
  | .p195d80 =>
    ["In the 1997–98 fiscal year, the county auditor of an eligible county, proclaimed by the Governor to be in a state of disaster as a result of storm, flooding, or any other related casualty that occurred in that county during February 1998, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 1997–98 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts) and county offices of education. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.81@RTC195.81.19987492
  | .p195d81 =>
    ["After the county auditor of an eligible county, as described in Section 195.80, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:195.82@RTC195.82.19987493
  | .p195d82 =>
    ["On or before June 30, 1999, each eligible county, as described in Section 195.80, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.81, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.80 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts) and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.81, the Controller shall allocate the amount of that excess to that eligible county. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.83@RTC195.83.19991651
  | .p195d83 =>
    ["In the 1998–99 fiscal year, the county auditor of an eligible county, proclaimed by the Governor to be in a state of disaster as a result of a freeze or any other related casualty that occurred in that county during the winter of 1998–99, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 1998–99 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts) and county offices of education. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.84@RTC195.84.19991652
  | .p195d84 =>
    ["After the county auditor of an eligible county, as described in Section 195.83, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:195.85@RTC195.85.19991653
  | .p195d85 =>
    ["On or before June 30, 2000, each eligible county, as described in Section 195.83, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.84, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.83 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts) and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.84, the Controller shall allocate the amount of that excess to that eligible county. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.86@RTC195.86.20011581
  | .p195d86 =>
    ["By September 30, 2001, the auditor of the County of Napa, which was the subject of the Governor’s Proclamation of a state of emergency for the earthquake occurring in September 2000, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2000–01 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts) and county offices of education. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.87@RTC195.87.20011582
  | .p195d87 =>
    ["After the county auditor of an eligible county, as described in Section 195.86, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:195.88@RTC195.88.20011583
  | .p195d88 =>
    ["On or before June 30, 2002, each eligible county, as described in Section 195.86, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.87, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.86 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts) and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.87, the Controller shall allocate the amount of that excess to that eligible county. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.89@RTC195.89.20047722
  | .p195d89 =>
    ["By September 30, 2004, the auditors of the Counties of Los Angeles, Riverside, San Bernardino, San Diego, San Luis Obispo, Santa Barbara, and Ventura, which were the subject of the Governor’s Proclamation of a state of emergency for the fires occurring in October and November 2003, for the mudslides occurring in San Bernardino County as a result of those fires, and for the earthquake that occurred in December 2003 in San Luis Obispo County and Santa Barbara County, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2003–04 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts) and county offices of education. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.90@RTC195.90.20047723
  | .p195d90 =>
    ["After the county auditor of an eligible county, as described in Section 195.89, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.91@RTC195.91.20047724
  | .p195d91 =>
    ["On or before June 30, 2005, each eligible county, as described in Section 195.89, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.90, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.89 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts) and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.90, the Controller shall allocate the amount of that excess to that eligible county. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.92@RTC195.92.20056232
  | .p195d92 =>
    ["(a) By September 30, 2005, the auditors of the Counties of Kern, Los Angeles, Santa Barbara, and Ventura, which were the subject of the Governor’s proclamations of a state of emergency for the severe rainstorms that occurred in December 2004, January 2005, February 2005, or March 2005, that caused flash floods, mudslides, the accumulation of debris, and that washed out and damaged roads in those counties, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2004–05 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.93@RTC195.93.20056233
  | .p195d93 =>
    ["After the county auditor of an eligible county, as described in Section 195.92, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.94@RTC195.94.20056234
  | .p195d94 =>
    ["(a) On or before June 30, 2006, each eligible county, as described in Section 195.92, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.93, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.92 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.93, the Controller shall allocate the amount of that excess to that eligible county.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.95@RTC195.95.20056241
  | .p195d95 =>
    ["(a) By September 30, 2005, the Auditor of Shasta County, which was the subject of the Governor’s Proclamation of a state of emergency for the wildfires that occurred in Shasta County during August 2004, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2004–05 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.96@RTC195.96.20056242
  | .p195d96 =>
    ["After the Auditor of Shasta County has made the applicable certification to the Director of Finance pursuant to Section 195.95, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.97@RTC195.97.20056243
  | .p195d97 =>
    ["(a) On or before June 30, 2006, Shasta County shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.96, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.95 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by Shasta County in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.96, the Controller shall allocate the amount of that excess to that county.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.98@RTC195.98.20056222
  | .p195d98 =>
    ["(a) By September 30, 2005, the auditors of the Counties of Orange, Riverside, San Bernardino, and San Diego, which counties were the subject of the Governor’s proclamations of a state of emergency for the severe rainstorms that occurred in December 2004, January 2005, February 2005, or March 2005, that caused flash floods, mudslides, the accumulation of debris, and that washed out and damaged roads in those counties, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 2004-05 fiscal year resulting from the reassessment by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170 of those properties that are eligible properties as a result of that disaster, except that the amount certified shall not include any estimated property tax revenue reductions to school districts, other than basic state aid school districts, and county offices of education.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:195.99@RTC195.99.20056223
  | .p195d99 =>
    ["After the county auditor of an eligible county, as described in Section 195.98, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days."]
  -- CA:195.100@RTC195.100.20056224
  | .p195d100 =>
    ["(a) On or before June 30, 2006, each eligible county, as described in Section 195.98, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 195.99, less the actual amount of its property tax revenue lost on the regular secured and supplemental rolls with respect to those eligible properties described in Section 195.98 as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts, other than basic state aid school districts, and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 195.99, the Controller shall allocate the amount of that excess to that eligible county.",
     "(b) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:196.1@RTC196.1.1992172
  | .p196d1 =>
    ["In the 1991–92 fiscal year or as soon as possible thereafter, the county auditor of an eligible county, proclaimed by the Governor to be in a state of disaster as a result of the riots that occurred in California during April and May 1992, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on the regular secured roll and the supplemental roll for the 1992–93 fiscal year resulting from the reassessment of eligible properties by the county assessor pursuant to Section 170, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts), county offices of education, and community college districts. For purposes of this section, “basic state aid school district” means a school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:196.2@RTC196.2.1992173
  | .p196d2 =>
    ["After the county auditor of an eligible county described in Section 196.1 has made the applicable certification to the Director of Finance pursuant to Section 196.1, the director shall, within 30 days and after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:196.3@RTC196.3.1992174
  | .p196d3 =>
    ["On or before December 31, 1993, each eligible county described in Section 196.1 shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 196.2, less the actual amount of its property tax revenue lost on the regular secured roll and the supplemental roll for the 1992–93 fiscal year, with respect to eligible properties as a result of the reassessment of those properties pursuant to Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts), county offices of education, and community college districts. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution. If the amount computed pursuant to this section for an eligible county is less than zero, the Controller shall allocate that amount to the county."]
  -- CA:196.4@RTC196.4.201347114
  | .p196d4 =>
    ["(a) In the 1991–92 fiscal year, the county auditor of an eligible county, proclaimed by the Governor to be in a state of disaster as a result of the Oakland/Berkeley Fire that occurred in October 1991, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for that fiscal year resulting from the reassessment of eligible properties by the county assessor pursuant to Section 170, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts), county offices of education, and community college districts.",
     "(b) In the 1991–92 fiscal year, the county auditor of an eligible county, proclaimed by the Governor to be in a state of disaster as a result of the Painted Cave Fire that occurred in June 1990, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for the 1990–91 fiscal year resulting from the reassessment of eligible properties by the county assessor pursuant to Section 170, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic aid school districts), county offices of education, and community college districts.",
     "(c) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, as it read on January 1, 2013, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:196.5@RTC196.5.1992153
  | .p196d5 =>
    ["After the county auditor of an eligible county, as described in Section 196.4, has made the applicable certification to the Director of Finance pursuant to Section 196.4, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:196.6@RTC196.6.1992205
  | .p196d6 =>
    ["(a) On or before December 31, 1992, each eligible county, as described in subdivision (a) of Section 196.4, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 196.4, less the actual amount of its property tax revenue lost in the immediately preceding fiscal year on the regular secured and supplemental rolls with respect to eligible properties as a result of the reassessment of those properties pursuant to Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts), county offices of education, and community college districts. If the amount computed pursuant to this subdivision for an eligible county described in this subdivision is less than zero, the Controller shall allocate that amount to the county.",
     "(b) On or before December 31, 1992, each eligible county, as described in subdivision (b) of Section 196.4, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 196.4, less the actual amount of its property tax revenue lost in the 1990–91 fiscal year on the regular secured and supplemental rolls with respect to eligible properties as a result of the reassessment of those properties pursuant to Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts), county offices of education, and community college districts. If the amount computed pursuant to this subdivision for an eligible county as described in this subdivision is less than zero, the Controller shall allocate that amount to the county.",
     "(c) For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:196.61@RTC196.61.19939791
  | .p196d61 =>
    ["In the 1992–93 fiscal year, or as soon as possible thereafter, the county auditor of an eligible county, proclaimed by the Governor to be in a state of disaster as a result of storm, flooding, or any other related casualty that occurred in the Counties of Alpine, Contra Costa, Fresno, Humboldt, Imperial, Lassen, Los Angeles, Madera, Mendocino, Modoc, Monterey, Napa, Orange, Plumas, Riverside, San Bernardino, San Diego, Santa Barbara, Sierra, Siskiyou, Sonoma, Tehama, Trinity, and Tulare, and the City of Fillmore in January 1993, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for that fiscal year resulting from the reassessment of eligible properties by the county assessor pursuant to Section 170, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts), county offices of education, and community college districts. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:196.62@RTC196.62.19939792
  | .p196d62 =>
    ["After the county auditor of an eligible county, as described in Section 196.61, has made the applicable certification to the Director of Finance pursuant to Section 196.61, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:196.63@RTC196.63.19939793
  | .p196d63 =>
    ["On or before December 31, 1993, each eligible county, as described in Section 196.61, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 196.61, less the actual amount of its property tax revenue lost in the immediately preceding fiscal year on the regular secured and supplemental rolls with respect to eligible properties as a result of the reassessment of those properties pursuant to Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts), county offices of education, and community college districts. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution. If the amount computed pursuant to this subdivision for an eligible county described in this subdivision is less than zero, the Controller shall allocate that amount to the county."]
  -- CA:196.65@RTC196.65.19925941
  | .p196d65 =>
    ["In the 1992–93 fiscal year, the county auditor of an eligible county, proclaimed by the Governor to be in a state of disaster as a result of the Fountain Fire that occurred in the County of Shasta or as a result of either of the fires that occurred in the Counties of Calaveras and Trinity in August 1992, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for that fiscal year resulting from the reassessment of eligible properties by the county assessor pursuant to Section 170, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts), county offices of education, and community college districts. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:196.66@RTC196.66.19925942
  | .p196d66 =>
    ["After the county auditor of an eligible county, as described in Section 196.65, has made the applicable certification to the Director of Finance pursuant to Section 196.65, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:196.67@RTC196.67.19925943
  | .p196d67 =>
    ["On or before December 31, 1993, each eligible county, as described in Section 196.65, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 196.65, less the actual amount of its property tax revenue lost in the immediately preceding fiscal year on the regular secured and supplemental rolls with respect to eligible properties as a result of the reassessment of those properties pursuant to Section 170, excluding any property tax revenue lost by school districts (other than basic state and school districts), county offices of education, and community college districts. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution. If the amount computed pursuant to this subdivision for an eligible county described in this subdivision is less than zero, the Controller shall allocate that amount to the county."]
  -- CA:196.7@RTC196.7.1992241
  | .p196d7 =>
    ["In the 1992–93 fiscal year, the county auditor of an eligible county, proclaimed by the Governor to be in a state of disaster as a result of the earthquakes that occurred in the County of San Bernardino in June and July of 1992, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for that fiscal year resulting from the reassessment of eligible properties by the county assessor pursuant to Section 170, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts), county offices of education, and community college districts."]
  -- CA:196.8@RTC196.8.1992242
  | .p196d8 =>
    ["After the county auditor of an eligible county, as described in Section 196.7, has made the applicable certification to the Director of Finance pursuant to Section 196.7, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:196.9@RTC196.9.1992243
  | .p196d9 =>
    ["On or before December 31, 1993, each eligible county, as described in Section 196.7, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 196.7, less the actual amount of its property tax revenue lost in the 1992–93 fiscal year on the regular secured and supplemental rolls with respect to eligible properties as a result of the reassessment of those properties pursuant to Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts), county offices of education, and community college districts. If the amount computed pursuant to this section for an eligible county described in this section is less than zero, the Controller shall allocate that amount to the county."]
  -- CA:196.91@RTC196.91.199551
  | .p196d91 =>
    ["In the 1994–95 fiscal year, or as soon as possible thereafter, the county auditor of an eligible county, proclaimed by the Governor to be in a state of disaster as a result of storm, flooding, or any other related casualty that occurred in the county in 1995, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for that fiscal year resulting from the reassessment of eligible properties by the county assessor pursuant to Section 170, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts) and county offices of education. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:196.92@RTC196.92.199552
  | .p196d92 =>
    ["After the county auditor of an eligible county, as described in Section 196.91, has made the applicable certification to the Director of Finance pursuant to Section 196.91, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:196.93@RTC196.93.199533
  | .p196d9333 =>
    ["On or before December 31, 1995, or as soon as possible thereafter, each eligible county, as described in Section 196.91, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 196.92, less the actual amount of its property tax revenue lost in the immediately preceding fiscal year on the regular secured and supplemental rolls with respect to eligible properties as a result of the reassessment of those properties pursuant to Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts) and county offices of education. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution. If the amount computed pursuant to this subdivision for an eligible county described in this subdivision is less than zero, the Controller shall allocate that amount to the county."]
  -- CA:196.93@RTC196.93.199543
  | .p196d9343 =>
    ["On or before December 31, 1995, or as soon as possible thereafter, each eligible county, as described in Section 196.91, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 196.92, less the actual amount of its property tax revenue lost in the immediately preceding fiscal year on the regular secured and supplemental rolls with respect to eligible properties as a result of the reassessment of those properties pursuant to Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts) and county offices of education. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution. If the amount computed pursuant to this subdivision for an eligible county described in this subdivision is less than zero, the Controller shall allocate that amount to the county."]
  -- CA:196.93@RTC196.93.199553
  | .p196d9353 =>
    ["On or before June 30, 1996, each eligible county, as described in Section 196.91, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 196.92, less the actual amount of its property tax revenue lost in the immediately preceding fiscal year on the regular secured and supplemental rolls with respect to eligible properties as a result of the reassessment of those properties pursuant to Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts) and county offices of education. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution. If the amount computed pursuant to this subdivision for an eligible county described in this subdivision is less than zero, the Controller shall allocate that amount to the county."]
  -- CA:196.94@RTC196.94.1994333
  | .p196d94 =>
    ["In the 1993–94 fiscal year, or as soon as possible thereafter, the county auditor of an eligible county, proclaimed by the Governor to be in a state of disaster as a result of fire or any other related casualty that occurred in the County of Los Angeles, Orange, Riverside, San Bernardino, San Diego, or Ventura, during October or November of 1993, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for that fiscal year resulting from the reassessment of eligible properties by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts) and county offices of education. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:196.95@RTC196.95.1994334
  | .p196d95 =>
    ["After the county auditor of an eligible county, as described in Section 196.94, has made the applicable certification to the Director of Finance pursuant to Section 196.94, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:196.96@RTC196.96.1995102
  | .p196d96 =>
    ["On or before December 31, 1995, each eligible county, as described in Section 196.94, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 196.94, less the actual amount of its property tax revenue lost in the 1993–94 fiscal year on the regular secured and supplemental rolls with respect to eligible properties as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts) and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the 1993–94 fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 196.95, the Controller shall allocate the amount of that excess to that eligible county. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:196.97@RTC196.97.199412451
  | .p196d97 =>
    ["In the 1994–95 fiscal year, or as soon as possible thereafter, the county auditor of an eligible county, proclaimed by the Governor to be in a state of disaster as a result of fire or any other related casualty that occurred in the County of San Luis Obispo during August of 1994, shall certify to the Director of Finance an estimate of the total amount of the reduction in property tax revenues on both the regular secured roll and the supplemental roll for that fiscal year resulting from the reassessment of eligible properties by the county assessor pursuant to paragraph (1) of subdivision (a) of Section 170, except that the amount certified shall not include any estimated property tax revenue reductions to school districts (other than basic state aid school districts) and county offices of education. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- CA:196.98@RTC196.98.199412452
  | .p196d98 =>
    ["After the county auditor of an eligible county, as described in Section 196.97, has made the applicable certification to the Director of Finance pursuant to Section 196.97, the director shall, within 30 days after verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:196.99@RTC196.99.199412453
  | .p196d99 =>
    ["On or before December 31, 1995, each eligible county, as described in Section 196.97, shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount allocated to it by the Controller pursuant to Section 196.97, less the actual amount of its property tax revenue lost in the immediately preceding fiscal year on the regular secured and supplemental rolls with respect to eligible properties as a result of the reassessment of those properties pursuant to paragraph (1) of subdivision (a) of Section 170, excluding any property tax revenue lost by school districts (other than basic state aid school districts) and county offices of education. If the actual amount of property tax revenue lost by an eligible county in the immediately preceding fiscal year, as described and limited in the preceding sentence, exceeds the amount allocated by the Controller to that county pursuant to Section 196.98, the Controller shall allocate the amount of that excess to that eligible county. For purposes of this section, “basic state aid school district” means any school district that does not receive a state apportionment pursuant to subdivision (h) of Section 42238 of the Education Code, but receives from the state only a basic apportionment pursuant to Section 6 of Article IX of the California Constitution."]
  -- US:165@GPO2024
  | .beforeWagers =>
    ["(a) General rule",
     "There shall be allowed as a deduction any loss sustained during the taxable year and not compensated for by insurance or otherwise.",
     "(b) Amount of deduction",
     "For purposes of subsection (a), the basis for determining the amount of the deduction for any loss shall be the adjusted basis provided in section 1011 for determining the loss from the sale or other disposition of property.",
     "(c) Limitation on losses of individuals",
     "In the case of an individual, the deduction under subsection (a) shall be limited to—",
     "(1) losses incurred in a trade or business;",
     "(2) losses incurred in any transaction entered into for profit, though not connected with a trade or business; and",
     "(3) except as provided in subsection (h), losses of property not connected with a trade or business or a transaction entered into for profit, if such losses arise from fire, storm, shipwreck, or other casualty, or from theft.",
     "(d) Wagering losses",
     "Losses from wagering transactions shall be allowed only to the extent of the gains from such transactions. For purposes of the preceding sentence, in the case of taxable years beginning after December 31, 2017, and before January 1, 2026, the term \"losses from wagering transactions\" includes any deduction otherwise allowable under this chapter incurred in carrying on any wagering transaction.",
     "(e) Theft losses",
     "For purposes of subsection (a), any loss arising from theft shall be treated as sustained during the taxable year in which the taxpayer discovers such loss.",
     "(f) Capital losses",
     "Losses from sales or exchanges of capital assets shall be allowed only to the extent allowed in sections 1211 and 1212.",
     "(g) Worthless securities",
     "(1) General rule",
     "If any security which is a capital asset becomes worthless during the taxable year, the loss resulting therefrom shall, for purposes of this subtitle, be treated as a loss from the sale or exchange, on the last day of the taxable year, of a capital asset.",
     "(2) Security defined",
     "For purposes of this subsection, the term \"security\" means—",
     "(A) a share of stock in a corporation;",
     "(B) a right to subscribe for, or to receive, a share of stock in a corporation; or",
     "(C) a bond, debenture, note, or certificate, or other evidence of indebtedness, issued by a corporation or by a government or political subdivision thereof, with interest coupons or in registered form.",
     "(3) Securities in affiliated corporation",
     "For purposes of paragraph (1), any security in a corporation affiliated with a taxpayer which is a domestic corporation shall not be treated as a capital asset. For purposes of the preceding sentence, a corporation shall be treated as affiliated with the taxpayer only if—",
     "(A) the taxpayer owns directly stock in such corporation meeting the requirements of section 1504(a)(2), and",
     "(B) more than 90 percent of the aggregate of its gross receipts for all taxable years has been from sources other than royalties, rents (except rents derived from rental of properties to employees of the corporation in the ordinary course of its operating business), dividends, interest (except interest received on deferred purchase price of operating assets sold), annuities, and gains from sales or exchanges of stocks and securities.",
     "In computing gross receipts for purposes of the preceding sentence, gross receipts from sales or exchanges of stocks and securities shall be taken into account only to the extent of gains therefrom.",
     "(h) Treatment of casualty gains and losses",
     "(1) Dollar limitation per casualty",
     "Any loss of an individual described in subsection (c)(3) shall be allowed only to the extent that the amount of the loss to such individual arising from each casualty, or from each theft, exceeds $500 ($100 for taxable years beginning after December 31, 2009).",
     "(2) Net casualty loss allowed only to the extent it exceeds 10 percent of adjusted gross income",
     "(A) In general",
     "If the personal casualty losses for any taxable year exceed the personal casualty gains for such taxable year, such losses shall be allowed for the taxable year only to the extent of the sum of—",
     "(i) the amount of the personal casualty gains for the taxable year, plus",
     "(ii) so much of such excess as exceeds 10 percent of the adjusted gross income of the individual.",
     "(B) Special rule where personal casualty gains exceed personal casualty losses",
     "If the personal casualty gains for any taxable year exceed the personal casualty losses for such taxable year—",
     "(i) all such gains shall be treated as gains from sales or exchanges of capital assets, and",
     "(ii) all such losses shall be treated as losses from sales or exchanges of capital assets.",
     "(3) Definitions of personal casualty gain and personal casualty loss",
     "For purposes of this subsection—",
     "(A) Personal casualty gain",
     "The term \"personal casualty gain\" means the recognized gain from any involuntary conversion of property which is described in subsection (c)(3) arising from fire, storm, shipwreck, or other casualty, or from theft.",
     "(B) Personal casualty loss",
     "The term \"personal casualty loss\" means any loss described in subsection (c)(3). For purposes of paragraph (2), the amount of any personal casualty loss shall be determined after the application of paragraph (1).",
     "(4) Special rules",
     "(A) Personal casualty losses allowable in computing adjusted gross income to the extent of personal casualty gains",
     "In any case to which paragraph (2)(A) applies, the deduction for personal casualty losses for any taxable year shall be treated as a deduction allowable in computing adjusted gross income to the extent such losses do not exceed the personal casualty gains for the taxable year.",
     "(B) Joint returns",
     "For purposes of this subsection, a husband and wife making a joint return for the taxable year shall be treated as 1 individual.",
     "(C) Determination of adjusted gross income in case of estates and trusts",
     "For purposes of paragraph (2), the adjusted gross income of an estate or trust shall be computed in the same manner as in the case of an individual, except that the deductions for costs paid or incurred in connection with the administration of the estate or trust shall be treated as allowable in arriving at adjusted gross income.",
     "(D) Coordination with estate tax",
     "No loss described in subsection (c)(3) shall be allowed if, at the time of filing the return, such loss has been claimed for estate tax purposes in the estate tax return.",
     "(E) Claim required to be filed in certain cases",
     "Any loss of an individual described in subsection (c)(3) to the extent covered by insurance shall be taken into account under this section only if the individual files a timely insurance claim with respect to such loss.",
     "(5) Limitation for taxable years 2018 through 2025",
     "(A) In general",
     "In the case of an individual, except as provided in subparagraph (B), any personal casualty loss which (but for this paragraph) would be deductible in a taxable year beginning after December 31, 2017, and before January 1, 2026, shall be allowed as a deduction under subsection (a) only to the extent it is attributable to a Federally declared disaster (as defined in subsection (i)(5)).",
     "(B) Exception related to personal casualty gains",
     "If a taxpayer has personal casualty gains for any taxable year to which subparagraph (A) applies—",
     "(i) subparagraph (A) shall not apply to the portion of the personal casualty loss not attributable to a Federally declared disaster (as so defined) to the extent such loss does not exceed such gains, and",
     "(ii) in applying paragraph (2) for purposes of subparagraph (A) to the portion of personal casualty loss which is so attributable to such a disaster, the amount of personal casualty gains taken into account under paragraph (2)(A) shall be reduced by the portion of such gains taken into account under clause (i).",
     "(i) Disaster losses",
     "(1) Election to take deduction for preceding year",
     "Notwithstanding the provisions of subsection (a), any loss occurring in a disaster area and attributable to a federally declared disaster may, at the election of the taxpayer, be taken into account for the taxable year immediately preceding the taxable year in which the disaster occurred.",
     "(2) Year of loss",
     "If an election is made under this subsection, the casualty resulting in the loss shall be treated for purposes of this title as having occurred in the taxable year for which the deduction is claimed.",
     "(3) Amount of loss",
     "The amount of the loss taken into account in the preceding taxable year by reason of paragraph (1) shall not exceed the uncompensated amount determined on the basis of the facts existing at the date the taxpayer claims the loss.",
     "(4) Use of disaster loan appraisals to establish amount of loss",
     "Nothing in this title shall be construed to prohibit the Secretary from prescribing regulations or other guidance under which an appraisal for the purpose of obtaining a loan of Federal funds or a loan guarantee from the Federal Government as a result of a federally declared disaster may be used to establish the amount of any loss described in paragraph (1) or (2).",
     "(5) Federally declared disasters",
     "For purposes of this subsection—",
     "(A) In general",
     "The term \"Federally 1 declared disaster\" means any disaster subsequently determined by the President of the United States to warrant assistance by the Federal Government under the Robert T. Stafford Disaster Relief and Emergency Assistance Act.",
     "(B) Disaster area",
     "The term \"disaster area\" means the area so determined to warrant such assistance.",
     "(j) Denial of deduction for losses on certain obligations not in registered form",
     "(1) In general",
     "Nothing in subsection (a) or in any other provision of law shall be construed to provide a deduction for any loss sustained on any registration-required obligation unless such obligation is in registered form (or the issuance of such obligation was subject to tax under section 4701).",
     "(2) Definitions",
     "For purposes of this subsection—",
     "(A) Registration-required obligation",
     "The term \"registration-required obligation\" has the meaning given to such term by section 163(f)(2).",
     "(B) Registered form",
     "The term \"registered form\" has the same meaning as when used in section 163(f).",
     "(3) Exceptions",
     "The Secretary may, by regulations, provide that this subsection and section 1287 shall not apply with respect to obligations held by any person if—",
     "(A) such person holds such obligations in connection with a trade or business outside the United States,",
     "(B) such person holds such obligations as a broker dealer (registered under Federal or State law) for sale to customers in the ordinary course of his trade or business,",
     "(C) such person complies with reporting requirements with respect to ownership, transfers, and payments as the Secretary may require, or",
     "(D) such person promptly surrenders the obligation to the issuer for the issuance of a new obligation in registered form,",
     "but only if such obligations are held under arrangements provided in regulations or otherwise which are designed to assure that such obligations are not delivered to any United States person other than a person described in subparagraph (A), (B), or (C).",
     "(k) Treatment as disaster loss where taxpayer ordered to demolish or relocate residence in disaster area because of disaster",
     "In the case of a taxpayer whose residence is located in an area which has been determined by the President of the United States to warrant assistance by the Federal Government under the Robert T. Stafford Disaster Relief and Emergency Assistance Act, if—",
     "(1) not later than the 120th day after the date of such determination, the taxpayer is ordered, by the government of the State or any political subdivision thereof in which such residence is located, to demolish or relocate such residence, and",
     "(2) the residence has been rendered unsafe for use as a residence by reason of the disaster,",
     "any loss attributable to such disaster shall be treated as a loss which arises from a casualty and which is described in subsection (i).",
     "(l) Treatment of certain losses in insolvent financial institutions",
     "(1) In general",
     "If—",
     "(A) as of the close of the taxable year, it can reasonably be estimated that there is a loss on a qualified individual's deposit in a qualified financial institution, and",
     "(B) such loss is on account of the bankruptcy or insolvency of such institution,",
     "then the taxpayer may elect to treat the amount so estimated as a loss described in subsection (c)(3) incurred during the taxable year.",
     "(2) Qualified individual defined",
     "For purposes of this subsection, the term \"qualified individual\" means any individual, except an individual—",
     "(A) who owns at least 1 percent in value of the outstanding stock of the qualified financial institution,",
     "(B) who is an officer of the qualified financial institution,",
     "(C) who is a sibling (whether by the whole or half blood), spouse, aunt, uncle, nephew, niece, ancestor, or lineal descendant of an individual described in subparagraph (A) or (B), or",
     "(D) who otherwise is a related person (as defined in section 267(b)) with respect to an individual described in subparagraph (A) or (B).",
     "(3) Qualified financial institution",
     "For purposes of this subsection, the term \"qualified financial institution\" means—",
     "(A) any bank (as defined in section 581),",
     "(B) any institution described in section 591,",
     "(C) any credit union the deposits or accounts in which are insured under Federal or State law or are protected or guaranteed under State law, or",
     "(D) any similar institution chartered and supervised under Federal or State law.",
     "(4) Deposit",
     "For purposes of this subsection, the term \"deposit\" means any deposit, withdrawable account, or withdrawable or repurchasable share.",
     "(5) Election to treat as ordinary loss",
     "(A) In general",
     "In lieu of any election under paragraph (1), the taxpayer may elect to treat the amount referred to in paragraph (1) for the taxable year as an ordinary loss described in subsection (c)(2) incurred during the taxable year.",
     "(B) Limitations",
     "(i) Deposit may not be federally insured",
     "No election may be made under subparagraph (A) with respect to any loss on a deposit in a qualified financial institution if part or all of such deposit is insured under Federal law.",
     "(ii) Dollar limitation",
     "With respect to each financial institution, the aggregate amount of losses attributable to deposits in such financial institution to which an election under subparagraph (A) may be made by the taxpayer for any taxable year shall not exceed $20,000 ($10,000 in the case of a separate return by a married individual). The limitation of the preceding sentence shall be reduced by the amount of any insurance proceeds under any State law which can reasonably be expected to be received with respect to losses on deposits in such institution.",
     "(6) Election",
     "Any election by the taxpayer under this subsection for any taxable year—",
     "(A) shall apply to all losses for such taxable year of the taxpayer on deposits in the institution with respect to which such election was made, and",
     "(B) may be revoked only with the consent of the Secretary.",
     "(7) Coordination with section 166",
     "Section 166 shall not apply to any loss to which an election under this subsection applies.",
     "(m) Cross references",
     "(1) For special rule for banks with respect to worthless securities, see section 582.",
     "(2) For disallowance of deduction for worthlessness of securities to which subsection (g)(2)(C) applies, if issued by a political party or similar organization, see section 271.",
     "(3) For special rule for losses on stock in a small business investment company, see section 1242.",
     "(4) For special rule for losses of a small business investment company, see section 1243.",
     "(5) For special rule for losses on small business stock, see section 1244."]
  -- US:165@GPO2014
  | .stateWagers =>
    ["(a) General rule",
     "There shall be allowed as a deduction any loss sustained during the taxable year and not compensated for by insurance or otherwise.",
     "(b) Amount of deduction",
     "For purposes of subsection (a), the basis for determining the amount of the deduction for any loss shall be the adjusted basis provided in section 1011 for determining the loss from the sale or other disposition of property.",
     "(c) Limitation on losses of individuals",
     "In the case of an individual, the deduction under subsection (a) shall be limited to—",
     "(1) losses incurred in a trade or business;",
     "(2) losses incurred in any transaction entered into for profit, though not connected with a trade or business; and",
     "(3) except as provided in subsection (h), losses of property not connected with a trade or business or a transaction entered into for profit, if such losses arise from fire, storm, shipwreck, or other casualty, or from theft.",
     "(d) Wagering losses",
     "Losses from wagering transactions shall be allowed only to the extent of the gains from such transactions.",
     "(e) Theft losses",
     "For purposes of subsection (a), any loss arising from theft shall be treated as sustained during the taxable year in which the taxpayer discovers such loss.",
     "(f) Capital losses",
     "Losses from sales or exchanges of capital assets shall be allowed only to the extent allowed in sections 1211 and 1212.",
     "(g) Worthless securities",
     "(1) General rule",
     "If any security which is a capital asset becomes worthless during the taxable year, the loss resulting therefrom shall, for purposes of this subtitle, be treated as a loss from the sale or exchange, on the last day of the taxable year, of a capital asset.",
     "(2) Security defined",
     "For purposes of this subsection, the term \"security\" means—",
     "(A) a share of stock in a corporation;",
     "(B) a right to subscribe for, or to receive, a share of stock in a corporation; or",
     "(C) a bond, debenture, note, or certificate, or other evidence of indebtedness, issued by a corporation or by a government or political subdivision thereof, with interest coupons or in registered form.",
     "(3) Securities in affiliated corporation",
     "For purposes of paragraph (1), any security in a corporation affiliated with a taxpayer which is a domestic corporation shall not be treated as a capital asset. For purposes of the preceding sentence, a corporation shall be treated as affiliated with the taxpayer only if—",
     "(A) the taxpayer owns directly stock in such corporation meeting the requirements of section 1504(a)(2), and",
     "(B) more than 90 percent of the aggregate of its gross receipts for all taxable years has been from sources other than royalties, rents (except rents derived from rental of properties to employees of the corporation in the ordinary course of its operating business), dividends, interest (except interest received on deferred purchase price of operating assets sold), annuities, and gains from sales or exchanges of stocks and securities.",
     "In computing gross receipts for purposes of the preceding sentence, gross receipts from sales or exchanges of stocks and securities shall be taken into account only to the extent of gains therefrom.",
     "(h) Treatment of casualty gains and losses",
     "(1) Dollar limitation per casualty",
     "Any loss of an individual described in subsection (c)(3) shall be allowed only to the extent that the amount of the loss to such individual arising from each casualty, or from each theft, exceeds $500 ($100 for taxable years beginning after December 31, 2009).",
     "(2) Net casualty loss allowed only to the extent it exceeds 10 percent of adjusted gross income",
     "(A) In general",
     "If the personal casualty losses for any taxable year exceed the personal casualty gains for such taxable year, such losses shall be allowed for the taxable year only to the extent of the sum of—",
     "(i) the amount of the personal casualty gains for the taxable year, plus",
     "(ii) so much of such excess as exceeds 10 percent of the adjusted gross income of the individual.",
     "(B) Special rule where personal casualty gains exceed personal casualty losses",
     "If the personal casualty gains for any taxable year exceed the personal casualty losses for such taxable year—",
     "(i) all such gains shall be treated as gains from sales or exchanges of capital assets, and",
     "(ii) all such losses shall be treated as losses from sales or exchanges of capital assets.",
     "(3) Definitions of personal casualty gain and personal casualty loss",
     "For purposes of this subsection—",
     "(A) Personal casualty gain",
     "The term \"personal casualty gain\" means the recognized gain from any involuntary conversion of property which is described in subsection (c)(3) arising from fire, storm, shipwreck, or other casualty, or from theft.",
     "(B) Personal casualty loss",
     "The term \"personal casualty loss\" means any loss described in subsection (c)(3). For purposes of paragraph (2), the amount of any personal casualty loss shall be determined after the application of paragraph (1).",
     "(4) Special rules",
     "(A) Personal casualty losses allowable in computing adjusted gross income to the extent of personal casualty gains",
     "In any case to which paragraph (2)(A) applies, the deduction for personal casualty losses for any taxable year shall be treated as a deduction allowable in computing adjusted gross income to the extent such losses do not exceed the personal casualty gains for the taxable year.",
     "(B) Joint returns",
     "For purposes of this subsection, a husband and wife making a joint return for the taxable year shall be treated as 1 individual.",
     "(C) Determination of adjusted gross income in case of estates and trusts",
     "For purposes of paragraph (2), the adjusted gross income of an estate or trust shall be computed in the same manner as in the case of an individual, except that the deductions for costs paid or incurred in connection with the administration of the estate or trust shall be treated as allowable in arriving at adjusted gross income.",
     "(D) Coordination with estate tax",
     "No loss described in subsection (c)(3) shall be allowed if, at the time of filing the return, such loss has been claimed for estate tax purposes in the estate tax return.",
     "(E) Claim required to be filed in certain cases",
     "Any loss of an individual described in subsection (c)(3) to the extent covered by insurance shall be taken into account under this section only if the individual files a timely insurance claim with respect to such loss.",
     "(i) Disaster losses",
     "(1) Election to take deduction for preceding year",
     "Notwithstanding the provisions of subsection (a), any loss occurring in a disaster area and attributable to a federally declared disaster may, at the election of the taxpayer, be taken into account for the taxable year immediately preceding the taxable year in which the disaster occurred.",
     "(2) Year of loss",
     "If an election is made under this subsection, the casualty resulting in the loss shall be treated for purposes of this title as having occurred in the taxable year for which the deduction is claimed.",
     "(3) Amount of loss",
     "The amount of the loss taken into account in the preceding taxable year by reason of paragraph (1) shall not exceed the uncompensated amount determined on the basis of the facts existing at the date the taxpayer claims the loss.",
     "(4) Use of disaster loan appraisals to establish amount of loss",
     "Nothing in this title shall be construed to prohibit the Secretary from prescribing regulations or other guidance under which an appraisal for the purpose of obtaining a loan of Federal funds or a loan guarantee from the Federal Government as a result of a federally declared disaster may be used to establish the amount of any loss described in paragraph (1) or (2).",
     "(5) Federally declared disasters",
     "For purposes of this subsection—",
     "(A) In general",
     "The term \"Federally 1 declared disaster\" means any disaster subsequently determined by the President of the United States to warrant assistance by the Federal Government under the Robert T. Stafford Disaster Relief and Emergency Assistance Act.",
     "(B) Disaster area",
     "The term \"disaster area\" means the area so determined to warrant such assistance.",
     "(j) Denial of deduction for losses on certain obligations not in registered form",
     "(1) In general",
     "Nothing in subsection (a) or in any other provision of law shall be construed to provide a deduction for any loss sustained on any registration-required obligation unless such obligation is in registered form (or the issuance of such obligation was subject to tax under section 4701).",
     "(2) Definitions",
     "For purposes of this subsection—",
     "(A) Registration-required obligation",
     "The term \"registration-required obligation\" has the meaning given to such term by section 163(f)(2).",
     "(B) Registered form",
     "The term \"registered form\" has the same meaning as when used in section 163(f).",
     "(3) Exceptions",
     "The Secretary may, by regulations, provide that this subsection and section 1287 shall not apply with respect to obligations held by any person if—",
     "(A) such person holds such obligations in connection with a trade or business outside the United States,",
     "(B) such person holds such obligations as a broker dealer (registered under Federal or State law) for sale to customers in the ordinary course of his trade or business,",
     "(C) such person complies with reporting requirements with respect to ownership, transfers, and payments as the Secretary may require, or",
     "(D) such person promptly surrenders the obligation to the issuer for the issuance of a new obligation in registered form,",
     "but only if such obligations are held under arrangements provided in regulations or otherwise which are designed to assure that such obligations are not delivered to any United States person other than a person described in subparagraph (A), (B), or (C).",
     "(k) Treatment as disaster loss where taxpayer ordered to demolish or relocate residence in disaster area because of disaster",
     "In the case of a taxpayer whose residence is located in an area which has been determined by the President of the United States to warrant assistance by the Federal Government under the Robert T. Stafford Disaster Relief and Emergency Assistance Act, if—",
     "(1) not later than the 120th day after the date of such determination, the taxpayer is ordered, by the government of the State or any political subdivision thereof in which such residence is located, to demolish or relocate such residence, and",
     "(2) the residence has been rendered unsafe for use as a residence by reason of the disaster,",
     "any loss attributable to such disaster shall be treated as a loss which arises from a casualty and which is described in subsection (i).",
     "(l) Treatment of certain losses in insolvent financial institutions",
     "(1) In general",
     "If—",
     "(A) as of the close of the taxable year, it can reasonably be estimated that there is a loss on a qualified individual's deposit in a qualified financial institution, and",
     "(B) such loss is on account of the bankruptcy or insolvency of such institution,",
     "then the taxpayer may elect to treat the amount so estimated as a loss described in subsection (c)(3) incurred during the taxable year.",
     "(2) Qualified individual defined",
     "For purposes of this subsection, the term \"qualified individual\" means any individual, except an individual—",
     "(A) who owns at least 1 percent in value of the outstanding stock of the qualified financial institution,",
     "(B) who is an officer of the qualified financial institution,",
     "(C) who is a sibling (whether by the whole or half blood), spouse, aunt, uncle, nephew, niece, ancestor, or lineal descendant of an individual described in subparagraph (A) or (B), or",
     "(D) who otherwise is a related person (as defined in section 267(b)) with respect to an individual described in subparagraph (A) or (B).",
     "(3) Qualified financial institution",
     "For purposes of this subsection, the term \"qualified financial institution\" means—",
     "(A) any bank (as defined in section 581),",
     "(B) any institution described in section 591,",
     "(C) any credit union the deposits or accounts in which are insured under Federal or State law or are protected or guaranteed under State law, or",
     "(D) any similar institution chartered and supervised under Federal or State law.",
     "(4) Deposit",
     "For purposes of this subsection, the term \"deposit\" means any deposit, withdrawable account, or withdrawable or repurchasable share.",
     "(5) Election to treat as ordinary loss",
     "(A) In general",
     "In lieu of any election under paragraph (1), the taxpayer may elect to treat the amount referred to in paragraph (1) for the taxable year as an ordinary loss described in subsection (c)(2) incurred during the taxable year.",
     "(B) Limitations",
     "(i) Deposit may not be federally insured",
     "No election may be made under subparagraph (A) with respect to any loss on a deposit in a qualified financial institution if part or all of such deposit is insured under Federal law.",
     "(ii) Dollar limitation",
     "With respect to each financial institution, the aggregate amount of losses attributable to deposits in such financial institution to which an election under subparagraph (A) may be made by the taxpayer for any taxable year shall not exceed $20,000 ($10,000 in the case of a separate return by a married individual). The limitation of the preceding sentence shall be reduced by the amount of any insurance proceeds under any State law which can reasonably be expected to be received with respect to losses on deposits in such institution.",
     "(6) Election",
     "Any election by the taxpayer under this subsection for any taxable year—",
     "(A) shall apply to all losses for such taxable year of the taxpayer on deposits in the institution with respect to which such election was made, and",
     "(B) may be revoked only with the consent of the Secretary.",
     "(7) Coordination with section 166",
     "Section 166 shall not apply to any loss to which an election under this subsection applies.",
     "(m) Cross references",
     "(1) For special rule for banks with respect to worthless securities, see section 582.",
     "(2) For disallowance of deduction for worthlessness of securities to which subsection (g)(2)(C) applies, if issued by a political party or similar organization, see section 271.",
     "(3) For special rule for losses on stock in a small business investment company, see section 1242.",
     "(4) For special rule for losses of a small business investment company, see section 1243.",
     "(5) For special rule for losses on small business stock, see section 1244."]
end TaxLaw.DamageLaw
