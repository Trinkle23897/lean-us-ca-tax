import TaxLaw.AnnualCompanyExceptions
namespace TaxLaw.EnterpriseLaw
open Lean
-- The independent importer must prove equality of every paragraph.
inductive Code where
  | federal
  | otherUS
  | blended
  | insurer
  | foreign
  | grouped
  | regulations
  | referrals
  | allowance
  | connections
  | buying
  | holdings
  | exhibition
  | lessThanYear
  | inactive
  | franchise
  | operating
  | operatingEnd
  | minimumTax
  | specialProperty
  | ordinaryCorrection
  | remission
  | bank
  | otherLevies
  | lender
  | lenderPeriod
  | lenderEnd
  | bankRate
  | receipts
  | lenderCorrection
  | filing
  | lastPeriod
  | financialLast
  | maxRate
  | advice
  | source
  | subtract
  | shifting
  | yearMix
  deriving DecidableEq,Repr,ToJson,FromJson
def Code.words : Code → List String
  -- US:11
  | .federal => (Imposition.wording "US:11" .company).map Prod.snd
  -- US:12
  | .otherUS => 
    ["For tax on the unrelated business income of certain charitable and other corporations exempt from tax under this chapter, see section 511.",
     "For accumulated earnings tax and personal holding company tax, see parts I and II of subchapter G (sec. 531 and following).",
     "For doubling of tax on corporations of certain foreign countries, see section 891.",
     "For rate of withholding in case of foreign corporations, see section 1442.",
     "For alternative minimum tax, see section 55."]
  -- US:15
  | .blended => 
    ["If any rate of tax imposed by this chapter changes, and if the taxable year includes the effective date of the change (unless that date is the first day of the taxable year), then—",
     "tentative taxes shall be computed by applying the rate for the period before the effective date of the change, and the rate for the period on and after such date, to the taxable income for the entire taxable year; and",
     "the tax for such taxable year shall be the sum of that proportion of each tentative tax which the number of days in each period bears to the number of days in the entire taxable year.",
     "For purposes of subsection (a)—",
     "if a tax is repealed, the repeal shall be considered a change of rate; and",
     "the rate for the period after the repeal shall be zero.",
     "For purposes of subsections (a) and (b)—",
     "if the rate changes for taxable years “beginning after” or “ending after” a certain date, the following day shall be considered the effective date of the change; and",
     "if a rate changes for taxable years “beginning on or after” a certain date, that date shall be considered the effective date of the change.",
     "This section shall not apply to any change in rates under subsection (f) of section 1 (relating to adjustments in tax tables so that inflation will not result in tax increases).",
     "If the change referred to in subsection (a) involves a change in the highest rate of tax imposed by section 1 or 11(b), any reference in this chapter to such highest rate (other than in a provision imposing a tax by reference to such rate) shall be treated as a reference to the weighted average of the highest rates before and after the change determined on the basis of the respective portions of the taxable year before the date of the change and on or after the date of the change.",
     "This section shall not apply to any change in rates under subsection (i) of section 1 (relating to rate reductions after 2000)."]
  -- US:594
  | .insurer => 
    ["In the case of a mutual savings bank not having capital stock represented by shares, authorized under State law to engage in the business of issuing life insurance contracts, and which conducts a life insurance business in a separate department the accounts of which are maintained separately from the other accounts of the mutual savings bank, there shall be imposed in lieu of the tax imposed by section 11, a tax consisting of the sum of the partial taxes determined under paragraphs (1) and (2):",
     "A partial tax computed on the taxable income determined without regard to any items of gross income or deductions properly allocable to the business of the life insurance department, at the rates and in the manner as if this section had not been enacted; and",
     "a partial tax computed on the income of the life insurance department determined without regard to any items of gross income or deductions not properly allocable to such department, at the rates and in the manner provided in subchapter L (sec. 801 and following) with respect to life insurance companies.",
     "Subsection (a) shall apply only if the life insurance department would, if it were treated as a separate corporation, qualify as a life insurance company under section 816."]
  -- US:882
  | .foreign => 
    ["A foreign corporation engaged in trade or business within the United States during the taxable year shall be taxable as provided in section 11, 55, or 59A, 1 1 So in original. The comma probably should not appear. on its taxable income which is effectively connected with the conduct of a trade or business within the United States.",
     "In determining taxable income for purposes of paragraph (1), gross income includes only gross income which is effectively connected with the conduct of a trade or business within the United States.",
     "For special tax treatment of gain or loss from the disposition by a foreign corporation of a United States real property interest, see section 897.",
     "In the case of a foreign corporation, except where the context clearly indicates otherwise, gross income includes only—",
     "gross income which is derived from sources within the United States and which is not effectively connected with the conduct of a trade or business within the United States, and",
     "gross income which is effectively connected with the conduct of a trade or business within the United States.",
     "In the case of a foreign corporation, the deductions shall be allowed only for purposes of subsection (a) and (except as provided by subparagraph (B)) only if and to the extent that they are connected with income which is effectively connected with the conduct of a trade or business within the United States; and the proper apportionment and allocation of the deductions for this purpose shall be determined as provided in regulations prescribed by the Secretary.",
     "The deduction for charitable contributions and gifts provided by section 170 shall be allowed whether or not connected with income which is effectively connected with the conduct of a trade or business within the United States.",
     "A foreign corporation shall receive the benefit of the deductions and credits allowed to it in this subtitle only by filing or causing to be filed with the Secretary a true and accurate return, in the manner prescribed in subtitle F, including therein all the information which the Secretary may deem necessary for the calculation of such deductions and credits. The preceding sentence shall not apply for purposes of the tax imposed by section 541 (relating to personal holding company tax), and shall not be construed to deny the credit provided by section 33 for tax withheld at source or the credit provided by section 34 for certain uses of gasoline.",
     "Except as provided by section 906, foreign corporations shall not be allowed the credit against the tax for taxes of foreign countries and possessions of the United States allowed by section 901.",
     "For rule that certain foreign taxes are not to be taken into account in determining deduction or credit, see section 906(b)(1).",
     "A foreign corporation which during the taxable year derives any income—",
     "from real property located in the United States, or from any interest in such real property, including (i) gains from the sale or exchange of real property or an interest therein, (ii) rents or royalties from mines, wells, or other natural deposits, and (iii) gains described in section 631(b) or (c), and",
     "which, but for this subsection, would not be treated as income effectively connected with the conduct of a trade or business within the United States,",
     "may elect for such taxable year to treat all such income as income which is effectively connected with the conduct of a trade or business within the United States. In such case, such income shall be taxable as provided in subsection (a)(1) whether or not such corporation is engaged in trade or business within the United States during the taxable year. An election under this paragraph for any taxable year shall remain in effect for all subsequent taxable years, except that it may be revoked with the consent of the Secretary with respect to any taxable year.",
     "Paragraphs (2) and (3) of section 871(d) shall apply in respect of elections under this subsection in the same manner and to the same extent as they apply in respect of elections under section 871(d).",
     "In the case of a corporation created or organized in, or under the law of, a possession of the United States which is carrying on the banking business in a possession of the United States, interest on obligations of the United States which is not portfolio interest (as defined in section 881(c)(2)) shall—",
     "for purposes of this subpart, be treated as income which is effectively connected with the conduct of a trade or business within the United States, and",
     "shall be taxable as provided in subsection (a)(1) whether or not such corporation is engaged in trade or business within the United States during the taxable year.",
     "If any foreign corporation has no office or place of business in the United States but has an agent in the United States, the return required under section 6012 shall be made by the agent."]
  -- US:1501
  | .grouped => 
    ["An affiliated group of corporations shall, subject to the provisions of this chapter, have the privilege of making a consolidated return with respect to the income tax imposed by chapter 1 for the taxable year in lieu of separate returns. The making of a consolidated return shall be upon the condition that all corporations which at any time during the taxable year have been members of the affiliated group consent to all the consolidated return regulations prescribed under section 1502 prior to the last day prescribed by law for the filing of such return. The making of a consolidated return shall be considered as such consent. In the case of a corporation which is a member of the affiliated group for a fractional part of the year, the consolidated return shall include the income of such corporation for such part of the year as it is a member of the affiliated group."]
  -- US:1502
  | .regulations => 
    ["The Secretary shall prescribe such regulations as he may deem necessary in order that the tax liability of any affiliated group of corporations making a consolidated return and of each corporation in the group, both during and after the period of affiliation, may be returned, determined, computed, assessed, collected, and adjusted, in such manner as clearly to reflect the income-tax liability and the various factors necessary for the determination of such liability, and in order to prevent avoidance of such tax liability. In carrying out the preceding sentence, the Secretary may prescribe rules that are different from the provisions of chapter 1 that would apply if such corporations filed separate returns."]
  -- US:1505
  | .referrals => 
    ["For suspension of running of statute of limitations when notice in respect of a deficiency is mailed to one corporation, see section 6503(a)(1).",
     "For allocation of income and deductions of related trades or businesses, see section 482."]
  -- US:1561
  | .allowance => 
    ["The component members of a controlled group of corporations on a December 31 shall, for their taxable years which include such December 31, be limited for purposes of this subtitle to one $250,000 ($150,000 if any component member is a corporation described in section 535(c)(2)(B)) amount for purposes of computing the accumulated earnings credit under section 535(c)(2) and (3). Such amount shall be divided equally among the component members of such group on such December 31 unless the Secretary prescribes regulations permitting an unequal allocation of such amount.",
     "If a corporation has a short taxable year which does not include a December 31 and is a component member of a controlled group of corporations with respect to such taxable year, then for purposes of this subtitle, the amount to be used in computing the accumulated earnings credit under section 535(c)(2) and (3) of such corporation for such taxable year shall be the amount specified in subsection (a) with respect to such group, divided by the number of corporations which are component members of such group on the last day of such taxable year. For purposes of the preceding sentence, section 1563(b) shall be applied as if such last day were substituted for December 31."]
  -- CA:23101@RTC23101.20123
  | .connections => 
    ["(a) “Doing business” means actively engaging in any transaction for the purpose of financial or pecuniary gain or profit.",
     "(b) For taxable years beginning on or after January 1, 2011, a taxpayer is doing business in this state for a taxable year if any of the following conditions has been satisfied:",
     "(1) The taxpayer is organized or commercially domiciled in this state.",
     "(2) Sales, as defined in subdivision (e) or (f) of Section 25120 as applicable for the taxable year, of the taxpayer in this state exceed the lesser of five hundred thousand dollars ($500,000) or 25 percent of the taxpayer’s total sales. For purposes of this paragraph, sales of the taxpayer include sales by an agent or independent contractor of the taxpayer. For purposes of this paragraph, sales in this state shall be determined using the rules for assigning sales under Sections 25135 and 25136 and the regulations thereunder, as modified by regulations under Section 25137.",
     "(3) The real property and tangible personal property of the taxpayer in this state exceed the lesser of fifty thousand dollars ($50,000) or 25 percent of the taxpayer’s total real property and tangible personal property. The value of real and tangible personal property and the determination of whether property is in this state shall be determined using the rules contained in Sections 25129 to 25131, inclusive, and the regulations thereunder, as modified by regulation under Section 25137.",
     "(4) The amount paid in this state by the taxpayer for compensation, as defined in subdivision (c) of Section 25120, exceeds the lesser of fifty thousand dollars ($50,000) or 25 percent of the total compensation paid by the taxpayer. Compensation in this state shall be determined using the rules for assigning payroll contained in Section 25133 and the regulations thereunder, as modified by regulations under Section 25137.",
     "(c) (1) The Franchise Tax Board shall annually revise the amounts in paragraphs (2), (3), and (4) of subdivision (b) in accordance with subdivision (h) of Section 17041.",
     "(2) For purposes of the adjustment required by paragraph (1), subdivision (h) of Section 17041 shall be applied by substituting “2012” in lieu of “1988.”",
     "(d) The sales, property, and payroll of the taxpayer include the taxpayer’s pro rata or distributive share of pass-through entities. For purposes of this subdivision, “pass-through entities” means a partnership or an “S” corporation."]
  -- CA:23101.5@RTC23101.5.199387737.5
  | .buying => 
    ["(a) The Franchise Tax Board may determine that a corporation is not doing business in this state for purposes of this chapter or deriving income from sources within this state for purposes of Chapter 3 (commencing with Section 23501) if its only activities within this state are either or both of the following:",
     "(1) The purchase of personal property or services solely for its own use or use by its affiliate outside this state if:",
     "(A) The corporation does not have more than 100 employees in this state, whose duties are limited to solicitation, negotiation, liaison, monitoring, auditing, and inspecting the personal property or services acquired, or providing technical advice with respect to its requirements, and",
     "(B) The corporation does not have more than 200 employees in this state, whose duties are limited to solicitation, negotiation, liaison, monitoring, auditing, and inspecting the personal property or services acquired, or providing technical advice with respect to its requirements, and the personal property or services purchased by the corporation or its affiliate are used for the construction or modification of a physical plant or facility located outside the state, and",
     "(C) The combined number of employees in this state pursuant to subparagraphs (A) and (B) does not exceed 200.",
     "(2) The presence of employees in this state only for the purpose of attending a public or private school, college, or university.",
     "(b) A corporation may petition the Franchise Tax Board for a determination in accord with procedures established by the Franchise Tax Board. The filing of that petition shall be deemed a waiver of the confidentiality provisions of Section 19542 with respect to the facts alleged in the petition and any additional evidence produced with respect to those facts.",
     "(c) If the determination is made, it shall remain in force for five years as long as the corporation continues to meet the above criteria. However, with respect to corporations meeting the above criteria on or before January 1, 1978, the determination shall remain in force indefinitely so long as the corporation continues to meet the above criteria.",
     "(d) The corporation shall annually confirm with the Franchise Tax Board within two months and 15 days after the close of its fiscal year, in the manner as the Franchise Tax Board may prescribe, that the facts relevant to the granting of the determination then in effect remain unchanged or shall state and explain any changes that have occurred since the preceding report was filed.",
     "(e) Where a corporation applying for or relying on the determination is engaged in a unitary business, the limitation of 100 or 200 employees, as applicable, that is specified in paragraph (1) of subdivision (a) shall apply to the aggregation of all corporations within the unitary group.",
     "(f) Each taxpayer that sells property or services to a corporation with more than 100 employees in this state, with respect to which the determination has been made, shall file annually with the Franchise Tax Board, in the manner as the Franchise Tax Board may prescribe, a report identifying the number of its employees within this state directly attributable to the construction or modification of a physical plant or facility located outside the state.",
     "(g) This section shall become operative on January 1, 1994."]
  -- CA:23102@RTC23102.195172
  | .holdings => 
    ["Any corporation holding or organized to hold stock or bonds of any other corporation or corporations, and not trading in stock or bonds or other securities held, and engaging in no activities other than the receipt and disbursement of dividends from stock or interest from bonds, is not a corporation doing business in this State for the purposes of this chapter."]
  -- CA:23104@RTC23104.200086245
  | .exhibition => 
    ["(a) For purposes of this part only, any corporation that is not incorporated under the laws of this state and whose sole activity in this state is engaging in convention and trade show activities, as described in Section 513(d)(3)(A) of the Internal Revenue Code, for seven or fewer calendar days, or any portion thereof, during the taxable year and that does not derive more than ten thousand dollars ($10,000) of gross income reportable to this state from those activities during that taxable year is not a corporation doing business in this state.",
     "(b) For purposes of this section, the determination of gross income reportable to this state of a taxpayer shall be made by including the gross income reportable to this state of each member of the “commonly controlled group” (as defined by Section 25105) of which the taxpayer is a member."]
  -- CA:23113@RTC23113.1949557
  | .lessThanYear => 
    ["The tax imposed under this chapter shall attach whether a taxpayer has a taxable year of twelve months or less."]
  -- CA:23114@RTC23114.20034557
  | .inactive => 
    ["(a) A corporation shall not be subject to the taxes imposed by this chapter if the corporation did no business in this state during the taxable year and the taxable year was 15 days or less.",
     "(b) The period of time for which a corporation is not subject to taxes imposed by this chapter as provided in subdivision (a) may not be considered a taxable year for purposes of subdivision (e) or paragraph (1) of subdivision (f) of Section 23153."]
  -- CA:23151@RTC23151.2015303484
  | .franchise => 
    ["(a) With the exception of banks and financial corporations, every corporation doing business within the limits of this state and not expressly exempted from taxation by the provisions of the Constitution of this state or by this part, shall annually pay to the state, for the privilege of exercising its corporate franchises within this state, a tax according to or measured by its net income, to be computed at the rate of 7.6 percent upon the basis of its net income for the next preceding income year, or if greater, the minimum tax specified in Section 23153.",
     "(b) For calendar or fiscal years ending after June 30, 1973, the rate of tax shall be 9 percent instead of 7.6 percent as provided by subdivision (a).",
     "(c) For calendar or fiscal years ending in 1980 to 1986, inclusive, the rate of tax shall be 9.6 percent.",
     "(d) For calendar or fiscal years ending in 1987 to 1996, inclusive, and for any income year beginning before January 1, 1997, the tax rate shall be 9.3 percent.",
     "(e) For any income year beginning on or after January 1, 1997, and before the income year identified in subparagraph (A) of paragraph (1) of subdivision (f), the tax rate shall be 8.84 percent. The change in rate provided in this subdivision shall be made without proration otherwise required by Section 24251.",
     "(f) (1) For the first taxable year beginning on or after January 1, 2000, the tax imposed under this section shall be the sum of both of the following:",
     "(A) A tax according to or measured by net income, to be computed at the rate of 8.84 percent upon the basis of the net income for the next preceding income year, but not less than the minimum tax specified in Section 23153.",
     "(B) A tax according to or measured by net income, to be computed at the rate of 8.84 percent upon the basis of the net income for the first taxable year beginning on or after January 1, 2000, but not less than the minimum tax specified in Section 23153.",
     "(2) Except as provided in paragraph (1), for taxable years beginning on or after January 1, 2000, the tax imposed under this section shall be a tax according to or measured by net income, to be computed at the rate of 8.84 percent upon the basis of the net income for that taxable year, but not less than the minimum tax specified in Section 23153."]
  -- CA:23151.1@RTC23151.1.200086248
  | .operating => 
    ["Notwithstanding Section 23151, every corporation (except banks and financial corporations) doing business within the limits of this state and not exempted from taxation by the provisions of the Constitution of this state or by this part, shall annually pay to the state for the privilege of exercising its corporate franchises within this state, a tax determined as follows:",
     "(a) With respect to corporations, other than those described in subdivision (b), which commence doing business within the state after December 31, 1971, and before January 1, 2000, the tax for the taxable year of commencement, whether or not for 12 full months, shall be the minimum franchise tax prescribed in Section 23153.",
     "(b) If after December 31, 1972, a corporation commences to do business and ceases doing business in the same taxable year, the tax for that taxable year shall be according to or measured by its net income for the year, to be computed at the rate prescribed in Section 23151.",
     "(c) (1) With respect to taxable years beginning after December 31, 1972, and before January 1, 2000, other than the year of commencement described in subdivision (a) or (b) or the year of cessation described in subdivision (d), the tax for that taxable year shall be according to or measured by its net income for the next preceding taxable year, to be computed at the rate prescribed in Section 23151.",
     "(2) With respect to taxable years beginning on or after January 1, 2000, (other than the first taxable year beginning on or after that date), the tax for the taxable year (including the taxable year of commencement and the taxable year of cessation) shall be according to or measured by its net income for the taxable year to be computed at the rate prescribed in Section 23151.",
     "(d) With respect to corporations which cease doing business in a taxable year beginning after December 31, 1972, and before January 1, 2000, other than those described in subdivision (b), the tax for the taxable year of cessation shall be:",
     "(1) According to or measured by its net income for the next preceding taxable year, to be computed at the rate prescribed in Section 23151, plus",
     "(2) According to or measured by its net income for the taxable year during which the corporation ceased doing business, to be computed at the rate prescribed in Section 23151.",
     "(e) In any event, the tax for any taxable year shall not be less than the minimum tax provided for in Section 23153 for that taxable year."]
  -- CA:23151.2@RTC23151.2.200086249
  | .operatingEnd => 
    ["Notwithstanding Section 23151, every corporation (except banks and financial corporations) not exempted from taxation by the provisions of the Constitution of this state or by this part which dissolves or withdraws, shall pay a tax for its taxable year of dissolution or withdrawal according to or measured by its net income for the taxable year in which it ceased doing business, unless that income has previously been included in the measure of tax for any taxable year, to be computed at the rate prescribed in Section 23151 for its taxable year of dissolution or withdrawal. In any event, the tax for the taxable year of its dissolution or withdrawal shall not be less than the minimum tax provided for in Section 23153 for that taxable year."]
  -- CA:23153@RTC23153.20194212
  | .minimumTax => 
    ["(a) Every corporation described in subdivision (b) shall be subject to the minimum franchise tax specified in subdivision (d) from the earlier of the date of incorporation, qualification, or commencing to do business within this state, until the effective date of dissolution or withdrawal as provided in Section 23331 or, if later, the date the corporation ceases to do business within the limits of this state.",
     "(b) Unless expressly exempted by this part or the California Constitution, subdivision (a) shall apply to each of the following:",
     "(1) Every corporation that is incorporated under the laws of this state.",
     "(2) Every corporation that is qualified to transact intrastate business in this state pursuant to Chapter 21 (commencing with Section 2100) of Division 1 of Title 1 of the Corporations Code.",
     "(3) Every corporation that is doing business in this state.",
     "(c) The following entities are not subject to the minimum franchise tax specified in this section:",
     "(1) Credit unions.",
     "(2) Nonprofit cooperative associations organized pursuant to Chapter 1 (commencing with Section 54001) of Division 20 of the Food and Agricultural Code that have been issued the certificate of the board of supervisors prepared pursuant to Section 54042 of the Food and Agricultural Code. The association shall be exempt from the minimum franchise tax for five consecutive taxable years, commencing with the first taxable year for which the certificate is issued pursuant to subdivision (b) of Section 54042 of the Food and Agricultural Code. This paragraph only applies to nonprofit cooperative associations organized on or after January 1, 1994.",
     "(d) (1) Except as provided in paragraph (2), paragraph (1) of subdivision (f) of Section 23151, paragraph (1) of subdivision (f) of Section 23181, and paragraph (1) of subdivision (c) of Section 23183, corporations subject to the minimum franchise tax shall pay annually to the state a minimum franchise tax of eight hundred dollars ($800).",
     "(2) The minimum franchise tax shall be twenty-five dollars ($25) for each of the following:",
     "(A) A corporation formed under the laws of this state whose principal business when formed was gold mining, which is inactive and has not done business within the limits of the state since 1950.",
     "(B) A corporation formed under the laws of this state whose principal business when formed was quicksilver mining, which is inactive and has not done business within the limits of the state since 1971, or has been inactive for a period of 24 consecutive months or more.",
     "(3) For purposes of paragraph (2), a corporation shall not be considered to have done business if it engages in business other than mining.",
     "(e) Notwithstanding subdivision (a), for taxable years beginning on or after January 1, 1999, and before January 1, 2000, every “qualified new corporation” shall pay annually to the state a minimum franchise tax of five hundred dollars ($500) for the second taxable year. This subdivision shall apply to any corporation that is a qualified new corporation and is incorporated on or after January 1, 1999, and before January 1, 2000.",
     "(1) The determination of the gross receipts of a corporation, for purposes of this subdivision, shall be made by including the gross receipts of each member of the commonly controlled group, as defined in Section 25105, of which the corporation is a member.",
     "(2) “Gross receipts, less returns and allowances reportable to this state,” means the sum of the gross receipts from the production of business income, as defined in subdivision (a) of Section 25120, and the gross receipts from the production of nonbusiness income, as defined in subdivision (d) of Section 25120.",
     "(3) “Qualified new corporation” means a corporation that is incorporated under the laws of this state or has qualified to transact intrastate business in this state, that begins business operations at or after the time of its incorporation and that reasonably estimates that it will have gross receipts, less returns and allowances, reportable to this state for the taxable year of one million dollars ($1,000,000) or less. “Qualified new corporation” does not include any corporation that began business operations as a sole proprietorship, a partnership, or any other form of business entity prior to its incorporation. This subdivision shall not apply to any corporation that reorganizes solely for the purpose of reducing its minimum franchise tax.",
     "(4) This subdivision shall not apply to limited partnerships, as defined in Section 17935, limited liability companies, as defined in Section 17941, limited liability partnerships, as described in Section 17948, charitable organizations, as described in Section 23703, regulated investment companies, as defined in Section 851 of the Internal Revenue Code, real estate investment trusts, as defined in Section 856 of the Internal Revenue Code, real estate mortgage investment conduits, as defined in Section 860D of the Internal Revenue Code, qualified Subchapter S subsidiaries, as defined in Section 1361(b)(3) of the Internal Revenue Code, or to the formation of any subsidiary corporation, to the extent applicable.",
     "(5) For any taxable year beginning on or after January 1, 1999, and before January 1, 2000, if a corporation has qualified to pay five hundred dollars ($500) for the second taxable year under this subdivision, but in its second taxable year, the corporation’s gross receipts, as determined under paragraphs (1) and (2), exceed one million dollars ($1,000,000), an additional tax in the amount equal to three hundred dollars ($300) for the second taxable year shall be due and payable by the corporation on the due date of its return, without regard to extension, for that year.",
     "(f) (1) Notwithstanding subdivision (a), every corporation that incorporates or qualifies to do business in this state on or after January 1, 2000, shall not be subject to the minimum franchise tax for its first taxable year.",
     "(2) This subdivision shall not apply to limited partnerships, as defined in Section 17935, limited liability companies, as defined in Section 17941, limited liability partnerships, as described in Section 17948, charitable organizations, as described in Section 23703, regulated investment companies, as defined in Section 851 of the Internal Revenue Code, real estate investment trusts, as defined in Section 856 of the Internal Revenue Code, real estate mortgage investment conduits, as defined in Section 860D of the Internal Revenue Code, and qualified Subchapter S subsidiaries, as defined in Section 1361(b)(3) of the Internal Revenue Code, to the extent applicable.",
     "(3) This subdivision shall not apply to any corporation that reorganizes solely for the purpose of avoiding payment of its minimum franchise tax.",
     "(g) Notwithstanding subdivision (a), a domestic corporation, as defined in Section 167 of the Corporations Code, that files a certificate of dissolution in the office of the Secretary of State pursuant to subdivision (b) of Section 1905 of the Corporations Code, prior to its amendment by the act amending this subdivision, and that does not thereafter do business shall not be subject to the minimum franchise tax for taxable years beginning on or after the date of that filing.",
     "(h) The minimum franchise tax imposed by paragraph (1) of subdivision (d) shall not be increased by the Legislature by more than 10 percent during any calendar year.",
     "(i) (1) Notwithstanding subdivision (a), for taxable years beginning on or after January 1, 2020, a corporation that is a small business solely owned by a deployed member of the United States Armed Forces shall not be subject to the minimum franchise tax for any taxable year the owner is deployed and the corporation operates at a loss or ceases operation.",
     "(2) The Franchise Tax Board may promulgate regulations as necessary or appropriate to carry out the purposes of this subdivision, including a definition for “ceases operation.”",
     "(3) For the purposes of this subdivision, all of the following definitions apply:",
     "(A) “Deployed” means being called to active duty or active service during a period when a Presidential Executive order specifies that the United States is engaged in combat or homeland defense. “Deployed” does not include either of the following:",
     "(i) Temporary duty for the sole purpose of training or processing.",
     "(ii) A permanent change of station.",
     "(B) “Operates at a loss” means negative net income as defined in Section 24341.",
     "(C) “Small business” means a corporation with total income from all sources derived from, or attributable to, the state of two hundred fifty thousand dollars ($250,000) or less.",
     "(4) This subdivision shall become inoperative for taxable years beginning on or after January 1, 2030."]
  -- CA:23154@RTC23154.199549817
  | .specialProperty => 
    ["The tax imposed under this chapter is in lieu of all ad valorem taxes and assessments of every kind and nature upon the general corporate franchises of the corporations taxable under this chapter but is not in lieu of any taxes or assessments upon real property interests not otherwise exempted from taxation or assessment, that are created by special franchises owned, held, or used by those corporations. All those real property interests, not otherwise exempted from taxation or assessment that are created by those special franchises shall be assessed annually by the board, at their actual value, in the same manner as is provided for the assessment of other property to be assessed by that board under Section 19 of Article XIII of the California Constitution, and shall be subject to taxation to the same extent and in the same manner as other property assessed under that constitutional provision by the board. For purposes of assessing a real property interest pursuant to the preceding sentence, the value of intangible assets or rights shall not enhance or be reflected in the value of that real property interest, except that the real property interest may be assessed and valued by assuming the presence of intangible assets and rights necessary to put the real property interest to beneficial or productive use."]
  -- CA:23155@RTC23155.1977552
  | .ordinaryCorrection => 
    ["In the event that taxes, interest and penalties have been or shall be assessed against, paid by or collected from a taxpayer under a subdivision of Section 23151.1, which assessment, payment or collection should have been made under a different subdivision, such taxes, interest and penalties shall be considered as having been assessed, paid or collected under such different subdivision as of the date or dates they were made."]
  -- CA:23156@RTC23156.201686291
  | .remission => 
    ["(a) The Franchise Tax Board shall abate, upon written request by a qualified nonprofit corporation, unpaid qualified taxes, interest, and penalties for the taxable years in which the qualified nonprofit corporation certifies, under penalty of perjury, that it was not doing business, within the meaning of subdivision (a) of Section 23101.",
     "(b) For purposes of this section:",
     "(1) “Qualified nonprofit corporation” means a nonprofit corporation identified in Section 5059, 5060, or 5061 of the Corporations Code or a foreign nonprofit corporation, as defined in Section 5053 of the Corporations Code that has qualified to transact intrastate business in this state and that satisfies any of the following conditions:",
     "(A) Was operating and previously obtained tax-exempt status with the Franchise Tax Board, but had its tax-exempt status revoked under subdivision (a) of Section 23777.",
     "(B) Was operating and previously obtained tax-exempt status with the Internal Revenue Service, but had its tax-exempt status revoked under Section 6033(j) of the Internal Revenue Code.",
     "(C) Was never doing business, within the meaning of subdivision (a) of Section 23101, in this state at any time after the time of its incorporation in this state.",
     "(2) “Qualified taxes, interest, and penalties” means tax imposed under Section 23153 and associated interest and penalties, and any penalties imposed under Section 19141. “Qualified taxes, interest, and penalties” does not include tax imposed under Section 23501 or 23731, or associated interest or penalties.",
     "(c) The qualified corporation must establish that it has ceased all business operations at the time of filing the request for abatement under this section.",
     "(d) (1) The abatement of unpaid qualified tax, interest, and penalties is conditioned on the dissolution of the qualified corporation within 12 months from the date of filing the request for abatement under this section.",
     "(2) If the qualified corporation is not dissolved within 12 months from the date of filing the request for abatement or restarts business operations at any time after requesting abatement under this section, the abatement of qualified tax, interest, and penalties under this section shall be canceled and the qualified taxes, interest, and penalties subject to that abatement shall be treated as if the abatement never occurred.",
     "(e) The Franchise Tax Board shall prescribe any rules and regulations that may be necessary or appropriate to implement this section. Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any standard, criterion, procedure, determination, rule, notice, or guideline established or issued by the Franchise Tax Board pursuant to this section."]
  -- CA:23181@RTC23181.200086251
  | .bank => 
    ["(a) Except as otherwise provided herein, an annual tax is hereby imposed upon every bank doing business within the limits of this state according to or measured by its net income, upon the basis of its net income for the next preceding income year at the rate provided under Section 23186.",
     "(b) If a bank commences to do business and ceases doing business in the same taxable year, the tax for such taxable year shall be according to or measured by its net income for such year, at the rate provided under Section 23186.",
     "(c) With respect to a bank, other than a bank described in subdivision (b), which ceases doing business after December 31, 1972, the tax for the taxable year of cessation shall be:",
     "(1) According to or measured by its net income for the next preceding income year, to be computed at the rate prescribed in Section 23186, plus",
     "(2) According to or measured by its net income for the income year during which the bank ceased doing business, to be computed at the rate prescribed in Section 23186.",
     "(d) In the case of a bank which ceased doing business before January 1, 1973, but dissolves or withdraws on such date or thereafter, the tax for the taxable year of dissolution or withdrawal shall be according to or measured by its net income for the income year during which the bank ceased doing business, unless such income has previously been included in the measure of tax for any taxable year, to be computed at the rate prescribed under Section 23186 for the taxable year of dissolution or withdrawal.",
     "(e) Commencing with income years ending in 1980, every bank shall pay to the state a minimum tax (determined in accordance with Section 23153) or the measured tax imposed on its income, whichever is greater.",
     "(f) (1) For the first taxable year beginning on or after January 1, 2000, the tax imposed under this section shall be the sum of both of the following:",
     "(A) A tax according to or measured by net income, to be computed at the rate provided under Section 23186 upon the basis of the net income for the next preceding income year, but not less than the minimum tax specified in Section 23153.",
     "(B) A tax according to or measured by net income, to be computed at the rate provided under Section 23186 upon the basis of the net income for the first taxable year beginning on or after January 1, 2000, but not less than the minimum tax specified in Section 23153.",
     "(2) Except as provided in paragraph (1), for taxable years beginning on or after January 1, 2000, the tax imposed under this section shall be a tax according to or measured by net income, to be computed at the rate provided under Section 23186 upon the basis of the net income for that taxable year, but not less than the minimum tax specified in Section 23153."]
  -- CA:23182@RTC23182.200154327
  | .otherLevies => 
    ["The tax imposed under this part upon banks and financial corporations is in lieu of all other taxes and licenses, state, county and municipal, upon the said banks and financial corporations except taxes upon their real property, local utility user taxes, sales and use taxes, state energy resources surcharge, state emergency telephone users surcharge, and motor vehicle and other vehicle registration license fees and any other tax or license fee imposed by the state upon vehicles, motor vehicles or the operation thereof.",
     "The changes in this section made by the 1979–80 Legislature with respect to sales and use taxes apply to taxable years beginning on and after January 1, 1980, and the remaining changes apply to taxable years beginning on and after January 1, 1981."]
  -- CA:23183@RTC23183.200086252
  | .lender => 
    ["(a) For taxable years beginning before January 1, 2000, an annual tax is hereby imposed upon every financial corporation doing business within the limits of this state and taxable under the provisions of Section 27 of Article XIII of the Constitution of this state, for the privilege of exercising its corporate franchises within this state, according to or measured by its net income, upon the basis of its net income for the next preceding income year at the rate provided under Section 23186.",
     "(b) For purposes of this article, the term “financial corporation” does not include any corporation, including a wholly owned subsidiary of a bank or bank holding company, if the principal business activity of such entity consists of leasing tangible personal property.",
     "(c) (1) For the first taxable year beginning on or after January 1, 2000, the tax imposed under this section shall be the sum of both of the following:",
     "(A) A tax according to or measured by net income, to be computed at the rate provided under Section 23186 upon the basis of the net income for the next preceding income year, but not less than the minimum tax specified in Section 23153.",
     "(B) A tax according to or measured by net income, to be computed at the rate provided under Section 23186 upon the basis of the net income for the first taxable year beginning on or after January 1, 2000, but not less than the minimum tax specified in Section 23153.",
     "(2) Except as provided in paragraph (1), for taxable years beginning on or after January 1, 2000, the tax imposed under this section shall be a tax according to or measured by net income, to be computed at the rate provided under Section 23186 upon the basis of the net income for that taxable year, but not less than the minimum tax specified in Section 23153."]
  -- CA:23183.1@RTC23183.1.200086253
  | .lenderPeriod => 
    ["Notwithstanding Section 23183, every financial corporation doing business within the limits of this state and not exempted from taxation by the Constitution of this state or by this part, shall annually pay to the state for the privilege of exercising its corporate franchises within this state, a tax determined as follows:",
     "(a) If a financial corporation commences to do business and ceases doing business in the same taxable year, the tax for that taxable year shall be according to or measured by its net income for that year, at the rate provided under Section 23186.",
     "(b) (1) With respect to taxable years beginning before January 1, 2000, other than the year of commencement described in subdivision (a) or the year of cessation described in subdivision (c), a tax according to or measured by its net income, to be computed at the rate prescribed in Section 23186 upon the basis of its net income for the next preceding income year.",
     "(2) With respect to taxable years beginning on or after January 1, 2000 (other than the first taxable year beginning on or after that date), the tax for the taxable year (including the taxable year of commencement and the taxable year of cessation) shall be a tax according to or measured by its net income, to be computed at the rate prescribed in Section 23186 upon the basis of its net income for the taxable year.",
     "(c) With respect to financial corporations, which cease doing business in a taxable year beginning before January 1, 2000, other than those described in subdivision (a), the tax for the taxable year of cessation shall be:",
     "(1) According to or measured by its net income for the next preceding income year to be computed at the rate prescribed in Section 23186, plus",
     "(2) According to or measured by its net income for the income year during which the financial corporation ceased doing business, to be computed at the rate prescribed in Section 23186."]
  -- CA:23183.2@RTC23183.2.200086254
  | .lenderEnd => 
    ["Notwithstanding Section 23183, every financial corporation not exempted from taxation by the provisions of the Constitution of this state or by this part which dissolves or withdraws, shall pay a tax for its taxable year of dissolution or withdrawal according to or measured by its net income for the taxable year in which it ceased doing business, to be computed at the rate prescribed in Section 23186 for its taxable year of dissolution or withdrawal, unless the income has previously been included in the measure of tax for any taxable year."]
  -- CA:23186@RTC23186.200086255
  | .bankRate => 
    ["For taxable years ending on or after December 31, 1995, the rate of tax on banks and financial corporations shall be the rate of tax specified in Section 23151, plus 2 percent."]
  -- CA:23187@RTC23187.1949557
  | .receipts => 
    ["Upon the request of a taxpayer under this chapter, the tax-collecting officer of a county, city, or other political subdivision of this State, shall furnish an official receipt for real and personal property taxes paid to him setting forth a description of such property, the assessed valuation thereof, the rate of tax, the amount of taxes paid, and the beginning and ending of the year for which the taxes are paid."]
  -- CA:23188@RTC23188.20004153
  | .lenderCorrection => 
    ["In the event that taxes, interest, or penalties have been or shall be assessed against, paid by, or collected from a taxpayer under a subdivision of Section 23181 or 23183.1, which assessment, payment, or collection should have been made under a different subdivision of those sections, the taxes, interest, or penalties shall be considered as having been assessed, paid, or collected under that different subdivision as of the date or dates they were made."]
  -- CA:23331@RTC23331.2022617131
  | .filing => 
    ["(a) For the purposes of this article, the effective date of dissolution of a corporation is the date on which the certified copy of the court decree, judgment, or order declaring the corporation duly wound up and dissolved is filed in the office of the Secretary of State or the date on which the certificate of winding up, if necessary, and the certificate of dissolution are filed in the office of the Secretary of State. For the purposes of this article, the effective date of withdrawal of a foreign corporation is the date on which the certificate of withdrawal is filed in the office of the Secretary of State.",
     "(b) The Secretary of State shall, through an information program and by forms and instructions provided to taxpayers, recommend that all documents required by this article to be filed with the Secretary of State be sent, if mailed, by certified mail with return receipt requested. The Secretary of State shall also provide the taxpayers a filing response within 21 days of receipt."]
  -- CA:23332@RTC23332.201241929
  | .lastPeriod => 
    ["(a) Except in the case of a taxpayer subject to the provisions of Section 23222a, any taxpayer which is dissolved or withdraws from the state during any taxable year shall pay a tax only for the months of the taxable year which precede the effective date of the dissolution or withdrawal, according to or measured by (1) the net income of the preceding income year or (2) a percentage of net income determined by ascertaining the ratio which the months of the taxable year, preceding the effective date of dissolution or withdrawal, bears to the months of the income year, whichever is the lesser amount. The taxes levied under this chapter shall not be subject to abatement or refund because of the cessation of business or corporate existence of any taxpayer pursuant to a reorganization, consolidation, or merger (as defined by Section 23251). In any event, each corporation shall pay a tax not subject to offset for the period in an amount equal to the minimum tax prescribed by Section 23153.",
     "(b) The provisions of subdivision (a) shall be applied only with respect to taxpayers which dissolve or withdraw before January 1, 1973. On and after that date, the tax for the taxable year in which the taxpayer ceases doing business, dissolves, or withdraws shall be determined under the appropriate provisions of Section 23151.1, 23153, 23181, or 23183, whichever is applicable.",
     "(c) (1) A corporation shall not be subject to the minimum franchise tax imposed by this chapter for a taxable year if the corporation does all of the following:",
     "(A) Files a timely final franchise tax return for a taxable year with the Franchise Tax Board.",
     "(B) Does not do business in this state after the end of the taxable year for which the final franchise tax return was filed.",
     "(C) (i) In the case of a corporation other than a corporation described in clause (ii), files a certificate of dissolution or surrender with the Secretary of State, in accordance with Sections 1809, 1905, 2112, 6615, 8615, and 12635 of the Corporations Code and Section 3126 of the Financial Code, before the end of the 12-month period beginning with the date the final franchise tax return was filed.",
     "(ii) In the case of a limited liability company that is a corporation pursuant to subdivision (c) of Section 23038, files a certificate of cancellation with the Secretary of State, in accordance with Section 17707.02 or 17708.07 of the Corporations Code, before the end of the 12-month period beginning with the date the final franchise tax return was filed.",
     "(2) For purposes of this subdivision, a “final franchise tax return” is a return filed pursuant to Section 18601 on or before the due date of the return, as extended, that the taxpayer designates in the manner prescribed by the Franchise Tax Board as the taxpayer’s final franchise tax return for purposes of the tax imposed under this chapter. A final franchise tax return for purposes of the tax imposed under this chapter is a return filed pursuant to Section 18601 where the taxpayer is not required to file a subsequent return to reflect the imposition of tax under this chapter."]
  -- CA:23332.5@RTC23332.5.199760570
  | .financialLast => 
    ["If a financial corporation ceases doing business, dissolves, or withdraws from the state during any taxable year, the tax for the taxable year during which cessation of doing business, dissolution or withdrawal occurs shall be computed as prescribed by subdivision (b) or (d) of Section 23183, 23183.1, or 23183.2."]
  -- CA:23333@RTC23333.19933137
  | .maxRate => 
    ["(a) A taxpayer subject to Section 23186 shall, if it dissolves or withdraws prior to the date the rate is determined under Section 23186, pay a tax under Section 23332 at the maximum rate prescribed by Section 23186. If the rate is subsequently determined to be less than the maximum prescribed by Section 23186, a refund shall, within 30 days of that determination, be made as prescribed by Chapter 6 (commencing with Section 19301) of Part 10.2.",
     "(b) That part of the tax thus determined which is in excess of the rate specified in Section 23151 shall be collected as a demand for second installment under Chapter 4 (commencing with Section 19001) of Part 10.2."]
  -- CA:23335@RTC23335.200677357
  | .advice => 
    ["(a) Any return filed pursuant to Section 18601 that the taxpayer designates in the appropriate place on the form provided by the Franchise Tax Board as the taxpayer’s final franchise tax return as the result of a dissolution or withdrawal shall be treated as a request for information on how to properly dissolve or withdraw.",
     "(b) If a taxpayer has filed a return as described in subdivision (a), the Franchise Tax Board shall provide the taxpayer with information regarding all documents that are required by this article to be filed with the Franchise Tax Board and the Secretary of State."]
  -- CA:23501@RTC23501.199760573
  | .source => 
    ["(a) There shall be imposed upon every corporation, other than a bank, for each taxable year, a tax at the rate of 7.6 percent upon its net income derived from sources within this state on or after January 1, 1937, other than income for any period for which the corporation is subject to taxation under Chapter 2 (commencing with Section 23101), according to or measured by its net income.",
     "(b) For calendar or fiscal years ending after June 30, 1973, the rate of tax shall be 9 percent instead of 7.6 percent as provided by subdivision (a).",
     "(c) For calendar or fiscal years ending after December 31, 1979, the rate of tax shall be the rate specified for those years by Section 23151."]
  -- CA:23503@RTC23503.1949557
  | .subtract => 
    ["There shall be offset against the tax hereby imposed for any period the amount of any tax imposed on the taxpayer under Chapter 2 for the same period. In the event that taxes, interest and penalties have been or shall be assessed against, paid by or collected from a taxpayer under this chapter, which assessment, payment or collection should have been made under Chapter 2, such taxes, interest and penalties shall be considered as having been assessed, paid or collected under Chapter 2 as of the date or dates they were made."]
  -- CA:23504@RTC23504.19711304
  | .shifting => 
    ["Where a corporation formerly subject to tax under Chapter 2 (commencing with Section 23101) becomes subject to tax under Chapter 3 (commencing with Section 23501), the tax for the year in which the change occurs will be assessed under Chapter 2 (commencing with Section 23101) and not under Chapter 3 (commencing with Section 23501). For years subsequent to the year in which the change occurs, the tax will be assessed under Chapter 3 (commencing with Section 23501)."]
  -- CA:24251@RTC24251.1955938
  | .yearMix => 
    ["The tax on any taxpayer for a period beginning in one calendar year (called “first calendar year”) and ending in the following calendar year (called “second calendar year”) where the law applicable to the computation of taxes for calendar year taxpayers for the second calendar year is different from the law applicable to computation of taxes for calendar year taxpayers for the first calendar year, shall, except as otherwise provided, be the sum of:",
     "(a) The same proportion of a tax for the entire period, determined under the law and rates applicable to the first calendar year which the portion of the period falling within the first year is of the entire period; and",
     "(b) The same proportion of a tax for the entire period, determined under the law and rates applicable to the second calendar year which the portion of the period falling within the second calendar year is of the entire period.",
     "Any tax that has been paid under the law applicable to the first calendar year if in excess of the tax imposed by this section shall be refunded or credited to the taxpayer as provided in Chapter 22. Any tax in addition to that paid under the law applicable to the first calendar year made necessary by this article shall be immediately due and payable upon notice and demand from the Franchise Tax Board."]
end TaxLaw.EnterpriseLaw
