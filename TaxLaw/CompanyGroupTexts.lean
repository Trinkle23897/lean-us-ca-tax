import TaxLaw.EmployerSubsidizedTrips
namespace TaxLaw.CompanyGroupLaw
open Lean
-- Compare complete normalized bodies. Only the listed questions have semantics here.
inductive Code where
  | federalGroup
  | federalSharing
  | profits
  | source
  | offshore
  | domestic
  | carrier
  | owned
  | fairProfits
  | reporting
  | board
  | eliminate
  | commonGroup
  | segregated
  | definitions
  | taxStates
  | outsideTax
  | nonbusiness
  | rents
  | gains
  | interest
  | royalty
  | grossTest
  | oneFactor
  | taxBase
  | property
  | ownedOrLeased
  | dates
  | payroll
  | employed
  | sales
  | sourced
  | marketRule
  | internet
  | alternatives
  | uniform
  | act
  | stateBooks
  | boundary
  | extraDividend
  | clock
  | review
  | recordsDue
  | consenting
  | historic
  | rescinded
  | excessDue
  | additional
  | evidence
  | late
  | union
  | launch
  | shortPeriods
  | separateLaunch
  | fromIncomeOld
  | fromIncome
  | adjusted
  | defer
  | adopt368
  | forms
  | succession
  | transferor
  | creditItems
  | resume
  | revival
  | defaultForTax
  | nonfiler
  | mustRegister
  | includesLLC
  | transmit
  | sixtyDays
  | continues
  | dissolution
  | contracts
  | hearing
  | cured
  | reinstated
  | secured
  | endorsement
  | limited
  | sos
  | evidentiary
  | verification
  | unpaid
  | concealed
  | railroad
  | train
  | agency
  | severally
  | railCommencement
  | international
  | foreignCountry
  | localTax
  | oldThrift
  | fixtures
  | aidThen
  | pipelines
  | conservation
  | employers
  | acquisitions
  | twoClauses
  | ledgerDefinition
  | deductionAddition
  | overrideCosts
  | taxesInNet
  | interestAmendment
  | benefitAmendment
  | stockExcise
  | drugExcise
  | restoredAsset
  | carryingUS
  | carryingCA
  | demolitionUS
  | demolitionCA
  | ownShares
  | listedRepurchase
  | organizedUS
  | organizedState
  | typeOfCost
  | opensElection
  | startExpenses
  | stateOpening
  | taxNotDeducted
  | designatedPrice
  | bondUS
  | premiumDeduct
  | determiningPremium
  | premiumElection
  | bondMeaning
  | reducedInterest
  | convertible
  | convertibleState
  | clubs
  | subchapterT
  | savingsBank
  | withdrawable
  | producerAllocation
  | associationIncome
  | retailPatron
  | gasPatron
  | netPatrons
  | subchapterCost
  | subchapterRerun
  | subchapterPatron
  | subchapterNotice
  | tenantStock
  | leaseShares
  | termAmortization
  | termRelated
  | rideExpense
  | acquisitionPurpose
  | localPurpose
  | serviceFirm
  | paymentsCA
  | purchaseDebt
  | acquiredDebt
  deriving DecidableEq,Repr,ToJson,FromJson
def Code.words : Code → List String
  -- US:1504
  | .federalGroup =>
    ["For purposes of this subtitle—",
     "The term “affiliated group” means—",
     "1 or more chains of includible corporations connected through stock ownership with a common parent corporation which is an includible corporation, but only if—",
     "the common parent owns directly stock meeting the requirements of paragraph (2) in at least 1 of the other includible corporations, and",
     "stock meeting the requirements of paragraph (2) in each of the includible corporations (except the common parent) is owned directly by 1 or more of the other includible corporations.",
     "The ownership of stock of any corporation meets the requirements of this paragraph if it—",
     "possesses at least 80 percent of the total voting power of the stock of such corporation, and",
     "has a value equal to at least 80 percent of the total value of the stock of such corporation.",
     "If—",
     "a corporation is included (or required to be included) in a consolidated return filed by an affiliated group, and",
     "such corporation ceases to be a member of such group,",
     "with respect to periods after such cessation, such corporation (and any successor of such corporation) may not be included in any consolidated return filed by the affiliated group (or by another affiliated group with the same common parent or a successor of such common parent) before the 61st month beginning after its first taxable year in which it ceased to be a member of such affiliated group.",
     "The Secretary may waive the application of subparagraph (A) to any corporation for any period subject to such conditions as the Secretary may prescribe.",
     "For purposes of this subsection, the term “stock” does not include any stock which—",
     "is not entitled to vote,",
     "is limited and preferred as to dividends and does not participate in corporate growth to any significant extent,",
     "has redemption and liquidation rights which do not exceed the issue price of such stock (except for a reasonable redemption or liquidation premium), and",
     "is not convertible into another class of stock.",
     "The Secretary shall prescribe such regulations as may be necessary or appropriate to carry out the purposes of this subsection, including (but not limited to) regulations—",
     "which treat warrants, obligations convertible into stock, and other similar interests as stock, and stock as not stock,",
     "which treat options to acquire or sell stock as having been exercised,",
     "which provide that the requirements of paragraph (2)(B) shall be treated as met if the affiliated group, in reliance on a good faith determination of value, treated such requirements as met,",
     "which disregard an inadvertent ceasing to meet the requirements of paragraph (2)(B) by reason of changes in relative values of different classes of stock,",
     "which provide that transfers of stock within the group shall not be taken into account in determining whether a corporation ceases to be a member of an affiliated group, and",
     "which disregard changes in voting power to the extent such changes are disproportionate to related changes in value.",
     "As used in this chapter, the term “includible corporation” means any corporation except—",
     "Corporations exempt from taxation under section 501.",
     "Insurance companies subject to taxation under section 801.",
     "Foreign corporations.",
     "Regulated investment companies and real estate investment trusts subject to tax under subchapter M of chapter 1.",
     "A DISC (as defined in section 992(a)(1)).",
     "An S corporation.",
     "Notwithstanding the provisions of paragraph (2) of subsection (b)—",
     "Two or more domestic insurance companies each of which is subject to tax under section 801 shall be treated as includible corporations for purposes of applying subsection (a) to such insurance companies alone.",
     "If an affiliated group (determined without regard to subsection (b)(2)) includes one or more domestic insurance companies taxed under section 801, the common parent of such group may elect (pursuant to regulations prescribed by the Secretary) to treat all such companies as includible corporations for purposes of applying subsection (a) except that no such company shall be so treated until it has been a member of the affiliated group for the 5 taxable years immediately preceding the taxable year for which the consolidated return is filed.",
     "If an election under this paragraph is in effect for a taxable year—",
     "section 243(b)(3) and the exception provided under section 243(b)(2) with respect to subsections (b)(2) and (c) of this section,",
     "section 542(b)(5), and",
     "subsection (a)(4) and (b)(2)(D) of section 1563, and the reference to section 1563(b)(2)(D) contained in section 1563(b)(3)(C),",
     "shall not be effective for such taxable year.",
     "In the case of a domestic corporation owning or controlling, directly or indirectly, 100 percent of the capital stock (exclusive of directors’ qualifying shares) of a corporation organized under the laws of a contiguous foreign country and maintained solely for the purpose of complying with the laws of such country as to title and operation of property, such foreign corporation may, at the option of the domestic corporation, be treated for the purpose of this subtitle as a domestic corporation.",
     "Despite the provisions of paragraph (1) of subsection (b), two or more organizations exempt from taxation under section 501, one or more of which is described in section 501(c)(2) and the others of which derive income from such 501(c)(2) organizations, shall be considered as includible corporations for the purpose of the application of subsection (a) to such organizations alone.",
     "In determining the consolidated taxable income of an affiliated group for any taxable year beginning after December 31, 1984 , a corporation which had been a DISC and which would otherwise be a member of such group shall not be treated as such a member with respect to—",
     "any distribution (or deemed distribution) of accumulated DISC income which was not treated as previously taxed income under section 805(b)(2)(A) of the Tax Reform Act of 1984, and",
     "any amount treated as received under section 805(b)(3) of such Act."]
  -- US:1503
  | .federalSharing =>
    ["In any case in which a consolidated return is made or is required to be made, the tax shall be determined, computed, assessed, collected, and adjusted in accordance with the regulations under section 1502 prescribed before the last day prescribed by law for the filing of such return.",
     "",
     "If an election under section 1504(c)(2) is in effect for the taxable year and the consolidated taxable income of the members of the group not taxed under section 801 results in a consolidated net operating loss for such taxable year, then under regulations prescribed by the Secretary, the amount of such loss which cannot be absorbed in the applicable carry-back periods against the taxable income of such members not taxed under section 801 shall be taken into account in determining the consolidated taxable income of the affiliated group for such taxable year to the extent of 35 percent of such loss or 35 percent of the taxable income of the members taxed under section 801, whichever is less. The unused portion of such loss shall be available as a carryover, subject to the same limitations (applicable to the sum of the loss for the carryover year and the loss (or losses) carried over to such year), in applicable carryover years.",
     "Notwithstanding the provisions of paragraph (1), a net operating loss for a taxable year of a member of the group not taxed under section 801 shall not be taken into account in determining the taxable income of a member taxed under section 801 (either for the taxable year or as a carryover or carryback) if such taxable year precedes the sixth taxable year such members have been members of the same affiliated group (determined without regard to section 1504(b)(2)).",
     "The dual consolidated loss for any taxable year of any corporation shall not be allowed to reduce the taxable income of any other member of the affiliated group for the taxable year or any other taxable year.",
     "For purposes of this section—",
     "Except as provided in subparagraph (B), the term “dual consolidated loss” means any net operating loss of a domestic corporation which is subject to an income tax of a foreign country on its income without regard to whether such income is from sources in or outside of such foreign country, or is subject to such a tax on a residence basis.",
     "To the extent provided in regulations, the term “dual consolidated loss” shall not include any loss which, under the foreign income tax law, does not offset the income of any foreign corporation.",
     "To the extent provided in regulations, any loss of a separate unit of a domestic corporation shall be subject to the limitations of this subsection in the same manner as if such unit were a wholly owned subsidiary of such corporation.",
     "The Secretary shall prescribe such regulations as may be necessary or appropriate to prevent the avoidance of the purposes of this subsection by contributing assets to the corporation with the dual consolidated loss after such loss was sustained.",
     "Solely for purposes of determining gain or loss on the disposition of intragroup stock and the amount of any inclusion by reason of an excess loss account, in determining the adjustments to the basis of such intragroup stock on account of the earnings and profits of any member of an affiliated group for any consolidated year (and in determining the amount in such account)—",
     "such earnings and profits shall be determined as if section 312 were applied for such taxable year (and all preceding consolidated years of the member with respect to such group) without regard to subsections (k) and (n) thereof, and",
     "earnings and profits shall not include any amount excluded from gross income under section 108 to the extent the amount so excluded was not applied to reduce tax attributes (other than basis in property).",
     "For purposes of this subsection—",
     "The term “intragroup stock” means any stock which—",
     "is in a corporation which is or was a member of an affiliated group of corporations, and",
     "is held by another corporation which is or was a member of such group.",
     "Such term includes any other property the basis of which is determined (in whole or in part) by reference to the basis of stock described in the preceding sentence.",
     "The term “consolidated year” means any taxable year for which the affiliated group makes a consolidated return.",
     "The reference in paragraph (1) to subsection (n) of section 312 shall be treated as not including a reference to paragraph (7) of such subsection.",
     "Under regulations prescribed by the Secretary, proper adjustments shall be made in the application of paragraph (1)—",
     "in the case of any property acquired by the corporation before consolidation, for the difference between the adjusted basis of such property for purposes of computing taxable income and its adjusted basis for purposes of computing earnings and profits, and",
     "in the case of any property, for any basis adjustment under section 50(c).",
     "Nothing in the regulations prescribed under section 1502 shall permit any reduction in the amount otherwise included in gross income by reason of an excess loss account if such reduction is on account of a reduction in the basis of indebtedness.",
     "In the case of any subsidiary distributing during any taxable year dividends on any applicable preferred stock—",
     "no group loss item shall be allowed to reduce the disqualified separately computed income of such subsidiary for such taxable year, and",
     "no group credit item shall be allowed against the tax imposed by this chapter on such disqualified separately computed income.",
     "For purposes of this subsection—",
     "The term “group loss item” means any of the following items of any other member of the affiliated group which includes the subsidiary:",
     "Any net operating loss and any net operating loss carryover or carryback under section 172.",
     "Any loss from the sale or exchange of any capital asset and any capital loss carryover or carryback under section 1212.",
     "The term “group credit item” means any credit allowable under part IV of subchapter A of chapter 1 (other than section 34) to any other member of the affiliated group which includes the subsidiary and any carryover or carryback of any such credit.",
     "For purposes of this subsection—",
     "The term “disqualified separately computed income” means the portion of the separately computed taxable income of the subsidiary which does not exceed the dividends distributed by the subsidiary during the taxable year on applicable preferred stock.",
     "The term “separately computed taxable income” means the separate taxable income of the subsidiary for the taxable year determined—",
     "by taking into account gains and losses from the sale or exchange of a capital asset and section 1231 gains and losses,",
     "without regard to any net operating loss or capital loss carryover or carryback, and",
     "with such adjustments as the Secretary may prescribe.",
     "The term “subsidiary” means any corporation which is a member of an affiliated group filing a consolidated return other than the common parent.",
     "The term “applicable preferred stock” means stock described in section 1504(a)(4) in the subsidiary which is—",
     "issued after November 17, 1989 , and",
     "held by a person other than a member of the same affiliated group as the subsidiary.",
     "The Secretary shall prescribe such regulations as may be necessary or appropriate to carry out the provisions of this subsection, including regulations—",
     "to prevent the avoidance of this subsection through the transfer of built-in losses to the subsidiary,",
     "to provide rules for cases in which the subsidiary owns (directly or indirectly) stock in another member of the affiliated group, and",
     "to provide for the application of this subsection where dividends are not paid currently, where the redemption and liquidation rights of the applicable preferred stock exceed the issue price for such stock, or where the stock is otherwise structured to avoid the purposes of this subsection."]
  -- US:1552
  | .profits =>
    ["Pursuant to regulations prescribed by the Secretary the earnings and profits of each member of an affiliated group required to be included in a consolidated return for such group filed for a taxable year shall be determined by allocating the tax liability of the group for such year among the members of the group in accord with whichever of the following methods the group shall elect in its first consolidated return filed for such a taxable year:",
     "The tax liability shall be apportioned among the members of the group in accordance with the ratio which that portion of the consolidated taxable income attributable to each member of the group having taxable income bears to the consolidated taxable income.",
     "The tax liability of the group shall be allocated to the several members of the group on the basis of the percentage of the total tax which the tax of such member if computed on a separate return would bear to the total amount of the taxes for all members of the group so computed.",
     "The tax liability of the group (excluding the tax increases arising from the consolidation) shall be allocated on the basis of the contribution of each member of the group to the consolidated taxable income of the group. Any tax increases arising from the consolidation shall be distributed to the several members in direct proportion to the reduction in tax liability resulting to such members from the filing of the consolidated return as measured by the difference between their tax liabilities determined on a separate return basis and their tax liabilities based on their contributions to the consolidated taxable income.",
     "The tax liability of the group shall be allocated in accord with any other method selected by the group with the approval of the Secretary.",
     "If no election is made in such first return, the tax liability shall be allocated among the several members of the group pursuant to the method prescribed in subsection (a)(1)."]
  -- CA:25101@RTC25101.1982466104
  | .source =>
    ["When the income of a taxpayer subject to the tax imposed under this part is derived from or attributable to sources both within and without the state the tax shall be measured by the net income derived from or attributable to sources within this state in accordance with the provisions of Article 2 (commencing with Section 25120). However, any method of apportionment shall take into account as income derived from or attributable to sources without the state, income derived from or attributable to transportation by sea or air without the state, whether or not the transportation is located in or subject to the jurisdiction of any other state, the United States or any foreign country.",
     "If the Franchise Tax Board reapportions net income upon its examination of any return, it shall, upon the written request of the taxpayer, disclose to it the basis upon which its reapportionment has been made."]
  -- CA:25101.1@RTC25101.1.19572097
  | .offshore =>
    ["The amendments made at the 1957 Regular Session of the Legislature to Section 25101 of the Revenue and Taxation Code shall be applicable only with respect to income years beginning after December 31, 1956. The determination as to whether income derived from or attributable to transportation by sea or air is allocable to or taxable by California for any income year beginning before January 1, 1957, shall be made as if Section 25101 had not been amended at the 1957 Regular Session of the Legislature and without inferences drawn from the fact that such amendments were not expressly made applicable with respect to income years beginning before January 1, 1957."]
  -- CA:25101.15@RTC25101.15.19803901
  | .domestic =>
    ["If the income of two or more taxpayers is derived solely from sources within this state and their business activities are such that if conducted within and without this state a combined report would be required to determine their business income derived from sources within this state, then such taxpayers shall be allowed to determine their business income in accordance with Section 25101."]
  -- CA:25101.3@RTC25101.3.2000862214
  | .carrier =>
    ["The property factor as it relates to the aircraft of an air carrier or foreign air carrier, as defined in Section 1150, or the operator of an air taxi, as defined in Section 1154, shall be allocated on the basis of a formula consisting of time and arrivals and departures as follows:",
     "(a) The time in state is the proportionate amount of time, both in the air and on the ground, that certificated aircraft have spent within the state during the taxable year as compared to the total time everywhere during the taxable year. This factor shall be multiplied by 75 percent.",
     "(b) Arrivals and departures is the number of arrivals in and departures from airports within the state of certificated aircraft during the taxable year as compared to the total number of arrivals in and departures from airports both within this state and elsewhere during the taxable year. This factor shall be multiplied by 25 percent.",
     "(c) The time in state factor shall be added to the arrivals and departures factor.",
     "(d) The figure produced by application of subdivision (c) equals the allocation to be applied to the original cost of property owned or rented by the taxpayer determined under the provisions of Section 25130.",
     "(e) If annual statistics for the taxpayer’s taxable year are not available, statistics for representative periods designated by the Franchise Tax Board shall be used provided that permission to do so has been granted to the taxpayer by the Franchise Tax Board."]
  -- CA:25102@RTC25102.1959273
  | .owned =>
    ["In the case of two or more persons, as defined in Section 19 of this code, owned or controlled directly or indirectly by the same interests, the Franchise Tax Board may permit or require the filing of a combined report and such other information as it deems necessary and is authorized to impose the tax due under this part as though the combined entire net income was that of one person, or to distribute, apportion, or allocate the gross income or deductions between or among such persons, if it determines that such consolidation, distribution, apportionment, or allocation is necessary in order to reflect the proper income of any such persons."]
  -- CA:25103@RTC25103.1955938
  | .fairProfits =>
    ["In the case of a corporation doing business within the meaning of this part, whether under agreement or otherwise, in such manner as either directly or indirectly to benefit the members or stockholders of the corporation, or any of them, or any person or persons, directly or indirectly interested in such business, by rendering services of any nature whatsoever, or acquiring or disposing of its products or the goods or commodities in which it deals, at less than a fair price therefore, the Franchise Tax Board, in order to prevent evasion of taxes or clearly to reflect the income of such corporation, may require a report of such facts as it deems necessary, and may determine the amount which shall be deemed to be the entire net income allocable to this State of the business of such corporation for the calendar or fiscal year, and compute the tax upon such net income. In determining the entire net income the Franchise Tax Board shall have regard to the fair profits which, but for any agreement, arrangement, or understanding, might be or could have been obtained from dealing in such products, goods or commodities."]
  -- CA:25104@RTC25104.1955938
  | .reporting =>
    ["In the case of a corporation liable to report under this part owning or controlling, either directly or indirectly, another corporation, or other corporations, and in the case of a corporation liable to report under this part and owned or controlled, either directly or indirectly, by another corporation, the Franchise Tax Board may require a consolidated report showing the combined net income or such other facts as it deems necessary. The Franchise Tax Board is authorized and empowered, in such manner as it may determine, to assess the tax against either of the corporations whose net income is involved in the report upon the basis of the combined entire net income and such other information as it may possess, or it may adjust the tax in such other manner as it shall determine to be equitable if it determines it to be necessary in order to prevent evasion of taxes or to clearly reflect the net income earned by said corporation or corporations from business done in this State."]
  -- CA:25106.5@RTC25106.5.19882587
  | .board =>
    ["(a) The Franchise Tax Board may adopt regulations necessary to ensure that the tax liability or net income of any taxpayer whose income derived from or attributable to sources within this state which is required to be determined by a combined report pursuant to Section 25101 or 25110 of this chapter, and of each entity included in the combined report, both during and after the period of inclusion in the combined report is properly reported , determined, computed, assessed, collected, or adjusted.",
     "(b) Notwithstanding subdivision (a), the Franchise Tax Board shall not adopt regulations under the authority of this section which shall in any manner determine, prescribe, or otherwise affect (1) the inclusion or exclusion in the combined report of those entities whose income and apportionment factors are to be taken into account pursuant to Sections 25101 and 25110 of this chapter, or (2) after the period of inclusion, cause the income or expenses of an entity which is excluded from a combined report pursuant to Sections 25101 and 25110 of this part to be included in a combined report."]
  -- CA:25106@RTC25106.200830510
  | .eliminate =>
    ["(a) (1) In any case in which the income of a corporation is or has been determined under this chapter with reference to the income and apportionment factors of one or more other corporations with which it is doing or has done a unitary business, all dividends paid by one to another of any of those corporations shall, to the extent those dividends are paid out of the income previously described of the unitary business, be eliminated from the income of the recipient and, except for purposes of applying Section 24345, shall not be taken into account under Section 24344 or in any other manner in determining the tax of any member of the unitary group.",
     "(2) (A) For purposes of this section, the dividends described in paragraph (1) include dividends paid out of the income previously described of the unitary business by a member of the unitary group to a corporation formed subsequent to the accrual of the income, if the recipient corporation was part of the unitary group during the period from its formation to its receipt of those dividends.",
     "(B) The Franchise Tax Board may deny any dividend elimination for the dividends described in this paragraph if the board determines that a transaction is entered into or structured with a principal purpose of evading the tax imposed by this part.",
     "(3) For purposes of this section, “income previously described of the unitary business” shall include income earned by members of the unitary group during taxable years when no member of the unitary group was taxable in this state to the extent that the income of the unitary group would have been determined under this chapter had any member of the corporation’s unitary group been subject to tax in this state at the time that income was earned.",
     "(b) The Franchise Tax Board may prescribe any regulations that may be necessary or appropriate to carry out the purpose of this section, which is to prevent taxation of dividends received by a member of a unitary group where those dividends were paid from the income previously described of the unitary business by another member of the same unitary group."]
  -- CA:25105@RTC25105.2000862215
  | .commonGroup =>
    ["(a) For purposes of this article, other than Section 25102, the income and apportionment factors of two or more corporations shall be included in a combined report only if the corporations, otherwise meeting the requirements of Section 25101 or 25101.15, are members of a commonly controlled group.",
     "(b) A “commonly controlled group” means any of the following:",
     "(1) A parent corporation and any one or more corporations or chains of corporations, connected through stock ownership (or constructive ownership) with the parent, but only if—",
     "(A) The parent owns stock possessing more than 50 percent of the voting power of at least one corporation, and, if applicable,",
     "(B) Stock cumulatively representing more than 50 percent of the voting power of each of the corporations, except the parent, is owned by the parent, one or more corporations described in subparagraph (A), or one or more other corporations that satisfy the conditions of this subparagraph.",
     "(2) Any two or more corporations, if stock representing more than 50 percent of the voting power of the corporations is owned, or constructively owned, by the same person.",
     "(3) Any two or more corporations that constitute stapled entities.",
     "(A) For purposes of this paragraph, “stapled entities” means any group of two or more corporations if more than 50 percent of the ownership or beneficial ownership of the stock possessing voting power in each corporation consists of stapled interests.",
     "(B) Two or more interests are stapled interests if, by reason of form of ownership restrictions on transfer, or other terms or conditions, in connection with the transfer of one of the interests the other interest or interests are also transferred or required to be transferred.",
     "(4) Any two or more corporations, all of whose stock representing more than 50 percent of the voting power of the corporations is cumulatively owned (without regard to the constructive ownership rules of paragraph (1) of subdivision (e)) by, or for the benefit of, members of the same family. Members of the same family are limited to an individual, his or her spouse, parents, brothers or sisters, grandparents, children and grandchildren, and their respective spouses.",
     "(c) (1) If, in the application of subdivision (b), a corporation is eligible to be treated as a member of more than one commonly controlled group of corporations, the corporation shall elect to be treated as a member of only one commonly controlled group. This election shall remain in effect unless revoked with the approval of the Franchise Tax Board.",
     "(2) Membership in a commonly controlled group shall be treated as terminated in any year, or fraction thereof, in which the conditions of subdivision (b) are not met, except as follows:",
     "(A) When stock of a corporation is sold, exchanged, or otherwise disposed of, the membership of a corporation in a commonly controlled group shall not be terminated, if the requirements of subdivision (b) are again met immediately after the sale, exchange, or disposition.",
     "(B) The Franchise Tax Board may treat the commonly controlled group as remaining in place if the conditions of subdivision (b) are again met within a period not to exceed two years.",
     "(d) A taxpayer may exclude some or all corporations included in a “commonly controlled group” by reason of paragraph (4) of subdivision (b) by showing that those members of the group are not controlled directly or indirectly by the same interests, within the meaning of the same phrase in Section 482 of the Internal Revenue Code. For purposes of this subdivision, the term “controlled” includes any kind of control, direct or indirect, whether legally enforceable, and however exercisable or exercised.",
     "(e) Except as otherwise provided, stock is “owned” when title to the stock is directly held or if the stock is constructively owned.",
     "(1) An individual constructively owns stock that is owned by any of the following:",
     "(A) His or her spouse.",
     "(B) Children, including adopted children, of that individual or the individual’s spouse, who have not attained the age of 21 years.",
     "(C) An estate or trust, of which the individual is an executor, trustee, or grantor, to the extent that the estate or trust is for the benefit of that individual’s spouse or children.",
     "(2) Stock owned by a corporation, or a member of a controlled group of which the corporation is the parent corporation, is constructively owned by any shareholder owning stock that represents more than 50 percent of the voting power of the corporation.",
     "(3) Stock owned by a partnership is constructively owned by any partner, other than a limited partner, in proportion to the partner’s capital interest in the partnership. For this purpose, a partnership is treated as owning proportionately the stock owned by any other partnership in which it has a tiered interest, other than as a limited partner.",
     "(4) In any case where a member of a commonly controlled group, or shareholders, officers, directors, or employees of a member of a commonly controlled group, is a general partner in a limited partnership, stock held by the limited partnership is constructively owned by a limited partner to the extent of its capital interest in the limited partnership.",
     "(f) For purposes of this section, each of the following shall apply:",
     "(1) “Corporation” means a subchapter S corporation, any other incorporated entity, or any entity defined or treated as a corporation pursuant to Section 23038 or 23038.5.",
     "(2) “Person” means an individual, a trust, an estate, a qualified employee benefit plan, a limited partnership, or a corporation.",
     "(3) “Voting power” means the power of all classes of stock entitled to vote that possess the power to elect the membership of the board of directors of the corporation.",
     "(4) “More than 50 percent of the voting power” means voting power sufficient to elect a majority of the membership of the board of directors of the corporation.",
     "(5) “Stock representing voting power” includes stock where ownership is retained but the actual voting power is transferred in either of the following manners:",
     "(A) For one year or less.",
     "(B) By proxy, voting trust, written shareholder agreement, or by similar device, where the transfer is revocable by the transferor.",
     "(g) The Franchise Tax Board may prescribe any regulations as may be necessary or appropriate to carry out the purposes of this section, including, but not limited to, regulations that do the following:",
     "(1) Prescribe terms and conditions relating to the election described by subdivision (c), and the revocation thereof.",
     "(2) Disregard transfers of voting power not described by paragraph (5) of subdivision (f).",
     "(3) Treat entities not described by paragraph (2) of subdivision (f) as a person.",
     "(4) Treat warrants, obligations convertible into stock, options to acquire or sell stock, and similar instruments as stock.",
     "(5) Treat holders of a beneficial interest in, or executor or trustee powers over, stock held by an estate or trust as constructively owned by the holder.",
     "(6) Prescribe rules relating to the treatment of partnership agreements which authorize a particular partner or partners to exercise voting power of stock held by the partnership.",
     "(h) This section shall apply to taxable years beginning on or after January 1, 1995."]
  -- CA:25107@RTC25107.19891352155
  | .segregated =>
    ["(a) For the purposes of allocation and apportionment of income under Sections 25101 and 25121, an international banking facility maintained by a bank within California shall be considered doing business without the state. Intangible personal property and sales reflected on the segregated books and records recognized by the Board of Governors of the Federal Reserve System as attributable to the international banking facility shall be attributed to that international banking facility in determining the property, payroll, and sales factors of the bank.",
     "(b) As used in this section, “bank” means a commercial bank, the principal office of which is located in this state and which is incorporated and doing business under the laws of the United States or of this state, a United States branch or agency of a foreign bank, an Edge corporation organized under Section 25 (a) of the Federal Reserve Act, 12 United States Code 611-631, or an Agreement corporation having an agreement or undertaking with the Board of Governors of the Federal Reserve System under Section 25 of the Federal Reserve Act, 12 United States Code 601-604 (a)."]
  -- CA:25120@RTC25120.20091710
  | .definitions =>
    ["As used in Sections 25120 to 25139, inclusive, which shall hereafter be referred to as “this act,” unless the context otherwise requires:",
     "(a) “Business income” means income arising from transactions and activity in the regular course of the taxpayer’s trade or business and includes income from tangible and intangible property if the acquisition, management, and disposition of the property constitute integral parts of the taxpayer’s regular trade or business operations.",
     "(b) “Commercial domicile” means the principal place from which the trade or business of the taxpayer is directed or managed.",
     "(c) “Compensation” means wages, salaries, commissions and any other form of remuneration paid to employees for personal services.",
     "(d) “Nonbusiness income” means all income other than business income.",
     "(e) For taxable years beginning before January 1, 2011, “sales” means all gross receipts of the taxpayer not allocated under Sections 25123 to 25127, inclusive.",
     "(f) For taxable years beginning on or after January 1, 2011:",
     "(1) “Sales” means all gross receipts of the taxpayer not allocated under Sections 25123 to 25127, inclusive.",
     "(2) “Gross receipts” means the gross amounts realized (the sum of money and the fair market value of other property or services received) on the sale or exchange of property, the performance of services, or the use of property or capital (including rents, royalties, interest, and dividends) in a transaction that produces business income, in which the income, gain, or loss is recognized (or would be recognized if the transaction were in the United States) under the Internal Revenue Code, as applicable for purposes of this part. Amounts realized on the sale or exchange of property shall not be reduced by the cost of goods sold or the basis of property sold. Gross receipts, even if business income, shall not include the following items:",
     "(A) Repayment, maturity, or redemption of the principal of a loan, bond, mutual fund, certificate of deposit, or similar marketable instrument.",
     "(B) The principal amount received under a repurchase agreement or other transaction properly characterized as a loan.",
     "(C) Proceeds from issuance of the taxpayer’s own stock or from sale of treasury stock.",
     "(D) Damages and other amounts received as the result of litigation.",
     "(E) Property acquired by an agent on behalf of another.",
     "(F) Tax refunds and other tax benefit recoveries.",
     "(G) Pension reversions.",
     "(H) Contributions to capital (except for sales of securities by securities dealers).",
     "(I) Income from discharge of indebtedness.",
     "(J) Amounts realized from exchanges of inventory that are not recognized under the Internal Revenue Code.",
     "(K) Amounts received from transactions in intangible assets held in connection with a treasury function of the taxpayer’s unitary business and the gross receipts and overall net gains from the maturity, redemption, sale, exchange, or other disposition of those intangible assets. For purposes of this subparagraph, “treasury function” means the pooling, management, and investment of intangible assets for the purpose of satisfying the cash flow needs of the taxpayer’s trade or business, such as providing liquidity for a taxpayer’s business cycle, providing a reserve for business contingencies, and business acquisitions, and also includes the use of futures contracts and options contracts to hedge foreign currency fluctuations. A taxpayer principally engaged in the trade or business of purchasing and selling intangible assets of the type typically held in a taxpayer’s treasury function, such as a registered broker-dealer, is not performing a treasury function, for purposes of this subparagraph, with respect to income so produced.",
     "(L) Amounts received from hedging transactions involving intangible assets. A “hedging transaction” means a transaction related to the taxpayer’s trading function involving futures and options transactions for the purpose of hedging price risk of the products or commodities consumed, produced, or sold by the taxpayer.",
     "(3) Exclusion of an item from the definition of “gross receipts” shall not be determinative of its character as business or nonbusiness income.",
     "(4) The changes to this section by the act adding this sentence pertaining to taxable years beginning before January 1, 2011, constitute clarifying, nonsubstantive changes.",
     "(g) “State” means any state of the United States, the District of Columbia, the Commonwealth of Puerto Rico, any territory or possession of the United States, and any foreign country or political subdivision thereof."]
  -- CA:25121@RTC25121.19662
  | .taxStates =>
    ["Any taxpayer having income from business activity which is taxable both within and without this state shall allocate and apportion its net income as provided in this act."]
  -- CA:25122@RTC25122.19662
  | .outsideTax =>
    ["For purposes of allocation and apportionment of income under this act, a taxpayer is taxable in another state if (a) in that state it is subject to a net income tax, a franchise tax measured by net income, a franchise tax for the privilege of doing business, or a corporate stock tax, or (b) that state has jurisdiction to subject the taxpayer to a net income tax regardless of whether, in fact, the state does or does not."]
  -- CA:25123@RTC25123.19662
  | .nonbusiness =>
    ["Rents and royalties from real or tangible personal property, capital gains, interest, dividends, or patent or copyright royalties, to the extent that they constitute nonbusiness income, shall be allocated as provided in Sections 25124 through 25127 of this act."]
  -- CA:25124@RTC25124.2000862221
  | .rents =>
    ["(a) Net rents and royalties from real property located in this state are allocable to this state.",
     "(b) Net rent and royalties from tangible personal property are allocable to this state:",
     "(1) If and to the extent that the property is utilized in this state, or",
     "(2) In their entirety if the taxpayer’s commercial domicile is in this state and the taxpayer is not organized under the laws of or taxable in the state in which the property is utilized.",
     "(c) The extent of utilization of tangible personal property in a state is determined by multiplying the rents and royalties by a fraction, the numerator of which is the number of days of physical location of the property in the state during the rental or royalty period in the taxable year and the denominator of which is the number of days of physical location of the property everywhere during all rental or royalty periods in the taxable year. If the physical location of the property during the rental or royalty period is unknown or unascertainable by the taxpayer, tangible personal property is utilized in the state in which the property was located at the time the rental or royalty payer obtained possession."]
  -- CA:25125@RTC25125.198811702
  | .gains =>
    ["(a) Capital gains and losses from sales of real property located in this state are allocable to this state.",
     "(b) Capital gains and losses from sales of tangible personal property are allocable to this state if:",
     "(1) The property had a situs in this state at the time of the sale, or",
     "(2) The taxpayer’s commercial domicile is in this state and the taxpayer is not taxable in the state in which the property had a situs.",
     "(c) Except in the case of the sale of a partnership interest, capital gains and losses from sales of intangible personal property are allocable to this state if the taxpayer’s commercial domicile is in this state.",
     "(d) Gain or loss on the sale of a partnership interest is allocable to this state in the ratio of the original cost of partnership tangible property in the state to the original cost of partnership tangible property everywhere, determined at the time of the sale. In the event that more than 50 percent of the value of partnership’s assets consist of intangibles, gain or loss from the sale of the partnership interest is allocated to this state in accordance with the sales factor of the partnership for its first full tax period immediately preceding the tax period of the partnership during which the partnership interest was sold."]
  -- CA:25126@RTC25126.19662
  | .interest =>
    ["Interest and dividends are allocable to this state if the taxpayer’s commercial domicile is in this state."]
  -- CA:25127@RTC25127.19662
  | .royalty =>
    ["(a) Patent and copyright royalties are allocable to this state:",
     "(1) If and to the extent that the patent or copyright is utilized by the payor in this state, or",
     "(2) If and to the extent that the patent or copyright is utilized by the payor in a state in which the taxpayer is not taxable and the taxpayer’s commercial domicile is in this state.",
     "(b) A patent is utilized in a state to the extent that it is employed in production, fabrication, manufacturing, or other processing in the state or to the extent that a patented product is produced in the state. If the basis of receipts from patent royalties does not permit allocation to states or if the accounting procedures do not reflect states of utilization, the patent is utilized in the state in which the taxpayer’s commercial domicile is located.",
     "(c) A copyright is utilized in a state to the extent that printing or other publication originates in the state. If the basis of receipts from copyright royalties does not permit allocation to states or if the accounting procedures do not reflect states of utilization, the copyright is utilized in the state in which the taxpayer’s commercial domicile is located."]
  -- CA:25128@RTC25128.20251722
  | .grossTest =>
    ["(a) Notwithstanding Section 38006, for taxable years beginning before January 1, 2013, all business income shall be apportioned to this state by multiplying the business income by a fraction, the numerator of which is the property factor plus the payroll factor plus twice the sales factor, and the denominator of which is four, except as provided in subdivision (b) or (c).",
     "(b) If an apportioning trade or business derives more than 50 percent of its “gross business receipts” from conducting one or more qualified business activities, all business income of the apportioning trade or business shall be apportioned to this state by multiplying business income by a fraction, the numerator of which is the property factor plus the payroll factor plus the sales factor, and the denominator of which is three.",
     "(c) For purposes of this section, a “qualified business activity” means the following:",
     "(1) For taxable years beginning before January 1, 2025:",
     "(A) An agricultural business activity.",
     "(B) An extractive business activity.",
     "(C) A savings and loan activity.",
     "(D) A banking or financial business activity.",
     "(2) For taxable years beginning on or after January 1, 2025:",
     "(A) An agricultural business activity.",
     "(B) An extractive business activity.",
     "(d) For purposes of this section:",
     "(1) “Gross business receipts” means gross receipts described in subdivision (e) or (f) of Section 25120, other than gross receipts from sales or other transactions within an apportioning trade or business between members of a group of corporations whose income and apportionment factors are required to be included in a combined report under Section 25101, limited, if applicable, by Section 25110, whether or not the receipts are excluded from the sales factor by operation of Section 25137.",
     "(2) “Agricultural business activity” means activities relating to any stock, dairy, poultry, fruit, furbearing animal, or truck farm, plantation, ranch, nursery, or range. “Agricultural business activity” also includes activities relating to cultivating the soil or raising or harvesting any agricultural or horticultural commodity, including, but not limited to, the raising, shearing, feeding, caring for, training, or management of animals on a farm as well as the handling, drying, packing, grading, or storing on a farm any agricultural or horticultural commodity in its unmanufactured state, but only if the owner, tenant, or operator of the farm regularly produces more than one-half of the commodity so treated.",
     "(3) “Extractive business activity” means activities relating to the production, refining, or processing of oil, natural gas, or mineral ore.",
     "(4) “Savings and loan activity” means any activities performed by savings and loan associations or savings banks that have been chartered by federal or state law.",
     "(5) “Banking or financial business activity” means activities attributable to dealings in money or moneyed capital in substantial competition with the business of national banks.",
     "(6) “Apportioning trade or business” means a distinct trade or business whose business income is required to be apportioned under Sections 25101 and 25120, limited, if applicable, by Section 25110, using the same denominator for each of the applicable payroll, property, and sales factors.",
     "(7) Paragraph (4) of subdivision (c) shall apply only if the Franchise Tax Board adopts the Proposed Multistate Tax Commission Formula for the Uniform Apportionment of Net Income from Financial Institutions, or its substantial equivalent, and shall become operative upon the same operative date as the adopted formula.",
     "(8) In any case where the income and apportionment factors of two or more savings associations or corporations are required to be included in a combined report under Section 25101, limited, if applicable, by Section 25110, both of the following shall apply:",
     "(A) The application of the more than 50 percent test of subdivision (b) shall be made with respect to the “gross business receipts” of the entire apportioning trade or business of the group.",
     "(B) The entire business income of the group shall be apportioned in accordance with either subdivision (a) or (b), or Section 25128.7, as applicable."]
  -- CA:25128.7@RTC25128.7.20126
  | .oneFactor =>
    ["Notwithstanding Section 38006, for taxable years beginning on or after January 1, 2013, all business income of an apportioning trade or business, other than an apportioning trade or business described in subdivision (b) of Section 25128, shall be apportioned to this state by multiplying the business income by the sales factor."]
  -- CA:25128.9@RTC25128.9.20243441
  | .taxBase =>
    ["(a) The Legislature finds and declares all of the following:",
     "(1) In 1966, the California Legislature enacted the Uniform Division of Income for Tax Purposes Act under Sections 25120 through 25139, inclusive, of the Revenue and Taxation Code.",
     "(2) That act provides for the allocation and apportionment of income of taxpayer having income from business activities which is taxable both within and without the state.",
     "(3) On April 28, 2006, the Franchise Tax Board issued Franchise Tax Board Legal Ruling 2006-1 (the Legal Ruling), regarding the treatment of apportionment factors attributable to income exempt from income tax under the Corporation Tax Law.",
     "(4) It is the intent of the Legislature that the Legal Ruling shall apply with respect to apportionment factors attributable to the income of taxpayers subject to tax under the Corporation Tax Law.",
     "(5) It is the intent of the Legislature that this section does not constitute a change in, but is declaratory of, existing law.",
     "(6) It is the intent of the Legislature that the clarification in this section apply to any apportionment formula currently and formerly allowed under this article.",
     "(b) (1) A transaction or activity, to the extent that it generates income or loss not included in “net income,” as defined in Section 24341, subject to apportionment, shall be excluded from the apportionment formulas under this part, including Sections 25128, 25128.7, and 25141, and former Section 25128.5.",
     "(2) For the purposes of this section, “not included in ‘net income,’” means income from transactions and activities that is not included in net income subject to apportionment for any reason, including, but not limited to, exclusion, deduction, exemption, elimination, or nonrecognition.",
     "(c) (1) The Franchise Tax Board may adopt regulations that are necessary or appropriate to carry out the purpose of this section, which is to prevent inclusion within the apportionment formula of transactions and activities that give rise to income that is not subject to apportionment.",
     "(2) The Administrative Procedure Act (Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code) shall not apply to any regulation, standard, criterion, procedure, determination, rule, notice, guideline, or any other guidance established or issued by the Franchise Tax Board pursuant to this section.",
     "(d) This section shall apply to taxable years beginning before, on, or after the effective date of the act adding this section."]
  -- CA:25129@RTC25129.2000862222
  | .property =>
    ["The property factor is a fraction, the numerator of which is the average value of the taxpayer’s real and tangible personal property owned or rented and used in this state during the taxable year and the denominator of which is the average value of all the taxpayer’s real and tangible personal property owned or rented and used during the taxable year."]
  -- CA:25130@RTC25130.19662
  | .ownedOrLeased =>
    ["Property owned by the taxpayer is valued at its original cost. Property rented by the taxpayer is valued at eight times the net annual rental rate. Net annual rental rate is the annual rental rate paid by the taxpayer less any annual rental rate received by the taxpayer from subrentals."]
  -- CA:25131@RTC25131.2000862223
  | .dates =>
    ["The average value of property shall be determined by averaging the values at the beginning and ending of the taxable year but the Franchise Tax Board may require the averaging of monthly values during the taxable year if reasonably required to reflect properly the average value of the taxpayer’s property."]
  -- CA:25132@RTC25132.2000862224
  | .payroll =>
    ["The payroll factor is a fraction, the numerator of which is the total amount paid in this state during the taxable year by the taxpayer for compensation, and the denominator of which is the total compensation paid everywhere during the taxable year."]
  -- CA:25133@RTC25133.19662
  | .employed =>
    ["Compensation is paid in this state if:",
     "(a) The individual’s service is performed entirely within the state; or",
     "(b) The individual’s service is performed both within and without the state, but the service performed without the state is incidental to the individual’s service within the state; or",
     "(c) Some of the service is performed in the state and (1) the base of operations or, if there is no base of operations, the place from which the service is directed or controlled is in the state, or (2) the base of operations or the place from which the service is directed or controlled is not in any state in which some part of the service is performed, but the individual’s residence is in this state."]
  -- CA:25134@RTC25134.2000862225
  | .sales =>
    ["The sales factor is a fraction, the numerator of which is the total sales of the taxpayer in this state during the taxable year, and the denominator of which is the total sales of the taxpayer everywhere during the taxable year."]
  -- CA:25135@RTC25135.20091712
  | .sourced =>
    ["(a) Sales of tangible personal property are in this state if:",
     "(1) The property is delivered or shipped to a purchaser, other than the United States government, within this state regardless of the f.o.b. point or other conditions of the sale.",
     "(2) The property is shipped from an office, store, warehouse, factory, or other place of storage in this state and (A) the purchaser is the United States government or (B) the taxpayer is not taxable in the state of the purchaser.",
     "(b) For taxable years beginning on or after January 1, 2011, for purposes of determining whether sales are in this state and included in the numerator of the sales factor, all sales of the combined reporting group properly assigned to this state under this section shall be included in the sales factor numerator for this state regardless of whether the member of the combined reporting group making the sale is subject to the taxes imposed under Chapter 2 (commencing with Section 23101) or Chapter 3 (commencing with Section 23501) of this part. All sales not assigned to this state pursuant to subdivision (a) shall not be included in the sales factor numerator for this state if a member of the combined reporting group of the taxpayer is taxable in the state of the purchaser.",
     "(c) The Franchise Tax Board may prescribe regulations as necessary or appropriate to carry out the purposes of this section."]
  -- CA:25136@RTC25136.20128
  | .marketRule =>
    ["(a) Notwithstanding Section 38006, for taxable years beginning on or after January 1, 2013, sales, other than sales of tangible personal property, are in this state if:",
     "(1) Sales from services are in this state to the extent the purchaser of the service received the benefit of the services in this state.",
     "(2) Sales from intangible property are in this state to the extent the property is used in this state. In the case of marketable securities, sales are in this state if the customer is in this state.",
     "(3) Sales from the sale, lease, rental, or licensing of real property are in this state if the real property is located in this state.",
     "(4) Sales from the rental, lease, or licensing of tangible personal property are in this state if the property is located in this state.",
     "(b) The Franchise Tax Board may prescribe regulations as necessary or appropriate to carry out the purposes of this section."]
  -- CA:25136.1@RTC25136.1.20129
  | .internet =>
    ["(a) For taxable years beginning on or after January 1, 2013, a qualified taxpayer that apportions its business income under Section 25128.7 shall apply the following provisions:",
     "(1) Notwithstanding Section 25137, qualified sales assigned to this state shall be equal to 50 percent of the amount of qualified sales that would be assigned to this state pursuant to Section 25136 but for the application of this section. The remaining 50 percent shall not be assigned to this state.",
     "(2) All other sales shall be assigned pursuant to Section 25136.",
     "(b) For purposes of this section:",
     "(1) “Qualified taxpayer” means a member, as defined in paragraph (10) of subdivision (b) of Section 25106.5 of Title 18 of the California Code of Regulations as in effect on the effective date of the act adding this section, of a combined reporting group that is also a qualified group.",
     "(2) “Qualified group” means a combined reporting group, as defined in paragraph (3) of subdivision (b) of Section 25106.5 of Title 18 of the California Code of Regulations, as in effect on the effective date of the act adding this section, that satisfies the following conditions:",
     "(A) Has satisfied the minimum investment requirement for the taxable year.",
     "(B) For the combined reporting group’s taxable year beginning in calendar year 2006, the combined reporting group derived more than 50 percent of its United States network gross business receipts from the operation of one or more cable systems.",
     "(C) For purposes of satisfying the requirements of subparagraph (B), the following rules shall apply:",
     "(i) If a member of the combined reporting group for the taxable year was not a member of the same combined reporting group for the taxable year beginning in calendar year 2006, the gross business receipts of that nonincluded member shall be included in determining the combined reporting group’s gross business receipts for its taxable year beginning in calendar year 2006 as if the nonincluded member were a member of the combined reporting group for the taxable year beginning in calendar year 2006.",
     "(ii) The gross business receipts shall include the gross business receipts of a qualified partnership, but only to the extent of a member’s interest in the partnership.",
     "(3) “Cable system” and “network” shall have the same meaning as defined in Section 5830 of the Public Utilities Code, as in effect on the effective date of the act adding this section. “Network services” means video, cable, voice, or data services.",
     "(4) “Gross business receipts” means gross receipts as defined in paragraph (2) of subdivision (f) of Section 25120 (other than gross receipts from sales or other transactions between or among members of a combined reporting group, limited, if applicable, by Section 25110).",
     "(5) “Minimum investment requirement” means qualified expenditures of not less than two hundred fifty million dollars ($250,000,000) by a combined reporting group during the calendar year that includes the beginning of the taxable year.",
     "(6) “Qualified expenditures” means any combination of expenditures attributable to this state for tangible property, payroll, services, franchise fees, or any intangible property distribution or other rights, paid or incurred by or on behalf of a member of a combined reporting group.",
     "(A) An expenditure for other than tangible property shall be attributable to this state if the member of the combined reporting group received the benefit of the purchase or expenditure in this state.",
     "(B) A purchase of or expenditure for tangible property shall be attributable to this state if the property is placed in service in this state.",
     "(C) Qualified expenditures shall include expenditures by a combined reporting group for property or services purchased, used, or rendered by independent contractors in this state.",
     "(D) Qualified expenditures shall also include expenditures by a qualified partnership, but only to the extent of the member’s interest in the partnership.",
     "(7) “Qualified partnership” means a partnership if the partnership’s income and apportionment factors are included in the income and apportionment factors of a member of the combined reporting group, but only to the extent of the member’s interest in the partnership.",
     "(8) “Qualified sales” means gross business receipts from the provision of any network services, other than gross business receipts from the sale or rental of customer premises equipment. “Qualified sales” shall include qualified sales by a qualified partnership, but only to the extent of a member’s interest in the partnership.",
     "(c) The rules in this section with respect to qualified sales by a qualified partnership are intended to be consistent with the rules for partnerships under paragraph (3) of subdivision (f) of Section 25137-1 of Title 18 of the California Code of Regulations."]
  -- CA:25137@RTC25137.19662
  | .alternatives =>
    ["If the allocation and apportionment provisions of this act do not fairly represent the extent of the taxpayer’s business activity in this state, the taxpayer may petition for or the Franchise Tax Board may require, in respect to all or any part of the taxpayer’s business activity, if reasonable:",
     "(a) Separate accounting;",
     "(b) The exclusion of any one or more of the factors;",
     "(c) The inclusion of one or more additional factors which will fairly represent the taxpayer’s business activity in this state; or",
     "(d) The employment of any other method to effectuate an equitable allocation and apportionment of the taxpayer’s income."]
  -- CA:25138@RTC25138.19741381
  | .uniform =>
    ["This act shall be so construed as to effectuate its general purpose to make uniform the law of those states which enact it. Enactment of Article IV of the Multistate Tax Compact (as set forth in Section 38006 of the code) pertaining to the allocation and apportionment of income shall be construed as a reenactment of Sections 25120 to 25137, inclusive, without any inference that a change in interpretation is implied by such enactment."]
  -- CA:25139@RTC25139.19662
  | .act =>
    ["Sections 25120 to 25139, inclusive, may be cited as the Uniform Division of Income for Tax Purposes Act."]
  -- CA:25140@RTC25140.1966167
  | .stateBooks =>
    ["Accounting procedures shall be adopted which will separately reflect the revenues attributable to dividends received by corporations having commercial domiciles in this state.",
     "In view of pending litigation concerning the proper treatment of intercompany dividends, it is not intended by enactment of this act that any inference be drawn from it in such litigation."]
  -- CA:25110@RTC25110.202623645
  | .boundary =>
    ["(a) Notwithstanding Section 25101, a qualified taxpayer, as defined in paragraph (2) of subdivision (b), that is subject to the tax imposed under this part, may elect to determine its income derived from or attributable to sources within this state pursuant to a water’s-edge election in accordance with the provisions of this part, as modified by this article. A taxpayer, that makes a water’s-edge election on or after January 1, 2006, shall take into account that portion of its own income and apportionment factors and the income and apportionment factors of its affiliated entities to the extent provided below:",
     "(1) The entire income and apportionment factors of any of the following corporations:",
     "(A) Domestic international sales corporations, as described in Sections 991 to 994, inclusive, of the Internal Revenue Code.",
     "(B) Any corporation (other than a bank), regardless of the place where it is incorporated if the average of its property, payroll, and sales factors within the United States is 20 percent or more.",
     "(C) Corporations that are incorporated in the United States, excluding corporations making an election pursuant to Sections 931 to 934, inclusive, of the Internal Revenue Code.",
     "(D) Export trade corporations, as described in Sections 970 and 971 of the Internal Revenue Code.",
     "(2) (A) With respect to a corporation that is not described in subparagraphs (A), (B), (C), and (D) of paragraph (1), as provided in either one or both of the following clauses:",
     "(i) The income and apportionment factors of that corporation to the extent of its income derived from or attributable to sources within the United States and its factors assignable to a location within the United States in accordance with paragraph (3) of subdivision (b). Income of that corporation derived from or attributable to sources within the United States as determined by federal income tax laws shall be limited to, and determined from, the books of account maintained by the corporation with respect to its activities conducted within the United States.",
     "(ii) The income and apportionment factors of that corporation that is a “controlled foreign corporation,” as defined in Section 957 of the Internal Revenue Code, relating to controlled foreign corporations; United States persons, to the extent determined by multiplying the income and apportionment factors of that corporation without application of this subparagraph by a fraction not to exceed one, the numerator of which is the “Subpart F income” of that corporation for that taxable year and the denominator of which is the “earnings and profits” of that corporation for that taxable year.",
     "(B) For purposes of this paragraph, both of the following apply:",
     "(i) “Subpart F income” means “Subpart F income” as defined in Section 952 of the Internal Revenue Code.",
     "(ii) “Earnings and profits” means “earnings and profits” as described in Section 964 of the Internal Revenue Code, relating to miscellaneous provisions.",
     "(3) The income and apportionment factors of the corporations described in this subdivision shall be taken into account only to the extent that they would have been taken into account had no election under this section been made.",
     "(4) The Franchise Tax Board shall prescribe regulations to coordinate implementation of subparagraph (A) of paragraph (2) to prevent multiple inclusion or exclusion of income and factors in situations where the same item of income is described in both clauses.",
     "(b) For purposes of this article and Section 24411, all of the following definitions apply:",
     "(1) An “affiliated corporation” means a corporation that is a member of a commonly controlled group as defined in Section 25105.",
     "(2) A “qualified taxpayer” means a corporation that does both of the following:",
     "(A) Files with the state tax return, on which the water’s-edge election is made, a consent to the taking of depositions, at the time and place most reasonably convenient to all parties, from key domestic corporate individuals and to the acceptance of subpoenas duces tecum requiring reasonable production of documents to the Franchise Tax Board, as provided in Section 19504, by the Office of Tax Appeals, as provided in Division 4.1 (commencing with Section 30000) of Title 18 of the California Code of Regulations, or by the courts of this state, as provided in Chapter 2 (commencing with Section 1985) of Title 3 of Part 4 of, and Chapter 9 (commencing with Section 2025.010) of Title 4 of Part 4 of, the Code of Civil Procedure. The consent relates to issues of jurisdiction and service and does not waive any defenses that a taxpayer may otherwise have. The consent shall remain in effect as long as the water’s-edge election is in effect, and shall be limited to providing that information necessary to review or adjust income or deductions in a manner authorized by Section 482, 861, Subpart F of Part III of Subchapter N, or similar provisions, of the Internal Revenue Code, together with the regulations adopted pursuant to those provisions, and for the conduct of an investigation with respect to any unitary business in which the taxpayer may be involved.",
     "(B) Agrees that, for purposes of this article, dividends received by any corporation whose income and apportionment factors are taken into account pursuant to subdivision (a) from either of the following are functionally related dividends and shall be presumed to be business income:",
     "(i) A corporation of which more than 50 percent of the voting stock is owned, directly or indirectly, by members of the unitary group and which is engaged in the same general line of business.",
     "(ii) Any corporation that is either a significant source of supply for the unitary business or a significant purchaser of the output of the unitary business, or that sells a significant part of its output or obtains a significant part of its raw materials or input from the unitary business. “Significant,” as used in this subparagraph, means an amount of 15 percent or more of either input or output.",
     "All other dividends shall be classified as business or nonbusiness income without regard to this subparagraph.",
     "(3) The definitions and locations of property, payroll, and sales shall be determined under the laws and regulations that set forth the apportionment formulas used by the individual states to assign net income subject to taxes on, or measured by, net income in that state. If a state does not impose a tax on, or measured by, net income or does not have laws or regulations with respect to the assignment of property, payroll, and sales, the laws and regulations provided in Article 2 (commencing with Section 25120) shall apply.",
     "Sales shall be considered to be made to a state only if the corporation making the sale may otherwise be subject to a tax on, or measured by, net income under the Constitution or laws of the United States, and shall not include sales made to a corporation whose income and apportionment factors are taken into account pursuant to subdivision (a) in determining the amount of income of the taxpayer derived from or attributable to sources within this state.",
     "(4) “The United States” means the 50 states of the United States and the District of Columbia.",
     "(c) All references in this part to income determined pursuant to Section 25101 shall also mean income determined pursuant to this section."]
  -- CA:24411@RTC24411.199760594
  | .extraDividend =>
    ["(a) For purposes of those taxpayers electing to compute income under Section 25110, 100 percent of the qualifying dividends described in subdivision (c) and 75 percent of other qualifying dividends to the extent not otherwise allowed as a deduction or eliminated from income. “Qualifying dividends” means those received by the water’s-edge group from corporations if both of the following conditions are satisfied:",
     "(1) The average of the property, payroll, and sales factors within the United States for the corporation is less than 20 percent.",
     "(2) More than 50 percent of the total combined voting power of all classes of stock entitled to vote is owned directly or indirectly by the water’s-edge group.",
     "(b) The water’s-edge group consists of corporations whose income and apportionment factors are taken into account pursuant to Section 25110.",
     "(c) Dividends derived from a construction project, the location of which is not subject to the taxpayer’s control.",
     "For purposes of this subdivision:",
     "(1) “Construction project” means any activity which meets the following requirements:",
     "(A) Is undertaken for any entity, including a governmental entity, which is not affiliated with the taxpayer.",
     "(B) The majority of its cost of performance is attributable to an addition to real property or an alteration of land or any improvement thereto as those terms are utilized for purposes of this code.",
     "“Construction project” does not include the operation, rental, leasing, or depletion of real property, land, or any improvement thereto.",
     "(2) “Location of which is not subject to the taxpayer’s control” means that the place at which the majority of the construction takes place results from the nature or character of the construction project and not as a result of the terms of the contract or agreement governing the construction project."]
  -- CA:25116@RTC25116.200363311
  | .clock =>
    ["Notwithstanding paragraph (1) of subdivision (a) of Section 23051.5, when provisions of this article refer to provisions of the Internal Revenue Code that do not otherwise apply for purposes of Part 10.2 (commencing with Section 18401) or this part, the term “Internal Revenue Code” means Title 26 of the United States Code, including all amendments thereto, as in effect for federal purposes for the taxable period, except as otherwise specifically provided in this article."]
  -- CA:25114@RTC25114.20073061
  | .review =>
    ["(a) The Franchise Tax Board, for purposes of administering the provisions of this article, shall examine all returns filed by taxpayers subject to these provisions.",
     "(b) (1) In any case of two or more organizations, trades, or businesses, whether or not organized in the United States and whether or not affiliated, owned or controlled directly or indirectly by the same interests, the Franchise Tax Board may distribute, apportion, or allocate gross income, deductions, credits, or allowances between or among these organizations, trades, or businesses, if the board determines that the distribution, apportionment, or allocation is necessary in order to prevent evasion of taxes or clearly to reflect the income of any of these organizations, trades, or businesses. In the case of any transfer, or license, of intangible property, within the meaning of Section 936(h)(3)(B) of the Internal Revenue Code, the income with respect to that transfer or license shall be commensurate with the income attributable to the intangible property.",
     "(2) In making distributions, apportionments, and allocations under this section, the Franchise Tax Board shall generally follow the rules, regulations, and procedures of the Internal Revenue Service in making audits under Section 482 of the Internal Revenue Code. Any of these rules, regulations, and procedures adopted by the Franchise Tax Board shall not be subject to review by the Office of Administrative Law.",
     "(3) If the Internal Revenue Service has conducted a detailed audit pursuant to Section 482 of the Internal Revenue Code or Subchapter N of Chapter 1 of Subtitle A of the Internal Revenue Code and has made adjustments pursuant to those provisions, it shall be presumed, to the extent that the provisions relate to the determination of the amount of income and factors required to be taken into account pursuant to Section 25110, that no further adjustments are necessary for this state’s purposes. If the Internal Revenue Service has conducted a detailed audit pursuant to Section 482 of the Internal Revenue Code or Subchapter N of Chapter 1 of Subtitle A of the Internal Revenue Code and has made or proposed no adjustments to the transactions examined, it shall be presumed, to the extent that the provisions relate to the determination of the amount of income and factors required to be taken into account pursuant to Section 25110, that no adjustment is necessary for this state’s purposes. These presumptions apply to all Internal Revenue Service audit determinations, including determinations made by the Appeals and Competent Authority. These presumptions shall be overcome if the Franchise Tax Board or the taxpayer demonstrates that an adjustment or a failure to make an adjustment was erroneous, if it demonstrates that the results of such an adjustment would produce a minimal tax change for federal purposes because of correlative or offsetting adjustments or for other reasons, or if substantially the same federal tax result was obtained under other sections of the Internal Revenue Code. No inference shall be drawn from an Internal Revenue Service failure to audit international transactions pursuant to Section 482 of the Internal Revenue Code or Subchapter N of Chapter 1 of Subtitle A of the Internal Revenue Code and it shall not be presumed that any of those transactions were correctly reported.",
     "(c) The amendments made to this section by the act adding this subdivision shall apply to examinations commenced by the Franchise Tax Board on or after the effective date of that act. An examination will be considered commenced when a taxpayer is first contacted by the Franchise Tax Board concerning any examination with respect to the taxpayer’s return."]
  -- CA:25112@RTC25112.2000862220
  | .recordsDue =>
    ["(a) If a taxpayer electing to file under Section 25110 fails to supply any information described in subdivision (b), the taxpayer shall pay a penalty of one thousand dollars ($1,000) for each taxable year with respect to which the failure occurs.",
     "(b) A taxpayer electing to file pursuant to Section 25110 shall do all of the following:",
     "(1) Retain and make available to the Franchise Tax Board, upon request, the documents and information, including any questionnaires completed and submitted to the Internal Revenue Service or qualified states, that are necessary to audit issues involving attribution of income to the United States or foreign jurisdictions under Sections 482, 861, 863, 902, and 904, and Subpart F of Part III of Subchapter N, or similar sections of the Internal Revenue Code.",
     "(2) Identify, upon request, principal officers or employees who have substantial knowledge of, and access to, documents and records that discuss pricing policies, profit centers, cost centers, and the methods of allocating income and expense among these centers. The information shall include the employees’ titles and addresses.",
     "(3) Retain and make available, upon request, all documents and correspondence ordinarily available to a corporation included in the water’s-edge election that are submitted to, or obtained from, the Internal Revenue Service, foreign countries or their territories or possessions, and competent authority pertaining to ruling requests, rulings, settlement resolutions, and competing claims involving jurisdictional assignment and sourcing of income that affect the assignment of income to the United States. The documents shall include all ruling requests and rulings on reorganizations involving foreign incorporation of branches, all ruling requests and rulings on changing a corporation’s jurisdictional incorporation, and all documents that are ordinarily available to a corporation included in the water’s-edge election that pertain to the determination of foreign tax liability, including examination reports issued by foreign taxing administrations. If the documents have been translated, the translations shall be furnished.",
     "(4) Retain and make available, upon request, information filed with the Internal Revenue Service to comply with Sections 6038, 6038A, 6038B, 6038C, and 6041 of the Internal Revenue Code.",
     "(5) Upon request, prepare and make available for each corporation organized or created under the laws of the United States or a political subdivision thereof, of which 50 percent or more of its voting stock is directly or indirectly owned or controlled, the information that would be included in the forms described in paragraph (4) if those forms were required for United States corporations.",
     "(6) Retain and make available, upon request, all state tax returns filed by each corporation included under subdivision (a) in each state, including the District of Columbia.",
     "(7) Comply with reasonable requests for information necessary to determine or verify its net income, apportionment factors, or the geographic source of that income pursuant to the Internal Revenue Code.",
     "(8) For purposes of this subdivision, information for any year shall be retained for that period of time in which the taxpayer’s income or franchise tax liability to this state may be subject to adjustment, including all periods in which additional income or franchise taxes may be assessed or during which an appeal is pending before the State Board of Equalization or a lawsuit is pending in the courts of this state or the United States with respect to California franchise or income tax.",
     "(c) If the failure continues for more than 90 days after the date on which the Franchise Tax Board mails notice of that failure to the taxpayer, the taxpayer shall pay a penalty (in addition to the amount required under subdivision (a)) of one thousand dollars ($1,000) for each 30-day period (or fraction thereof) during which the failure continues after the expiration of the 90-day period. The increase in any penalty under this subdivision shall not exceed twenty-four thousand dollars ($24,000).",
     "(d) If the taxpayer fails to comply substantially with any formal document request arising out of the examination of the tax treatment of any item (hereafter in this section referred to as the “examined item”) before the 90th day after the date of the mailing of the request, any court having jurisdiction of a civil proceeding in which the tax treatment of the examined item is an issue may, upon motion by the Franchise Tax Board, prohibit the introduction by the taxpayer of documentation covered by that request.",
     "(e) For purposes of this section, the time in which information is to be furnished (and the beginning of the 90-day period after notice by the Franchise Tax Board) shall be treated as beginning not earlier than the last day on which reasonable cause existed for failure to furnish the information.",
     "(f) This section shall not apply with respect to any requested documentation if the taxpayer establishes that the failure to provide the documentation, as requested by the Franchise Tax Board, is due to reasonable cause. For purposes of subdivision (d), the fact that a foreign jurisdiction would impose a civil or criminal penalty on the taxpayer (or any other person) for disclosing the requested documentation is not reasonable cause unless, after in-camera review of the documentation, the court finds otherwise.",
     "(g) For purposes of this section, the term “formal document request” means any request (made after the normal request procedures have failed to produce the requested documentation) for the production of documentation that is mailed by registered or certified mail to the taxpayer at its last known address and that sets forth all of the following:",
     "(1) The time and place for the production of the documentation.",
     "(2) A statement of the reason the documentation previously produced (if any) is not sufficient.",
     "(3) A description of the documentation being sought.",
     "(4) The consequences to the taxpayer of the failure to produce the documentation described in this section.",
     "(h) Notwithstanding any other law or rule of law, any taxpayer to whom a formal document request is mailed may begin a proceeding to quash that request not later than the 90th day after the date the request was mailed. In that proceeding, the Franchise Tax Board may seek to compel compliance with the request.",
     "(i) The superior courts of the State of California for the Counties of Los Angeles, Sacramento, and San Diego, and for the City and County of San Francisco shall have jurisdiction to hear any proceeding brought under subdivision (h). An order denying the petition shall be deemed a final order that may be appealed.",
     "The running of the 90-day period referred to in subdivision (c) shall be suspended during any period during which a proceeding brought under subdivision (h) is pending.",
     "(j) For purposes of this section, “documentation” means any documentation which may be relevant or material to the tax treatment of the examined item.",
     "(k) The Franchise Tax Board, and any court having jurisdiction over a proceeding under subdivision (g), may extend the 90-day period referred to in subdivision (b).",
     "(l) If any corporation takes any action as provided in subdivision (h), the running of any period of limitations under Sections 19057 to 19067, inclusive (relating to the assessment and collection of tax), or under Section 19704 (relating to criminal prosecutions) with respect to that corporation shall be suspended for the period during which the proceedings under subdivision (h) and appeals thereto are pending."]
  -- CA:25113@RTC25113.20202974
  | .consenting =>
    ["(a) Except as provided in subdivision (f), for taxable years beginning on or after January 1, 2003, the election provided for in Section 25110 shall be made on an original, timely filed return for the year of the election. The election will be considered valid if both of the following conditions are satisfied:",
     "(1) The tax is computed in a manner consistent with a water’s-edge election.",
     "(2) A written notification of election is filed with the return on a form prescribed by the Franchise Tax Board. Pursuant to regulations promulgated under this section, the Franchise Tax Board may accept the filing of other objective evidence that supports the conclusion that a water’s-edge election was intended in lieu of notification on the designated form.",
     "(b) Except as otherwise provided, a water’s-edge election shall be effective only if made by every member of the self-assessed combined reporting group that is subject to taxation under this part.",
     "(1) An election made on a group return of a self-assessed combined reporting group shall constitute an election by each taxpayer member included in that group return, unless one of those taxpayers files a separate return in which no election is made and paragraph (2) does not apply.",
     "(2) A taxpayer that fails to make an election on its own timely filed original return shall be deemed to have elected if either of the following applies:",
     "(A) It has a parent corporation that is an electing taxpayer that included the income and apportionment factors of the nonelecting taxpayer in the self-assessed combined reporting group reflected in the electing parent’s timely filed original return, including a group return.",
     "(B) The income and apportionment factors of the nonelecting taxpayer are reflected in the self-assessed combined reporting group of a timely filed original return of an electing taxpayer, and the notification of election filed by the electing taxpayer pursuant to paragraph (2) of subdivision (a) is signed by an officer or other authorized agent of either a parent corporation of the nonelecting taxpayer or another corporation with authority to bind the nonelecting taxpayer to an election.",
     "(3) For purposes of this subdivision, a “parent corporation” of the taxpayer is a corporation that owns or constructively owns stock possessing more than 50 percent of the voting power of the taxpayer as determined under subdivisions (e) and (f) of Section 25105.",
     "(4) If a corporation that is a member of a combined reporting group is not itself subject to taxation under this part in the year for which the water’s-edge election is made, but subsequently becomes subject to taxation under this part, that corporation shall be deemed to have elected with the other taxpayer members of the combined reporting group.",
     "(5) If a unitary corporation not incorporated in the United States that is not itself subject to taxation under this part in the year for which the valid water’s-edge election is made, but subsequently becomes subject to taxation under this part solely due to subdivision (b) of Section 23101 in a taxable year beginning on or after January 1, 2021, that corporation shall be deemed to have elected with the other members of the unitary combined reporting group.",
     "(6) A taxpayer that is engaged in more than one apportioning trade or business as defined in paragraph (6) of subdivision (d) of Section 25128 may make a separate election for each apportioning trade or business.",
     "(c) A water’s-edge election shall remain in effect or be terminated in accordance with this subdivision.",
     "(1) Except as otherwise provided in this subdivision, if one or more electing taxpayer members of a combined reporting group later become disaffiliated or otherwise cease to be included in the combined reporting group, the water’s-edge election shall remain in effect as to both the departing taxpayer members and any remaining taxpayer members.",
     "(2) If an electing taxpayer and a nonelecting taxpayer become members of a new unitary affiliate group, the nonelecting taxpayer shall be deemed to have elected if the value of the total business assets of the electing taxpayer, and its component unitary group, if any, is larger than the value of the total business assets of the nonelecting taxpayer, and its component unitary group, if any. Otherwise, the water’s-edge election shall be automatically terminated at the time the electing members become part of the combined report. For purposes of applying paragraphs (9) and (10), the commencement date of the deemed election shall be the same as the commencement date of the electing taxpayers.",
     "(3) If taxpayers filing under water’s-edge elections with different commencement dates become members of a new unitary affiliate group, the earliest election date shall be deemed to apply to all electing taxpayers if the total business assets of the earlier electing taxpayer, and its component unitary group, if any, is larger than the value of the total business assets of the later electing taxpayer, and its component unitary group, if any. Otherwise, the later election commencement date shall apply to all electing taxpayers.",
     "(4) (A) If a taxpayer with an election that has been terminated under paragraph (9) or (10) becomes a member of a new unitary affiliate group that includes another electing or nonelecting taxpayer not affected by those paragraphs, any water’s-edge election of the other taxpayer member, if applicable, shall terminate, and any restrictions on making a new water’s-edge election, relating to an election terminated under those paragraphs, shall apply to all taxpayer members of the new unitary affiliate group if the total business assets of the taxpayer with the terminated election, and its component unitary group, if any, is larger than the other taxpayer, and its component unitary group, if any. Otherwise, paragraph (2) shall apply, if applicable. If paragraph (2) does not apply, all taxpayer members of the new unitary affiliate group will be treated as nonelecting taxpayers that are not subject to any restrictions on making a new water’s-edge election.",
     "(B) If two nonelecting taxpayers with different termination dates under paragraph (9) or (10) become members of a new unitary affiliate group, the earliest termination date shall be deemed to apply to all nonelecting taxpayers, as well as any restrictions on making a new water’s-edge election relating to that termination, if the total business assets of the earlier terminating taxpayer, and its component unitary group, if any, is larger than the value of the total business assets of the later terminating taxpayer, and its component unitary group, if any. Otherwise, the later termination date, and the related restrictions on making a new water’s-edge election, shall apply to all taxpayer members of the new unitary affiliate group.",
     "(5) (A) Except as provided in subparagraph (B), if one or more electing taxpayers did not report their income and apportionment factors as members of a combined reporting group with one or more nonelecting taxpayers, and, pursuant to a Franchise Tax Board audit determination, the nonelecting taxpayers, are properly in the same combined reporting group as the electing taxpayers, the water’s-edge election of the electing taxpayers shall remain in effect and the nonelecting taxpayers shall be deemed to have made a water’s-edge election. The commencement date of the deemed water’s-edge election shall be the same as the commencement date of the electing taxpayers.",
     "(B) Subparagraph (A) may not apply if the value of total business assets of the electing taxpayers does not exceed the value of total business assets of the nonelecting taxpayers. In that event, the water’s-edge election of each electing taxpayer is terminated as of the date the nonelecting taxpayers are, pursuant to the audit determination described in subparagraph (A), properly included in the same combined reporting group as the electing taxpayers.",
     "(C) For purposes of applying the business asset test of this paragraph, the term “business assets” shall have the same meaning as subparagraph (A) of paragraph (6), except that the business assets of other members of the unitary affiliate group that are not taxpayers shall not be taken into account.",
     "(D) Notwithstanding subparagraph (A), nonelecting taxpayers may not be deemed to have made a water’s-edge election if the Franchise Tax Board audit determination described in subparagraph (A) is withdrawn or otherwise overturned.",
     "(6) For purposes of paragraphs (2) to (5), inclusive, the following shall apply:",
     "(A) “Business assets” are assets, including intangible assets, other than stock of a member of the unitary affiliate group, which are used in the conduct of the business of the unitary affiliate group or would produce business income to the unitary affiliate group, if an election were not in place, if the assets were sold. Business assets shall be valued at net book value.",
     "(B) The phrase “unitary affiliate group” refers to all of those corporations that would constitute a unitary group if a water’s-edge election were not made.",
     "(C) The phrase “new unitary affiliate group” refers to a unitary affiliate group that is created by a new affiliation of two or more corporations, or by the addition of one or more new members to an existing unitary affiliate group.",
     "(D) The phrase “component unitary group” means that portion of a group of corporations that have become members of a new unitary affiliate group that were members of their own respective unitary affiliate group prior to entering the new unitary affiliate group, disregarding any corporations that did not become part of the new unitary group.",
     "(7) In the application of paragraphs (2) to (4), inclusive, a series of acquisitions as steps of a single transaction shall be aggregated as a single change of membership.",
     "(8) In the event of a merger or consolidation, the water’s-edge status and election commencement date or termination date of the surviving corporation shall be consistent with the result that would have been obtained under paragraphs (2) to (4), inclusive, if the surviving corporation had acquired the stock of the transferor corporation.",
     "(9) A water’s-edge election may be terminated without the consent of the Franchise Tax Board after it has been in effect for at least 84 months. The termination shall be made on an original, timely filed return for the first year in which the water’s-edge election is to be terminated. To be effective, the termination shall be made by every taxpayer that is a member of the water’s-edge group in the same manner as the election provided under subdivisions (a) and (b).",
     "(10) A water’s-edge election may be terminated before the 84-month period described in paragraph (9) has elapsed, but only with the consent of the Franchise Tax Board. A request for termination shall be made at the time and in the manner specified by the Franchise Tax Board.",
     "(A) The request may be granted for good cause. For purposes of this section, good cause shall have the same meaning as specified in Treasury Regulations Section 1.1502-75(c).",
     "(B) The Franchise Tax Board shall consent to a termination requested by all members of a water’s-edge group, if the purpose of the request is to permit the state to contract with an expatriate corporation, or its subsidiary, pursuant to paragraph (2) of subdivision (b) of Section 10286 of the Public Contract Code. A water’s-edge election terminated pursuant to this subparagraph shall, however, be effective for the year in which the expatriate corporation, or its subsidiary, enters into the contract with the state.",
     "(11) Except for deemed elections as provided in paragraphs (2), (4), and (5), if a water’s-edge election is terminated under paragraph (9) or (10), another election may not be made under this section for any taxable year that begins within the 84-month period following the last day of the election period that was terminated. The Franchise Tax Board may waive the application of this prohibition period for good cause.",
     "(12) A water’s-edge election shall remain in effect until terminated.",
     "(d) For purposes of this section, the following shall apply:",
     "(1) A “combined reporting group” means those corporations whose income and apportionment factors are properly considered pursuant to this chapter in computing the income of the individual taxpayer that is derived from or attributable to sources within this state, taking into account a valid water’s-edge election.",
     "(2) A “group return” refers to the single return which taxpayer members of a combined reporting group may elect by contract to file, in the form and manner prescribed by the Franchise Tax Board, in lieu of filing their own respective returns.",
     "(3) A “self-assessed combined reporting group” means that group of corporations whose income and apportionment factors are reflected in a combined report prepared pursuant to this chapter in a timely filed return, taking into account the effects of a purported water’s-edge election, whether or not the membership of the corporations in that combined report was correctly determined.",
     "(e) The Franchise Tax Board may prescribe any regulations as may be necessary or appropriate to carry out the purposes of this section.",
     "(f) To the extent that a taxpayer would have been required to file on a water’s-edge basis in its first taxable year beginning on or after January 1, 2003, pursuant to a water’s-edge election made in a prior year under Section 25111, the terms of Section 25111 may not apply and the election shall be deemed to have been made under the terms of this section. However, the commencement date of the election made in a prior year under Section 25111 shall continue to be treated as the commencement date of the water’s-edge election period for purposes of applying this section."]
  -- CA:25111@RTC25111.20036339
  | .historic =>
    ["(a) For taxable years beginning before January 1, 2003, the making of a water’s-edge election as provided for in Section 25110 shall be made by contract with the Franchise Tax Board in the original return for a year and shall be effective only if every taxpayer that is a member of the water’s-edge group and which is subject to tax under this part makes the election. A single taxpayer that is engaged in more than one business activity subject to allocation and apportionment as provided in Article 2 (commencing with Section 25120) of Chapter 17 may make a separate election for each business. The form and manner of making the water’s-edge election shall be prescribed by the Franchise Tax Board. Each contract making a water’s-edge election shall be for an initial term of 84 months, except as provided in subdivision (b). Each contract shall provide that on the anniversary date of the contract or any other annual date specified by the contract a year shall be added automatically to the initial term unless notice of nonrenewal is given as provided in subdivision (d). An affiliated corporation that is a member of the water’s-edge group and subsequently becomes subject to tax under this part or is a nonelecting taxpayer that is subsequently proved to be a member of the water’s-edge group pursuant to a Franchise Tax Board audit determination, as evidenced by a notice of deficiency proposed to be assessed or a notice of tax change, shall be deemed to have elected.",
     "No water’s-edge election shall be made for a taxable year beginning prior to January 1, 1988.",
     "(b) A water’s-edge election may be terminated by a taxpayer prior to the end of the 84-month period if either of the following occurs:",
     "(1) The taxpayer is acquired directly or indirectly by a nonelecting entity which alone or together with those affiliates included in its combined report is larger than the taxpayer as measured by equity capital.",
     "(2) With the permission of the Franchise Tax Board.",
     "(c) In granting a change of election, the Franchise Tax Board shall impose any conditions that are necessary to prevent the avoidance of tax or to clearly reflect income for the period the election was, or was purported to be, in effect. These conditions may include a requirement that income, including dividends paid from income earned while a water’s-edge election was in effect, which would have been included in determining the income of the taxpayer from sources within and without this state pursuant to Section 25101 but for the water’s-edge election shall be included in income in the year in which the election is changed.",
     "(d) If the taxpayer desires in any year not to renew the election, the taxpayer shall serve written notice of nonrenewal upon the board at least 90 days in advance of the annual renewal date. Unless that written notice is provided to the board, the election shall be considered renewed as provided in subdivision (a).",
     "(e) If the taxpayer serves notice of intent in any year not to renew the existing water’s-edge election, that existing election shall remain in effect for the balance of the period remaining since the original election or the last renewal of the election, as the case may be.",
     "(f) To the extent that a taxpayer would have been required to file on a water’s-edge basis in its first taxable year beginning on or after January 1, 2003, pursuant to a water’s-edge election made in a prior year under this section, the terms of this section no longer apply and that election shall be deemed to have been made under the terms of Section 25113. However, the commencement date of the election made in a prior year under this section shall continue to be treated as the commencement date of the water’s-edge election period for purposes of applying the provisions of Section 25113."]
  -- CA:25111.1@RTC25111.1.2000862219
  | .rescinded =>
    ["(a) For any taxable year beginning on or after January 1, 1994, consideration for water’s-edge contracts in existence as of that date is no longer provided for by law. Contracts entered into for taxable years beginning prior to January 1, 1994, are rescinded for any periods remaining on those contracts commencing on the first day of the taxpayer’s first taxable year that begins on or after January 1, 1994. Any fiscal year taxpayer whose contract is in effect as of December 31, 1993, shall continue to be bound by that contract until the close of its taxable year after January 1, 1994, and before December 31, 1994.",
     "(b) Notwithstanding subdivision (a), and except for the purposes of Section 25115, all taxpayers that are members of a water’s-edge group consisting of taxpayers with different taxable years shall continue to be bound by the contract in effect as of December 31, 1993, until the taxable year beginning prior to January 1, 1994, and ending in 1994 for each of the taxpayer members of the water’s-edge group has ended."]
  -- CA:23201@RTC23201.1977552
  | .excessDue =>
    ["(a) In the case of a taxpayer whose tax for the first taxable year was computed under Sections 23222 to 23224, inclusive (or corresponding sections of prior laws), there shall be allowed as a credit against the tax for the taxable year of dissolution or withdrawal, the excess of the tax paid over the minimum tax for the first taxable year which constituted a full 12 months of doing business in this state and whose income has been included in the measure of tax of a succeeding taxable year.",
     "(b) Any credit previously allowed under this section or for a year in which the taxpayer ceased doing business shall not be allowed again in computing a credit under this section."]
  -- CA:23202@RTC23202.2006538626
  | .additional =>
    ["(a) In the case of a taxpayer who has been a transferee in a reorganization to which Sections 23251 to 23254, inclusive, or corresponding sections of prior laws, were applicable, there shall be allowed as a credit for the taxable year of dissolution or withdrawal, the excess of the tax paid over the minimum tax paid by prior transferors or by the transferee as a transferor under Sections 23222 to 23224, inclusive, or corresponding sections of prior laws, for the first taxable year of the transferors that constituted a full 12 months of doing business and whose income has been included in the measure of tax of a succeeding taxable year.",
     "(b) The credit allowable under this section shall be in addition to any credit that may be allowable to the taxpayer under Section 23201. However, any credit previously allowed under Section 23201, under this section, or for a year in which the taxpayer or transferor ceased doing business, shall not be allowed again in computing a credit under this section."]
  -- CA:23203@RTC23203.19711304
  | .evidence =>
    ["The credits provided by Sections 23201 and 23202 shall be allowable only upon submission by the taxpayer of evidence establishing to the satisfaction of the Franchise Tax Board the amount of the tax paid pursuant to Sections 23222 to 23224, inclusive (or corresponding sections of prior laws), and with respect to which the credit is claimed."]
  -- CA:23204@RTC23204.1977552
  | .late =>
    ["(a) No credit under this article shall be allowed or made after four years from the last day prescribed for filing the return for the taxable year of dissolution or withdrawal, or within the periods prescribed under Article 1 of Chapter 22, whichever period expires the latest, unless before the expiration of such period a claim therefor is filed by the taxpayer.",
     "(b) Notwithstanding the provisions of Section 23204(a), no credit under this article shall be allowed or made to a taxpayer which has been suspended for a period of four continuous years beginning on or after January 1, 1975."]
  -- CA:23221@RTC23221.1999643
  | .union =>
    ["(a) Any credit union that incorporates under the laws of this state or qualifies to transact intrastate business in this state shall thereupon prepay a tax of twenty-five dollars ($25) as provided in Section 23153. The prepayment shall be made to the Secretary of State with the filing of the articles of incorporation or the statement and designation by a foreign corporation. The Secretary of State shall transmit the amount of the prepayment to the Franchise Tax Board. The Franchise Tax Board shall certify to the Secretary of State on an individual or class basis those domestic or foreign corporations that are exempt from prepayment or for which prepayment to the Secretary of State is waived.",
     "(b) This section shall become operative and apply beginning on or after January 1, 2001."]
  -- CA:23222@RTC23222.19711
  | .launch =>
    ["(a) If a taxpayer commences to do business in this state during its first taxable year its tax for that year shall be adjusted upon the basis of the net income received during that taxable year, at the rate applicable to that year, a credit being allowed for the prepayment of the minimum tax. The return for the first taxable year, which shall be filed within 2 months and 15 days after the close of that year, shall also be the basis for the tax of said taxpayer for its second taxable year, if its first taxable year is a period of 12 months. In every case in which the first taxable year of a taxpayer constitutes a period of less than 12 months, or in which a taxpayer does business for a period of less than 12 months during its first taxable year, said taxpayer shall pay as a prepayment of the tax for its second taxable year a tax based on the income for the first taxable year computed under the law and at the rate applicable to the second taxable year, the same to be due and payable at the same times and in the same manner as if that amount were the entire amount of its tax for that year; and upon the filing of its tax return within 2 months and 15 days after the close of the second taxable year it shall pay a tax for said year, at the rate applicable to that year, based upon its net income received during that year, allowing a credit for the prepayment; but in no event, except as provided in Section 23332, shall the tax for the second taxable year be less than the amount of the prepayment for that year, and said return for its second taxable year shall also be the basis for the tax of said taxpayer for its third taxable year, if the second taxable year constitutes a period of 12 months.",
     "(b) The provisions of subdivision (a) shall be applicable only if a taxpayer commenced doing business in this state before January 1, 1972."]
  -- CA:23222a@RTC23222a.19711
  | .shortPeriods =>
    ["In every case in which the second or succeeding taxable years of a commencing taxpayer constitute a period of less than 12 months or in which the taxpayer does business for a period of less than 12 months during its second or succeeding taxable years, the tax for such year or years shall be measured by the income of that period or periods subject to the continuation of the prepayment procedure outlined in Section 23222. In no event shall the income of any period or periods herein described be used as the measure of the tax for the succeeding taxable year, other than the prepayment, until the last short period is succeeded by a taxable period of 12 months, in which case the income of the last short period shall, if greater than the income of the 12-month period, constitute the measure of the tax for such 12-month period.",
     "Thereafter the procedure outlined in Section 23222, in respect of the second and third taxable years, shall apply and the taxpayer shall not be subject to the provisions of this section.",
     "In the event that a taxpayer is dissolved or withdraws from this state while subject to the provisions of this section, its tax for the year of dissolution or withdrawal shall be measured by its net income for such year. However, in no event shall the tax be less than the minimum tax provided by Section 23153.",
     "The provisions of this section shall be applicable only if a taxpayer commenced doing business in this state before January 1, 1972."]
  -- CA:23223@RTC23223.19711
  | .separateLaunch =>
    ["(a) When any taxpayer commences to do business in this state for the first time in any taxable year other than the year of incorporation or qualification, its tax for that taxable year and for the succeeding taxable year shall be computed in accordance with the provisions of Section 23222 relative to first and second taxable years, a credit being allowed for any tax payable under Section 23153 for the year in which it commences to do business.",
     "(b) The provisions of subdivision (a) shall be applicable only if a taxpayer commenced doing business in this state before January 1, 1972."]
  -- CA:23224@RTC23224.19711
  | .fromIncomeOld =>
    ["(a) Notwithstanding the provisions of Section 23222 and Section 23223, if a corporation, which has been subject to the provisions of Chapter 3 commences to do business in this state, its tax shall be computed as follows:",
     "(1) Such corporation shall pay a tax under Chapter 3 for the whole of the year it commences to do such business;",
     "(2) Such corporation shall, for the taxable year succeeding the year it commences to do business in this state, pay a tax under this chapter measured by its income for that taxable year;",
     "(3) Such corporation shall, for its third taxable year, pay a tax, under this chapter, measured by its income for its second taxable year;",
     "(4) Notwithstanding any other provisions of this part, such corporation shall file its return for such second and third taxable years on or before the 15th day of the third month following the close of its second taxable year.",
     "(b) The provisions of subdivision (a) shall be applicable only if a taxpayer commenced doing business in this state before January 1, 1972."]
  -- CA:23224.5@RTC23224.5.1977552
  | .fromIncome =>
    ["(a) After December 31, 1971, if a corporation which has been subject to the provisions of Chapter 3 commences to do business in this state, such corporation shall pay a tax under Chapter 3 for the whole of the taxable year it commences to do such business.",
     "(b) For the purposes of Sections 23151.1 and 23183.1, the first taxable year subsequent to the taxable year the corporation commences to do such business (as described in subdivision (a)) shall be treated as the taxable year of commencement."]
  -- CA:23225@RTC23225.19933134
  | .adjusted =>
    ["The adjusted tax, as provided in Sections 23222 to 23224.5, inclusive, for any taxable year in excess of the prepayment for that year, shall be due and payable as provided in Article 2 (commencing with Section 18601) of Chapter 2 of Part 10.2."]
  -- CA:23226@RTC23226.1977552
  | .defer =>
    ["In the case of the taxpayer taxable in the manner provided in Sections 23222 to 23224.5, inclusive, reporting income from any source on a deferred basis, the Franchise Tax Board is authorized to distribute or apportion such income, or deductions applicable thereto, if it determines that such distribution or apportionment is necessary in order to prevent avoidance of taxes or clearly to reflect the income of the taxpayer."]
  -- CA:23251@RTC23251.198493826.2
  | .adopt368 =>
    ["The term “reorganization,” as used in this chapter, shall have the same meaning as that term is defined in Section 368 of the Internal Revenue Code."]
  -- US:368
  | .forms =>
    ["For purposes of parts I and II and this part, the term “reorganization” means—",
     "a statutory merger or consolidation;",
     "the acquisition by one corporation, in exchange solely for all or a part of its voting stock (or in exchange solely for all or a part of the voting stock of a corporation which is in control of the acquiring corporation), of stock of another corporation if, immediately after the acquisition, the acquiring corporation has control of such other corporation (whether or not such acquiring corporation had control immediately before the acquisition);",
     "the acquisition by one corporation, in exchange solely for all or a part of its voting stock (or in exchange solely for all or a part of the voting stock of a corporation which is in control of the acquiring corporation), of substantially all of the properties of another corporation, but in determining whether the exchange is solely for stock the assumption by the acquiring corporation of a liability of the other shall be disregarded;",
     "a transfer by a corporation of all or a part of its assets to another corporation if immediately after the transfer the transferor, or one or more of its shareholders (including persons who were shareholders immediately before the transfer), or any combination thereof, is in control of the corporation to which the assets are transferred; but only if, in pursuance of the plan, stock or securities of the corporation to which the assets are transferred are distributed in a transaction which qualifies under section 354, 355, or 356;",
     "a recapitalization;",
     "a mere change in identity, form, or place of organization of one corporation, however effected; or",
     "a transfer by a corporation of all or part of its assets to another corporation in a title 11 or similar case; but only if, in pursuance of the plan, stock or securities of the corporation to which the assets are transferred are distributed in a transaction which qualifies under section 354, 355, or 356.",
     "If a transaction is described in both paragraph (1)(C) and paragraph (1)(D), then, for purposes of this subchapter (other than for purposes of subparagraph (C)), such transaction shall be treated as described only in paragraph (1)(D).",
     "If—",
     "one corporation acquires substantially all of the properties of another corporation,",
     "the acquisition would qualify under paragraph (1)(C) but for the fact that the acquiring corporation exchanges money or other property in addition to voting stock, and",
     "the acquiring corporation acquires, solely for voting stock described in paragraph (1)(C), property of the other corporation having a fair market value which is at least 80 percent of the fair market value of all of the property of the other corporation,",
     "then such acquisition shall (subject to subparagraph (A) of this paragraph) be treated as qualifying under paragraph (1)(C). Solely for the purpose of determining whether clause (iii) of the preceding sentence applies, the amount of any liability assumed by the acquiring corporation shall be treated as money paid for the property.",
     "A transaction otherwise qualifying under paragraph (1)(A), (1)(B), or (1)(C) shall not be disqualified by reason of the fact that part or all of the assets or stock which were acquired in the transaction are transferred to a corporation controlled by the corporation acquiring such assets or stock. A similar rule shall apply to a transaction otherwise qualifying under paragraph (1)(G) where the requirements of subparagraphs (A) and (B) of section 354(b)(1) are met with respect to the acquisition of the assets.",
     "The acquisition by one corporation, in exchange for stock of a corporation (referred to in this subparagraph as “controlling corporation”) which is in control of the acquiring corporation, of substantially all of the properties of another corporation shall not disqualify a transaction under paragraph (1)(A) or (1)(G) if—",
     "no stock of the acquiring corporation is used in the transaction, and",
     "in the case of a transaction under paragraph (1)(A), such transaction would have qualified under paragraph (1)(A) had the merger been into the controlling corporation.",
     "A transaction otherwise qualifying under paragraph (1)(A) shall not be disqualified by reason of the fact that stock of a corporation (referred to in this subparagraph as the “controlling corporation”) which before the merger was in control of the merged corporation is used in the transaction, if—",
     "after the transaction, the corporation surviving the merger holds substantially all of its properties and of the properties of the merged corporation (other than stock of the controlling corporation distributed in the transaction); and",
     "in the transaction, former shareholders of the surviving corporation exchanged, for an amount of voting stock of the controlling corporation, an amount of stock in the surviving corporation which constitutes control of such corporation.",
     "If immediately before a transaction described in paragraph (1) (other than subparagraph (E) thereof), 2 or more parties to the transaction were investment companies, then the transaction shall not be considered to be a reorganization with respect to any such investment company (and its shareholders and security holders) unless it was a regulated investment company, a real estate investment trust, or a corporation which meets the requirements of clause (ii).",
     "A corporation meets the requirements of this clause if not more than 25 percent of the value of its total assets is invested in the stock and securities of any one issuer, and not more than 50 percent of the value of its total assets is invested in the stock and securities of 5 or fewer issuers. For purposes of this clause, all members of a controlled group of corporations (within the meaning of section 1563(a)) shall be treated as one issuer. For purposes of this clause, a person holding stock in a regulated investment company, a real estate investment trust, or an investment company which meets the requirements of this clause shall, except as provided in regulations, be treated as holding its proportionate share of the assets held by such company or trust.",
     "For purposes of this subparagraph the term “investment company” means a regulated investment company, a real estate investment trust, or a corporation 50 percent or more of the value of whose total assets are stock and securities and 80 percent or more of the value of whose total assets are assets held for investment. In making the 50-percent and 80-percent determinations under the preceding sentence, stock and securities in any subsidiary corporation shall be disregarded and the parent corporation shall be deemed to own its ratable share of the subsidiary’s assets, and a corporation shall be considered a subsidiary if the parent owns 50 percent or more of the combined voting power of all classes of stock entitled to vote, or 50 percent or more of the total value of shares of all classes of stock outstanding.",
     "For purposes of this subparagraph, in determining total assets there shall be excluded cash and cash items (including receivables). Government securities, and, under regulations prescribed by the Secretary, assets acquired (through incurring indebtedness or otherwise) for purposes of meeting the requirements of clause (ii) or ceasing to be an investment company.",
     "This subparagraph shall not apply if the stock of each investment company is owned substantially by the same persons in the same proportions.",
     "If an investment company which does not meet the requirements of clause (ii) acquires assets of another corporation, clause (i) shall be applied to such investment company and its shareholders and security holders as though its assets had been acquired by such other corporation. If such investment company acquires stock of another corporation in a reorganization described in section 368(a)(1)(B), clause (i) shall be applied to the shareholders of such investment company as though they had exchanged with such other corporation all of their stock in such company for stock having a fair market value equal to the fair market value of their stock of such investment company immediately after the exchange. For purposes of section 1001, the deemed acquisition or exchange referred to in the two preceding sentences shall be treated as a sale or exchange of property by the corporation and by the shareholders and security holders to which clause (i) is applied.",
     "For purposes of clauses (ii) and (iii), the term “securities” includes obligations of State and local governments, commodity futures contracts, shares of regulated investment companies and real estate investment trusts, and other investments constituting a security within the meaning of the Investment Company Act of 1940 ( 15 U.S.C. 80a–2(a)(36) ).",
     "Repealed. Pub. L. 98–369, div. A, title I, § 174(b)(5)(D) , July 18, 1984 , 98 Stat. 707 ]",
     "A transaction shall fail to meet the requirements of paragraph (1)(C) unless the acquired corporation distributes the stock, securities, and other properties it receives, as well as its other properties, in pursuance of the plan of reorganization. For purposes of the preceding sentence, if the acquired corporation is liquidated pursuant to the plan of reorganization, any distribution to its creditors in connection with such liquidation shall be treated as pursuant to the plan of reorganization.",
     "The Secretary may waive the application of clause (i) to any transaction subject to any conditions the Secretary may prescribe.",
     "For purposes of determining whether a transaction qualifies under paragraph (1)(D)—",
     "in the case of a transaction with respect to which the requirements of subparagraphs (A) and (B) of section 354(b)(1) are met, the term “control” has the meaning given such term by section 304(c), and",
     "in the case of a transaction with respect to which the requirements of section 355 (or so much of section 356 as relates to section 355) are met, the fact that the shareholders of the distributing corporation dispose of part or all of the distributed stock, or the fact that the corporation whose stock was distributed issues additional stock, shall not be taken into account.",
     "For purposes of this part, the term “title 11 or similar case” means—",
     "a case under title 11 of the United States Code, or",
     "a receivership, foreclosure, or similar proceeding in a Federal or State court.",
     "In applying paragraph (1)(G), a transfer of the assets of a corporation shall be treated as made in a title 11 or similar case if and only if—",
     "any party to the reorganization is under the jurisdiction of the court in such case, and",
     "the transfer is pursuant to a plan of reorganization approved by the court.",
     "If a transaction would (but for this subparagraph) qualify both—",
     "under subparagraph (G) of paragraph (1), and",
     "under any other subparagraph of paragraph (1) or under section 332 or 351,",
     "then, for purposes of this subchapter (other than section 357(c)(1)), such transaction shall be treated as qualifying only under subparagraph (G) of paragraph (1).",
     "For purposes of subparagraphs (A) and (B), in the case of a receivership, foreclosure, or similar proceeding before a Federal or State agency involving a financial institution referred to in section 581 or 591, the agency shall be treated as a court.",
     "In the case of a title 11 or similar case, the requirement of clause (ii) of paragraph (2)(E) shall be treated as met if—",
     "no former shareholder of the surviving corporation received any consideration for his stock, and",
     "the former creditors of the surviving corporation exchanged, for an amount of voting stock of the controlling corporation, debt of the surviving corporation which had a fair market value equal to 80 percent or more of the total fair market value of the debt of the surviving corporation.",
     "For purposes of this part, the term “a party to a reorganization” includes—",
     "a corporation resulting from a reorganization, and",
     "both corporations, in the case of a reorganization resulting from the acquisition by one corporation of stock or properties of another.",
     "In the case of a reorganization qualifying under paragraph (1)(B) or (1)(C) of subsection (a), if the stock exchanged for the stock or properties is stock of a corporation which is in control of the acquiring corporation, the term “a party to a reorganization” includes the corporation so controlling the acquiring corporation. In the case of a reorganization qualifying under paragraph (1)(A), (1)(B), (1)(C), or (1)(G) of subsection (a) by reason of paragraph (2)(C) of subsection (a), the term “a party to a reorganization” includes the corporation controlling the corporation to which the acquired assets or stock are transferred. In the case of a reorganization qualifying under paragraph (1)(A) or (1)(G) of subsection (a) by reason of paragraph (2)(D) of that subsection, the term “a party to a reorganization” includes the controlling corporation referred to in such paragraph (2)(D). In the case of a reorganization qualifying under subsection (a)(1)(A) by reason of subsection (a)(2)(E), the term “party to a reorganization” includes the controlling corporation referred to in subsection (a)(2)(E).",
     "For purposes of part I (other than section 304), part II, this part, and part V, the term “control” means the ownership of stock possessing at least 80 percent of the total combined voting power of all classes of stock entitled to vote and at least 80 percent of the total number of shares of all other classes of stock of the corporation."]
  -- US:381
  | .succession =>
    ["In the case of the acquisition of assets of a corporation by another corporation—",
     "in a distribution to such other corporation to which section 332 (relating to liquidations of subsidiaries) applies; or",
     "in a transfer to which section 361 (relating to nonrecognition of gain or loss to corporations) applies, but only if the transfer is in connection with a reorganization described in subparagraph (A), (C), (D), (F), or (G) of section 368(a)(1),",
     "the acquiring corporation shall succeed to and take into account, as of the close of the day of distribution or transfer, the items described in subsection (c) of the distributor or transferor corporation, subject to the conditions and limitations specified in subsections (b) and (c). For purposes of the preceding sentence, a reorganization shall be treated as meeting the requirements of subparagraph (D) or (G) of section 368(a)(1) only if the requirements of subparagraphs (A) and (B) of section 354(b)(1) are met.",
     "Except in the case of an acquisition in connection with a reorganization described in subparagraph (F) of section 368(a)(1)—",
     "The taxable year of the distributor or transferor corporation shall end on the date of distribution or transfer.",
     "For purposes of this section, the date of distribution or transfer shall be the day on which the distribution or transfer is completed; except that, under regulations prescribed by the Secretary, the date when substantially all of the property has been distributed or transferred may be used if the distributor or transferor corporation ceases all operations, other than liquidating activities, after such date.",
     "The corporation acquiring property in a distribution or transfer described in subsection (a) shall not be entitled to carry back a net operating loss or a net capital loss for a taxable year ending after the date of distribution or transfer to a taxable year of the distributor or transferor corporation.",
     "The items referred to in subsection (a) are:",
     "The net operating loss carryovers determined under section 172, subject to the following conditions and limitations:",
     "The taxable year of the acquiring corporation to which the net operating loss carryovers of the distributor or transferor corporation are first carried shall be the first taxable year ending after the date of distribution or transfer.",
     "In determining the net operating loss deduction, the portion of such deduction attributable to the net operating loss carryovers of the distributor or transferor corporation to the first taxable year of the acquiring corporation ending after the date of distribution or transfer shall be limited to an amount which bears the same ratio to the taxable income (determined without regard to a net operating loss deduction) of the acquiring corporation in such taxable year as the number of days in the taxable year after the date of distribution or transfer bears to the total number of days in the taxable year.",
     "For the purpose of determining the amount of the net operating loss carryovers under section 172(b)(2), a net operating loss for a taxable year (hereinafter in this subparagraph referred to as the “loss year”) of a distributor or transferor corporation which ends on or before the end of a loss year of the acquiring corporation shall be considered to be a net operating loss for a year prior to such loss year of the acquiring corporation. For the same purpose, the taxable income for a “prior taxable year” (as the term is used in section 172(b)(2)) shall be computed as provided in such section; except that, if the date of distribution or transfer is on a day other than the last day of a taxable year of the acquiring corporation—",
     "such taxable year shall (for the purpose of this subparagraph only) be considered to be 2 taxable years (hereinafter in this subparagraph referred to as the “pre-acquisition part year” and the “post-acquisition part year”);",
     "the pre-acquisition part year shall begin on the same day as such taxable year begins and shall end on the date of distribution or transfer;",
     "the post-acquisition part year shall begin on the day following the date of distribution or transfer and shall end on the same day as the end of such taxable year;",
     "the taxable income for such taxable year (computed with the modifications specified in section 172(b)(2)(A) but without a net operating loss deduction) shall be divided between the pre-acquisition part year and the post-acquisition part year in proportion to the number of days in each;",
     "the net operating loss deduction for the pre-acquisition part year shall be determined as provided in section 172(b)(2)(B), 1 1 See References in Text note below. but without regard to a net operating loss year of the distributor or transferor corporation; and",
     "the net operating loss deduction for the post-acquisition part year shall be determined as provided in section 172(b)(2)(B). 1",
     "In the case of a distribution or transfer described in subsection (a)—",
     "the earnings and profits or deficit in earnings and profits, as the case may be, of the distributor or transferor corporation shall, subject to subparagraph (B), be deemed to have been received or incurred by the acquiring corporation as of the close of the date of the distribution or transfer; and",
     "a deficit in earnings and profits of the distributor, transferor, or acquiring corporation shall be used only to offset earnings and profits accumulated after the date of transfer. For this purpose, the earnings and profits for the taxable year of the acquiring corporation in which the distribution or transfer occurs shall be deemed to have been accumulated after such distribution or transfer in an amount which bears the same ratio to the undistributed earnings and profits of the acquiring corporation for such taxable year (computed without regard to any earnings and profits received from the distributor or transferor corporation, as described in subparagraph (A) of this paragraph) as the number of days in the taxable year after the date of distribution or transfer bears to the total number of days in the taxable year.",
     "The capital loss carryover determined under section 1212, subject to the following conditions and limitations:",
     "The taxable year of the acquiring corporation to which the capital loss carryover of the distributor or transferor corporation is first carried shall be the first taxable year ending after the date of distribution or transfer.",
     "The capital loss carryover shall be a short-term capital loss in the taxable year determined under subparagraph (A) but shall be limited to an amount which bears the same ratio to the capital gain net income (determined without regard to a short-term capital loss attributable to capital loss carryover), if any, of the acquiring corporation in such taxable year as the number of days in the taxable year after the date of distribution or transfer bears to the total number of days in the taxable year.",
     "For purposes of determining the amount of such capital loss carryover to taxable years following the taxable year determined under subparagraph (A), the capital gain net income in the taxable year determined under subparagraph (A) shall be considered to be an amount equal to the amount determined under subparagraph (B).",
     "The acquiring corporation shall use the method of accounting used by the distributor or transferor corporation on the date of distribution or transfer unless different methods were used by several distributor or transferor corporations or by a distributor or transferor corporation and the acquiring corporation. If different methods were used, the acquiring corporation shall use the method or combination of methods of computing taxable income adopted pursuant to regulations prescribed by the Secretary.",
     "In any case in which inventories are received by the acquiring corporation, such inventories shall be taken by such corporation (in determining its income) on the same basis on which such inventories were taken by the distributor or transferor corporation, unless different methods were used by several distributor or transferor corporations or by a distributor or transferor corporation and the acquiring corporation. If different methods were used, the acquiring corporation shall use the method or combination of methods of taking inventory adopted pursuant to regulations prescribed by the Secretary.",
     "The acquiring corporation shall be treated as the distributor or transferor corporation for purposes of computing the depreciation allowance under sections 167 and 168 on property acquired in a distribution or transfer with respect to so much of the basis in the hands of the acquiring corporation as does not exceed the adjusted basis in the hands of the distributor or transferor corporation.",
     "",
     "If the acquiring corporation acquires installment obligations (the income from which the distributor or transferor corporation reports on the installment basis under section 453) the acquiring corporation shall, for purposes of section 453, be treated as if it were the distributor or transferor corporation.",
     "If the acquiring corporation assumes liability for bonds of the distributor or transferor corporation issued at a discount or premium, the acquiring corporation shall be treated as the distributor or transferor corporation after the date of distribution or transfer for purposes of determining the amount of amortization allowable or includible with respect to such discount or premium.",
     "The acquiring corporation shall be entitled to deduct, as if it were the distributor or transferor corporation, expenses deferred under section 616 (relating to certain development expenditures) if the distributor or transferor corporation has so elected.",
     "The acquiring corporation shall be considered to be the distributor or transferor corporation after the date of distribution or transfer for the purpose of determining the amounts deductible under section 404 with respect to pension plans, employees’ annuity plans, and stock bonus and profit-sharing plans.",
     "If the acquiring corporation is entitled to the recovery of any amounts previously deducted by (or allowable as credits to) the distributor or transferor corporation, the acquiring corporation shall succeed to the treatment under section 111 which would apply to such amounts in the hands of the distributor or transferor corporation.",
     "The acquiring corporation shall be treated as the distributor or transferor corporation after the date of distribution or transfer for purposes of applying section 1033.",
     "The dividend carryover (described in section 564) to taxable years ending after the date of distribution or transfer.",
     "",
     "If the acquiring corporation—",
     "assumes an obligation of the distributor or transferor corporation which, after the date of the distribution or transfer, gives rise to a liability, and",
     "such liability, if paid or accrued by the distributor or transferor corporation, would have been deductible in computing its taxable income,",
     "the acquiring corporation shall be entitled to deduct such items when paid or accrued, as the case may be, as if such corporation were the distributor or transferor corporation. This paragraph shall not apply if such obligations are reflected in the amount of stock, securities, or property transferred by the acquiring corporation to the transferor corporation for the property of the transferor corporation.",
     "If the acquiring corporation pays a deficiency dividend (as defined in section 547(d)) with respect to the distributor or transferor corporation, such distributor or transferor corporation shall, with respect to such payments, be entitled to the deficiency dividend deduction provided in section 547.",
     "The acquiring corporation shall be considered to be the distributor or transferor corporation for the purpose of determining the applicability of section 613(c)(3) (relating to extraction of ores or minerals from the ground).",
     "Contributions made in the taxable year ending on the date of distribution or transfer and the 4 prior taxable years by the distributor or transferor corporation in excess of the amount deductible under section 170(b)(2) for such taxable years shall be deductible by the acquiring corporation for its taxable years which begin after the date of distribution or transfer, subject to the limitations imposed in section 170(b)(2). In applying the preceding sentence, each taxable year of the distributor or transferor corporation beginning on or before the date of distribution or transfer shall be treated as a prior taxable year with reference to the acquiring corporation’s taxable years beginning after such date.",
     "The carryover of disallowed business interest described in section 163(j)(2) to taxable years ending after the date of distribution or transfer.",
     "",
     "If the acquiring corporation is an insurance company taxable under subchapter L, there shall be taken into account (to the extent proper to carry out the purposes of this section and of subchapter L, and under such regulations as may be prescribed by the Secretary) the items required to be taken into account for purposes of subchapter L in respect of the distributor or transferor corporation.",
     "If the acquiring corporation pays a deficiency dividend (as defined in section 860(f)) with respect to the distributor or transferor corporation, such distributor or transferor corporation shall, with respect to such payments, be entitled to the deficiency dividend deduction provided in section 860.",
     "The acquiring corporation shall take into account (to the extent proper to carry out the purposes of this section and section 38, and under such regulations as may be prescribed by the Secretary) the items required to be taken into account for purposes of section 38 in respect of the distributor or transferor corporation.",
     "The acquiring corporation shall take into account (to the extent proper to carry out the purposes of this section and section 53, and under such regulations as may be prescribed by the Secretary) the items required to be taken into account for purposes of section 53 in respect of the distributor or transferor corporation.",
     "The acquiring corporation shall take into account (to the extent proper to carry out the purposes of this section and subchapter U, and under such regulations as may be prescribed by the Secretary) the items required to be taken into account for purposes of subchapter U in respect of the distributor or transferor corporation."]
  -- CA:23253@RTC23253.200086256
  | .transferor =>
    ["Section 381(b) of the Internal Revenue Code, relating to operating rules, shall apply in determining the close of the taxable year. If a short period year is required by use of Section 381(b) of the Internal Revenue Code, the transferor’s short year tax shall be computed using the provisions of Section 23151.1 for general corporations or Section 23181 for banks and financial corporations."]
  -- CA:24471@RTC24471.199111782
  | .creditItems =>
    ["Section 381(c) of the Internal Revenue Code, relating to items of the distributor or transferor corporation, is modified to provide that, in lieu of paragraph (24), relating to credit under Section 38, and paragraph (25), relating to credit under Section 53, the acquiring corporation shall take into account (to the extent proper to carry out the purposes of Section 381 of the Internal Revenue Code) the items required to be taken into account for purposes of each credit allowable under this part with respect to the distributor or transferor corporation."]
  -- CA:23281@RTC23281.20163484
  | .resume =>
    ["(a) (1) When a taxpayer ceases to do business within the state during any taxable year and does not dissolve or withdraw from the state during that year, and does not resume doing business during the succeeding taxable year, its tax for the taxable year in which it resumes doing business prior to January 1, 2000, shall be the greater of the following:",
     "(A) The tax computed upon the basis of the net income of the income year in which it ceased doing business, except where the income has already been included in the measure of a tax imposed by this chapter.",
     "(B) The minimum tax prescribed in Section 23153.",
     "(2) When a taxpayer ceases to do business within the state during any taxable year and does not dissolve or withdraw from the state during that year, and does not resume doing business during the succeeding taxable year, its tax for the taxable year in which it resumes doing business, on or after January 1, 2000, shall be according to or measured by its net income for the taxable year in which it resumes doing business.",
     "(b) The tax shall be due and payable at the time the corporation resumes doing business, or on or before the due date of the return for its taxable year, whichever is later. All the provisions of this part relating to delinquent taxes shall be applicable to the tax if it is not paid on or before its due date.",
     "(c) This section does not apply to a corporation that became subject to Chapter 3 (commencing with Section 23501) after it discontinued doing business in this state (see Section 23224.5).",
     "(d) The amendments made to this section by the act adding this subdivision shall apply to taxable years beginning on or after January 1, 2016."]
  -- CA:23282@RTC23282.200086258
  | .revival =>
    ["(a) The tax imposed upon any taxpayer which has suffered the suspension or forfeiture provided in Section 23301, and which revives in any taxable year other than the taxable year in which suspension or forfeiture occurred, shall be computed in the same manner as provided in Sections 23222 to 23224, inclusive, relative to the computation of taxes upon taxpayers commencing to do business for the first time after incorporation or qualification. In addition to the taxes, penalties, and interest specified in Section 23305, such taxpayer shall prepay a tax in an amount equal to the minimum tax provided for in Section 23153 as a condition precedent to the issuance of a certificate of revivor.",
     "(b) After December 31, 1971, and before January 1, 2000, the tax imposed upon any taxpayer which has suffered the suspension or forfeiture provided in Section 23301, and which revives in any taxable year other than the taxable year in which suspension or forfeiture occurred, shall be—",
     "(1) In the case of a taxpayer which was doing business in the year next preceding the year in which revivor took place, computed upon the basis of the net income for that next preceding income year,",
     "(2) In the case of a taxpayer which resumed doing business in the year of revivor, computed upon the basis of the net income for the year in which it ceased doing business, unless such income is or has otherwise been subject to tax,",
     "(3) In the case of a taxpayer which first commences to do business in the year of revivor, the minimum tax provided in Section 23153,",
     "(4) In no event less than the minimum tax provided in Section 23153.",
     "In addition to the taxes, penalties, and interest specified in Section 23305, such taxpayer shall prepay the minimum tax imposed by this subdivision as a condition precedent to the issuance of a certificate of revivor.",
     "(c) After December 31, 1999, the tax imposed upon any taxpayer that has suffered the suspension or forfeiture provided in Section 23301, and that revives in any taxable year other than the taxable year in which suspension or forfeiture occurred, shall be computed upon the basis of the net income for the taxable year in which it revives, but in no event less than the minimum tax provided in Section 23153."]
  -- CA:23301@RTC23301.202480121
  | .defaultForTax =>
    ["Except for the purposes of filing an application for exempt status or amending the articles of incorporation or organization as necessary either to perfect that application or to set forth a new name, the powers, rights, and privileges of a domestic taxpayer may be suspended, and the exercise of the powers, rights, and privileges of a foreign taxpayer in this state may be forfeited, if any of the following conditions occur:",
     "(a) If any tax, penalty, or interest, or any portion thereof, that is due and payable under Chapter 4 (commencing with Section 19001) of Part 10.2, or under this part, either at the time the return is required to be filed or on or before the 15th day of the 9th month following the close of the taxable year, is not paid on or before 6 p.m. on the last day of the 12th month after the close of the taxable year.",
     "(b) If any tax, penalty, or interest, or any portion thereof, due and payable under Chapter 4 (commencing with Section 19001) of Part 10.2, or under this part, upon notice and demand from the Franchise Tax Board, is not paid on or before 6 p.m. on the last day of the 11th month following the due date of the tax.",
     "(c) If any liability, or any portion thereof, which is due and payable under Article 7 (commencing with Section 19131) of Chapter 4 of Part 10.2, is not paid on or before 6 p.m. on the last day of the 11th month following the date that the tax liability is due and payable."]
  -- CA:23301.5@RTC23301.5.20232093
  | .nonfiler =>
    ["Except for the purposes of filing an application for exempt status or amending the articles of incorporation or organization as necessary either to perfect that application or to set forth a new name, the powers, rights, and privileges of a domestic taxpayer may be suspended, and the exercise of the powers, rights, and privileges of a foreign taxpayer in this state may be forfeited, if a taxpayer fails to file a tax return required by this part."]
  -- CA:23301.6@RTC23301.6.20232094
  | .mustRegister =>
    ["Sections 23301, 23301.5, and 23775 shall apply to a foreign taxpayer only if the taxpayer is qualified or registered to do business in California. A taxpayer that is required under Section 2105 or 17708.02 of the Corporations Code to qualify or register to do business shall not be deemed to have qualified or registered to do business for purposes of this article unless the taxpayer has in fact qualified or registered with the Secretary of State."]
  -- CA:23305.5@RTC23305.5.20143254
  | .includesLLC =>
    ["For purposes of this article:",
     "(a) “Taxpayer” means either:",
     "(1) A corporation subject to tax under this chapter.",
     "(2) A business entity organized under a statute or law, under a state or a federally recognized Indian tribe, under another jurisdiction, if the statute or law describes or refers to the entity as a limited liability company or if regulations of the Franchise Tax Board identify a business entity organized under the laws of a foreign country as a limited liability company.",
     "(b) With regard to a limited liability company:",
     "(1) “Articles of incorporation” shall include a limited liability company’s articles of organization.",
     "(2) “Tax” shall include the tax and fee imposed by Sections 17941 and 17942, or former Sections 23091 and 23092, respectively."]
  -- CA:23302@RTC23302.20232095
  | .transmit =>
    ["(a) Forfeiture or suspension of a taxpayer’s powers, rights, and privileges pursuant to Section 23301, 23301.5, or 23775 shall occur and become effective only as expressly provided in this section in conjunction with Section 21020, which requires notice prior to the suspension of a taxpayer’s powers, rights, and privileges.",
     "(b) The notice requirements of Section 21020 shall also apply to any forfeiture of a taxpayer’s powers, rights, and privileges pursuant to Section 23301, 23301.5, or 23775 and to any voidability pursuant to subdivision (d) of Section 23304.1.",
     "(c) The Franchise Tax Board shall transmit the names of taxpayers to the Secretary of State as to which the suspension or forfeiture provisions of Section 23301, 23301.5, or 23775 are or become applicable, and the suspension or forfeiture therein provided for shall thereupon become effective. The certificate of the Secretary of State shall be prima facie evidence of the suspension or forfeiture.",
     "(d) If a taxpayer’s powers, rights, and privileges are forfeited or suspended pursuant to Section 23301, 23301.5, or 23775, without limiting any other consequences of such forfeiture or suspension, the taxpayer shall not be entitled to sell, transfer, or exchange real property in California during the period of forfeiture or suspension."]
  -- CA:21020@RTC21020.198815732
  | .sixtyDays =>
    ["For the purposes of Part 11 (commencing with Section 23001) of Division 2 only, a taxpayer shall not be suspended pursuant to Section 23301, 23301.5, or 23775 unless the board has mailed a notice preliminary to suspension which indicates that the taxpayer will be suspended by a date certain pursuant to Section 23301, 23301.5, or 23775, as the case may be. The notice preliminary to suspension shall be mailed to the taxpayer at least 60 days before the date certain."]
  -- CA:23303@RTC23303.20232096
  | .continues =>
    ["Notwithstanding the provisions of Section 23301 or 23301.5, any taxpayer that transacts business or receives income within the period of its suspension or forfeiture shall be subject to tax under the provisions of this chapter."]
  -- CA:23561@RTC23561.200677358
  | .dissolution =>
    ["No decree of dissolution shall be made and entered by any court, nor shall the county clerk of any county or the Secretary of State file any such decree, or file any other document by which the term of existence of any taxpayer shall be reduced or terminated, nor shall the Secretary of State file any certificate of the surrender by a foreign corporation of its right to do intrastate business in this State if the corporate powers, rights, and privileges of the corporation have been suspended or forfeited by the Franchise Tax Board for failure to pay the tax, penalties, or interest due under this part or Part 10.2 (commencing with Section 18401)."]
  -- CA:23304.1@RTC23304.1.20143253
  | .contracts =>
    ["(a) Every contract made in this state by a taxpayer during the time that the taxpayer’s powers, rights, and privileges are suspended or forfeited pursuant to Section 23301, 23301.5, or 23775 shall, subject to Section 23304.5, be voidable at the request of any party to the contract other than the taxpayer.",
     "(b) If a foreign taxpayer that neither is qualified to do business nor has an account number from the Franchise Tax Board, fails to file a tax return required under this part, any contract made in this state by that taxpayer during the applicable period specified in subdivision (c) shall, subject to Section 23304.5, be voidable at the request of any party to the contract other than the taxpayer.",
     "(c) (1) For purposes of subdivision (b), the applicable period shall be the period beginning on January 1, 1991, or the first day of the taxable year for which the taxpayer has failed to file a return, whichever is later, and ending on the earlier of the date the taxpayer qualified to do business in this state or the date the taxpayer obtained an account number from the Franchise Tax Board.",
     "(2) With regard to a limited liability company, the applicable period shall be the period beginning on January 1, 2014, or the first day of the taxable year for which the taxpayer has failed to file a return, whichever is later, and ending on the earlier of the date the taxpayer qualified to do business in this state or on the date the taxpayer obtained an account number from the Franchise Tax Board.",
     "(d) If a taxpayer fails to file a tax return required under this part, to pay any tax or other amount owing to the Franchise Tax Board under this part or to file any statement or return required under Section 23772 or 23774, within 60 days after the Franchise Tax Board mails a written demand therefor, any contract made in this state by the taxpayer during the period beginning at the end of the 60-day demand period and ending on the date relief is granted under Section 23305.1, or the date the taxpayer qualifies to do business in this state, whichever is earlier, shall be voidable at the request of any party to the contract other than the taxpayer. This subdivision shall apply only to a taxpayer if the taxpayer has an account number from the Franchise Tax Board, but has not qualified to do business under the Corporations Code. In the case of a taxpayer that has not complied with the 60-day demand, the taxpayer’s name, Franchise Tax Board account number, date of the demand, date of the first day after the end of the 60-day demand period, and the fact that the taxpayer did not within that period pay the tax or other amount or file the statement or return, as the case may be, shall be a matter of public record."]
  -- CA:23304.5@RTC23304.5.19909268
  | .hearing =>
    ["A party that has the right to declare a contract to be voidable pursuant to Section 23304.1 may exercise that right only in a lawsuit brought by either party with respect to the contract in a court of competent jurisdiction and the rights of the parties to the contract shall not be affected by Section 23304. 1 except to the extent expressly provided by a final judgment of the court, which judgment shall not be issued unless the taxpayer is allowed a reasonable opportunity to cure the voidability under Section 23305.1. If the court finds that the contract is voidable under Section 23304.1, the court shall order the contract to be rescinded. However, in no event shall the court order rescission of a taxpayer’s contract unless the taxpayer receives full restitution of the benefits provided by the taxpayer under the contract."]
  -- CA:23305.1@RTC23305.1.20232097
  | .cured =>
    ["(a) A taxpayer may make application to the Franchise Tax Board for relief from the voidability provisions of Section 23304.1. To be relieved from voidability, the taxpayer shall do all of the following:",
     "(1) Provide the Franchise Tax Board with an application for relief from contract voidability in a form and manner prescribed by the Franchise Tax Board.",
     "(2) Include on the application the period for which relief is requested in accordance with subdivision (b).",
     "(3) File any tax returns required to be filed under this part with the Franchise Tax Board, including returns for the period for which relief is requested.",
     "(4) Pay any tax, additions to tax, penalties, interest, and any other amounts owing to the Franchise Tax Board, including any liability attributable to the period for which relief is requested.",
     "(5) Pay any penalty imposed under subdivision (b) for the period for which relief is requested.",
     "(6) In the case of a taxpayer that applies for and enters into an approved voluntary disclosure agreement in accordance with Article 8 (commencing with Section 19191) of Chapter 4 of Part 10.2, for purposes of this section, the taxpayer shall be considered to have met the requirements of paragraphs (3), (4), and (5) if the taxpayer fulfills to the satisfaction of the Franchise Tax Board all the specifications of the voluntary disclosure agreement within the meaning of paragraph (2) of subdivision (d) of Section 19191 and if the Franchise Tax Board has not found that any of the circumstances described in Section 19194 has rendered the voluntary disclosure agreement null and void.",
     "(b) (1) Except as provided in paragraph (2), both of the following shall apply:",
     "(A) The period for which relief is requested shall begin on the date that one of the taxpayer’s taxable years begins and ends on the date that relief is granted.",
     "(B) The Franchise Tax Board shall assess a daily penalty equal to one hundred dollars ($100) for each day of the period for which relief from voidability is granted, but not to exceed a total penalty equal to the amount of the tax for the period for which relief is requested.",
     "(2) If an application for relief from voidability is filed for a period in which an application for revivor has been filed and the certificate of revivor has been issued, all of the following shall apply:",
     "(A) The period for which relief is requested shall begin on the date the taxpayer’s powers, rights, and privileges had been suspended or forfeited and ends on the date relief is granted.",
     "(B) The Franchise Tax Board shall assess a daily penalty equal to one hundred dollars ($100) for each day of the period for which relief from voidability is granted, but not to exceed a total penalty equal to that amount of the tax that would be imposed under Sections 17941 and 17942 or Section 23151 and, except as provided in subparagraph (C), that penalty shall be equal to no less than the amount of the minimum tax provided under Section 17941 or 23153 for the period for which relief is requested.",
     "(C) In the case of an exempt organization or trust subject to Article 2 (commencing with Section 23731) of Chapter 4 (the tax on unrelated business taxable income), the daily penalty provided in subparagraph (B) shall not exceed a total penalty equal to the amount of tax imposed upon its unrelated business taxable income for the period for which relief is requested.",
     "(3) Any penalty imposed under this subdivision shall, subject to Section 23305.2, be due and payable on demand by the Franchise Tax Board.",
     "(c) (1) Upon satisfaction of the conditions specified in subdivision (a), including through the application of Section 23305.2, the following shall apply:",
     "(A) All contracts entered into during the period for which relief is granted that have not been rescinded by a final court order pursuant to Section 23304.5 may be enforced in the same manner and to the same extent, with regard to both the parties to the contract and any third parties, as if the contract had never been voidable.",
     "(B) Any sale, transfer, or exchange of real property in California during the period for which relief is granted and which the taxpayer at that time was not entitled to sell, transfer, or exchange by reason of subdivision (d) of Section 23302 and which has not been rescinded by a final court order pursuant to Section 23304.5, shall be as valid as if the taxpayer had not been subject to subdivision (d) of Section 23302 at the time of the sale, transfer, or exchange.",
     "(2) Upon being granted relief from voidability, the Franchise Tax Board shall certify that relief to the taxpayer in a form and manner as prescribed by the Franchise Tax Board. The certificate shall be issued or mailed to the taxpayer, or as directed by the taxpayer, and shall indicate the period for which relief is granted.",
     "(d) The fact that a certificate of relief from voidability was issued pursuant to this section and the information contained on that certificate shall be subject to public disclosure. The certificate shall be prima facie evidence of the relief from voidability for contracts entered into during the period of relief stated on the certificate and the certificate may be recorded in the office of the county recorder of any county of this state.",
     "(e) Subject to limitations set forth in Section 17 of Chapter 926 of the Statutes of 1990, a taxpayer that received a certificate of revivor between January 1, 1990, and January 1, 1991, may apply for relief from voidability under this section."]
  -- CA:23305@RTC23305.199110826
  | .reinstated =>
    ["Any taxpayer which has suffered the suspension or forfeiture provided for in Section 23301 or 23301.5 may be relieved therefrom upon making application therefor in writing to the Franchise Tax Board and upon the filing of all tax returns required under this part, and the payment of the tax, additions to tax, penalties, interest, and any other amounts for nonpayment of which the suspension or forfeiture occurred, together with all other taxes, additions to tax, penalties, interest, and any other amounts due under this part, and upon the issuance by the Franchise Tax Board of a certificate of revivor. Application for the certificate on behalf of any taxpayer which has suffered suspension or forfeiture may be made by any stockholder or creditor, by a majority of the surviving trustees or directors thereof, by an officer, or by any other person who has interest in the relief from suspension or forfeiture."]
  -- CA:23305.2@RTC23305.2.199760568
  | .secured =>
    ["Notwithstanding Sections 23305 and 23305.1 that require a taxpayer to pay any liability to the Franchise Tax Board as a condition to revivor or relief from voidability, the Franchise Tax Board shall issue a certificate of revivor under Section 23305, or of relief from voidability under Section 23305.1, if the taxpayer provides the Franchise Tax Board with an assumption of liability, or a bond, deposit, or other security for taxpayer’s liability, that is acceptable to the Franchise Tax Board. The Franchise Tax Board shall notify the person filing the application for revivor or relief from voidability of the amount of the bond, deposit, or other security, or of the terms of an assumption of liability, that must be furnished as a condition of the revivor or the relief from voidability. Obtaining revivor or voidability relief by securing the debt pursuant to this section shall not constitute an admission of liability by the taxpayer, nor relieve the taxpayer or any individual or corporation from liability for any taxes, additions to tax, penalties, or interest imposed by this part. A taxpayer that provides an assumption of liability or a bond, deposit, or other security to obtain revivor or relief from voidability may, notwithstanding Section 23305 or 23305.1, file any returns required under those sections within a reasonable time after relief is granted by the Franchise Tax Board."]
  -- CA:23305a@RTC23305a.202480122
  | .endorsement =>
    ["Before the certificate of revivor is issued by the Franchise Tax Board, it shall obtain from the Secretary of State an endorsement upon the application of the fact that the name of the taxpayer then meets the requirements of subdivision (b) of Section 201 or subdivision (b) of Section 17701.08 of the Corporations Code in the case of a domestic taxpayer or of subdivision (b) of Section 2106 or Section 17708.05 of the Corporations Code in the case of a foreign taxpayer that has qualified to do business. The reference to amendment of the articles of incorporation to set forth a new name contained in Sections 23301, 23301.5, and 23775 includes in the case of a foreign taxpayer the filing of an amended statement and designation to set forth its new name or to set forth an assumed name under subdivision (b) of Section 2106 or Section 17708.05 of the Corporations Code. Upon the issuance of the certificate by the Franchise Tax Board the taxpayer therein named shall become reinstated but the reinstatement shall be without prejudice to any action, defense, or right which has accrued by reason of the original suspension or forfeiture, except that contracts which were voidable pursuant to Section 23304.1, but which have not been rescinded pursuant to Section 23304.5, may have that voidability cured in accordance with Section 23305.1. The certificate of revivor shall be prima facie evidence of the reinstatement and the certificate may be recorded in the office of the county recorder of any county of this state."]
  -- CA:23305b@RTC23305b.20232099
  | .limited =>
    ["Notwithstanding Section 23305, the Franchise Tax Board may revive a taxpayer to good standing without full payment of the taxes, penalties, and interest due if it determines that the revivor will improve the prospects for collection of the full amount due. This revivor may be limited as to time or may limit the functions the revived taxpayer can perform, or both. The taxpayer’s powers, rights, and privileges may again be suspended or forfeited if the Franchise Tax Board determines that the prospects for collection of the full amount due have not been improved by the revivor of the taxpayer."]
  -- CA:23305c@RTC23305c.202320910
  | .sos =>
    ["(a) Upon issuance of the certificate of revivor, the Franchise Tax Board shall transmit to the Secretary of State the revived taxpayer’s name and its entity number.",
     "(b) The taxpayer’s name and number, the fact that the taxpayer’s powers, rights, and privileges have been revived and the effective date of the revivor shall be a matter of public record.",
     "(c) If the Franchise Tax Board determines that a suspension or forfeiture was in error by the Franchise Tax Board, the Franchise Tax Board shall, in connection with the revivor, indicate that the taxpayer is “restored.” The status of the restored taxpayer shall be retroactive to the date of suspension or forfeiture as if there had been no suspension or forfeiture.",
     "(d) If the Franchise Tax Board determines that the mailing of the 60-day demand notice referred to in subdivision (d) of Section 23304.1 was in error or that the Franchise Tax Board’s original determination as to compliance with the 60-day demand notice was in error, the Franchise Tax Board’s revised conclusions also shall be part of the public record referred to in that subdivision."]
  -- CA:23305d@RTC23305d.199092616
  | .evidentiary =>
    ["A certificate of suspension or forfeiture from the Franchise Tax Board setting forth that the suspended or forfeited taxpayer has been notified of its liability for tax or requirement to file a return under this part and that the tax has not been paid or the return has not been filed, shall constitute prima facie evidence of the facts."]
  -- CA:23305e@RTC23305e.202320911
  | .verification =>
    ["(a) The Franchise Tax Board may provide letters of good standing, verifying a taxpayer’s status for doing business in California, at a charge reflecting the reasonable costs to the department of responding to these requests.",
     "(b) Fees received under this section shall be handled in accordance with Section 19604."]
  -- CA:23310@RTC23310.20186793
  | .unpaid =>
    ["(a) The Franchise Tax Board may abate, upon written request by a qualified entity, unpaid qualified taxes, interest, and penalties for the taxable years in which the qualified entity certifies, under penalty of perjury, that it was not doing business, within the meaning of subdivision (a) of Section 23101, has ceased doing business, and does not have any remaining assets in the business.",
     "(b) For purposes of this section:",
     "(1) “Qualified entity” means a domestic corporation subject to Division 1 (commencing with Section 100) of Title 1 of the Corporations Code or a domestic limited liability company subject to Title 2.6 (commencing with Section 17701.01) of the Corporations Code that satisfies either of the following conditions:",
     "(A) Was never doing business, within the meaning of subdivision (a) of Section 23101, in this state at any time after the time of its incorporation in this state.",
     "(B) Was previously doing business, within the meaning of subdivision (a) of Section 23101, and has filed all returns required under Section 18601, 18633, or 18633.5 for the tax years prior to cessation of doing business.",
     "(2) “Qualified taxes, interest, and penalties” means tax imposed under Section 17941 or 23153, and associated interest and penalties, and any penalties imposed under Section 19141. “Qualified taxes, interest, and penalties” does not include tax imposed under Section 17942, 23501, or 23731, or associated interest or penalties, and does not include additional tax, penalties, or interest resulting from a final or pending state or federal audit.",
     "(c) In no instance shall the taxes abated pursuant to subdivision (a) exceed the minimum or annual tax imposed under Section 17941 or 23153.",
     "(d) A qualified entity shall establish that it has ceased all business operations and has no remaining assets at the time of filing the request for abatement pursuant to this section.",
     "(e) The abatement of unpaid qualified tax, interest, and penalties pursuant to this section is conditioned on the dissolution of a corporation or the cancellation of a limited liability company of the qualified entity with the Secretary of State prior to the abatement.",
     "(f) (1) The Franchise Tax Board may prescribe any regulations that may be necessary or appropriate to implement the purposes of this section.",
     "(2) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any standard, criterion, procedure, determination, rule, notice, or guideline established or issued by the Franchise Tax Board pursuant to this section."]
  -- CA:23311@RTC23311.20186794
  | .concealed =>
    ["(a) If a qualified entity, as defined by Section 23310, has been dissolved or canceled as described by Section 23310, but continues to do business within the meaning of subdivision (a) of Section 23101, or has any remaining assets which were not disclosed by the qualified entity at the time of request for abatement under Section 23310, the total tax, interest, and penalties that were abated pursuant to Section 23310 shall be immediately due and payable. In addition, a penalty in an amount equal to 50 percent of the total tax abated pursuant to Section 23310, plus accrued interest payable pursuant to Section 19101 on that amount for the period or periods beginning on the last date prescribed by law for the payment of that tax, determined without regard to extensions, and ending on the date the tax was abated, shall be imposed.",
     "(b) The penalty imposed by this section is in addition to any other penalty imposed under Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401) and Part 11 (commencing with Section 23001).",
     "(c) Article 3 (commencing with Section 19031) of Chapter 4 of Part 10.2, relating to deficiency assessments, shall not apply with respect to the assessment or collection of any penalty imposed by subdivision (a) or to previously abated tax, interest, and penalties that are due and payable pursuant to this section."]
  -- CA:23361@RTC23361.200086262
  | .railroad =>
    ["“Affiliated group” means one or more chains of corporations connected through stock ownership with a common parent corporation if during the period when the income was accrued or realized and on the 16th day of the first month after the close of the taxable year—",
     "(a) At least 80 percent of the stock of each of the corporations, except the common parent corporation, is owned directly by one or more of the other corporations; and",
     "(b) The common parent corporation owns directly at least 80 percent of the stock of at least one of the other corporations; and",
     "(c) Each of the corporations except the common parent corporation is either (1) a corporation whose principal business is that of a common carrier by railroad or (2) a corporation the assets of which consist principally of stock in such corporations and which does not itself operate a business other than that of a common carrier by railroad. For the purpose of determining whether the principal business of a corporation is that of a common carrier by railroad, if a common carrier by railroad has leased its railroad properties and such properties are operated as such by another common carrier by railroad, the business of receiving rents for such railroad properties shall be considered as the business of a common carrier by railroad.",
     "The provisions of this section shall not preclude the application of Chapter 17 (commencing with Section 25101) of this part.",
     "Except in paragraph (c), “stock” does not include nonvoting stock which is limited and preferred as to dividends."]
  -- CA:23362@RTC23362.200086263
  | .train =>
    ["An affiliated group, subject to the provisions of this article, shall have the privilege of making a consolidated return for the taxable year in lieu of separate returns. The making of a consolidated return shall be upon the condition that all the corporations, which have been members of the affiliated group at any time during the taxable year for which the return is made, consent to all regulations under Section 23363 prescribed prior to the making of such return and the making of a consolidated return shall be considered as such consent. In the case of a corporation, which is a member of the affiliated group for a fractional part of the taxable year, the consolidated return shall include the income of such corporation for such part of the taxable year as it is a member of the affiliated group. In the case of a common parent company which is not itself a common carrier by railroad the consolidated return shall include on a consolidated-return basis only the income received from affiliates which are common carriers by railroad."]
  -- CA:23363@RTC23363.1951374
  | .agency =>
    ["The Franchise Tax Board shall prescribe such regulations as it may deem necessary in order that the tax liability of any affiliated group of corporations making a consolidated return and of each corporation in the group, both during and after the period of affiliation, may be determined, computed, assessed, collected, and adjusted in such manner as to reflect the proper income."]
  -- CA:23364@RTC23364.195171
  | .severally =>
    ["If a consolidated return is made subject to the provisions of this article, the tax imposed under this chapter shall be computed as a unit upon the consolidated net income of the group except as hereinafter provided. The parent corporation and each subsidiary, a member of the group during any part of a consolidated period, shall be severally liable for the tax, including any deficiency in respect thereof, computed upon the consolidated net income of the group. If a subsidiary by reason of a bona fide sale of stock for fair value has ceased to be a member of the affiliated group, its liability shall remain unchanged, except that if such cessation occurred prior to the date upon which any such deficiency is assessed, such deficiency, in the case of such former subsidiary, shall be reduced to an amount equal to such part as may be allocable to it upon the basis of the consolidated net income properly assignable to it. In no case, however, shall any demand for the payment of any deficiency be made, or any proceeding in court for the collection thereof be begun against such former subsidiary prior to the determination by the Franchise Tax Board that the amount of the deficiency cannot be collected from the parent corporation and the corporations, if any, remaining members of the affiliated group."]
  -- CA:23364a@RTC23364a.1977552
  | .railCommencement =>
    ["Where a member of an affiliated group filing a consolidated return is a corporation commencing to do business in this state for the first time after August 27, 1937, its tax for the taxable year of commencement shall be the tax for such year as provided for in subdivisions (a) and (b) of Section 23151.1."]
  -- US:883
  | .international =>
    ["The following items shall not be included in gross income of a foreign corporation, and shall be exempt from taxation under this subtitle:",
     "Gross income derived by a corporation organized in a foreign country from the international operation of a ship or ships if such foreign country grants an equivalent exemption to corporations organized in the United States.",
     "Gross income derived by a corporation organized in a foreign country from the international operation of aircraft if such foreign country grants an equivalent exemption to corporations organized in the United States.",
     "Earnings derived from payments by a common carrier for the use on a temporary basis (not expected to exceed a total of 90 days in any taxable year) of railroad rolling stock owned by a corporation of a foreign country which grants an equivalent exemption to corporations organized in the United States.",
     "The rules of paragraphs (6), (7), and (8) of section 872(b) shall apply for purposes of this subsection.",
     "For purposes of this subsection, there shall not be taken into account any failure of a foreign country to grant an exemption to a corporation organized in the United States if such corporation is subject to tax by such foreign country on a residence basis pursuant to provisions of foreign law which meets such standards (if any) as the Secretary may prescribe.",
     "The earnings derived from the ownership or operation of a communications satellite system by a foreign entity designated by a foreign government to participate in such ownership or operation shall be exempt from taxation under this subtitle, if the United States, through its designated entity, participates in such system pursuant to the Communications Satellite Act of 1962 ( 47 U.S.C. 701 and following).",
     "Paragraph (1) or (2) of subsection (a) (as the case may be) shall not apply to any foreign corporation if 50 percent or more of the value of the stock of such corporation is owned by individuals who are not residents of such foreign country or another foreign country meeting the requirements of such paragraph.",
     "Paragraph (1) shall not apply to any foreign corporation which is a controlled foreign corporation (as defined in section 957(a)).",
     "Paragraph (1) shall not apply to any corporation which is organized in a foreign country meeting the requirements of paragraph (1) or (2) of subsection (a) (as the case may be) and the stock of which is primarily and regularly traded on an established securities market in such foreign country, another foreign country meeting the requirements of such paragraph, or the United States.",
     "Any stock in another corporation which is owned (directly or indirectly) by a corporation meeting the requirements of subparagraph (A) shall be treated as owned by individuals who are residents of the foreign country in which the corporation meeting the requirements of subparagraph (A) is organized.",
     "For purposes of paragraph (1), stock owned (directly or indirectly) by or for a corporation, partnership, trust, or estate shall be treated as being owned proportionately by its shareholders, partners, or beneficiaries. Stock considered to be owned by a person by reason of the application of the preceding sentence shall, for purposes of applying such sentence, be treated as actually owned by such person."]
  -- CA:24320@RTC24320.19691191
  | .foreignCountry =>
    ["Income derived from the operation of aircraft or a ship or ships by a corporation organized under the laws of a foreign country shall not be included in gross income, and shall be exempt from the taxes imposed by this part if:",
     "(a) The aircraft are registered or the ships are documented under the laws of the foreign country;",
     "(b) The income of the corporation is exempt from national income taxes by reason of a treaty or agreement between such foreign country and the United States which provides for an equivalent exemption to corporations organized in the United States; and",
     "(c) Units of government (other than at the national level) within such foreign country do not impose a tax upon corporations organized in the United States with respect to income derived from the operation of aircraft registered or ships documented under the laws of the United States."]
  -- CA:24321@RTC24321.19691191
  | .localTax =>
    ["Notwithstanding any statute, ordinance, regulation, rule or decision to the contrary, no city, county, city and county, governmental subdivision, district, public and quasi-public corporation, municipal corporation, whether incorporated or not or whether chartered or not, shall levy or collect or cause to be levied or collected any tax upon income which is excludable from gross income and exempt from state taxes pursuant to Section 24320.",
     "This section shall not be construed to authorize any such entity to levy a tax on, according to, or measured by, income or profits paid or accrued."]
  -- CA:24322@RTC24322.2000862120
  | .oldThrift =>
    ["(a) Gross income of a domestic building and loan association, as defined in Section 7701(a)(19) of the Internal Revenue Code, does not include any amount of money or other property received from the Federal Savings and Loan Insurance Corporation pursuant to Section 406(f) of the National Housing Act (12 U.S.C. Section 1729(f)), regardless of whether any note or other instrument is issued in exchange therefor.",
     "(b) No reduction in the basis of assets of a domestic building and loan association shall be made on account of money or other property received under the circumstances referred to in subdivision (a).",
     "(c) Section 24425 shall not deny any deductions by reason of the deductions being allocable to amounts excluded from gross income under this section.",
     "(d) This section shall not apply with respect to any amounts excludable under subdivision (a) received after December 31, 1988, in taxable years ending after that date, unless the payments are made by the Federal Savings and Loan Insurance Corporation pursuant to an acquisition or merger which occurred on or before December 31, 1988."]
  -- CA:24323@RTC24323.19908092
  | .fixtures =>
    ["Any amount received as a rebate from a local water agency or supplier for any expenses the taxpayer paid or incurred for the purchase or installation of each water conservation water closet that meets the performance standards of the American National Standards Institute Standard A112.19.2 and uses no more than 1.6 gallons per flush, shall be treated as a refund or price adjustment of amounts payable to that water agency or supplier."]
  -- CA:24324@RTC24324.2000862121
  | .aidThen =>
    ["(a) Gross income does not include any contribution to the capital of the taxpayer.",
     "(b) (1) For purposes of this section, “contribution to the capital of the taxpayer” includes any amount of money or other property received from any person (whether or not a shareholder) by a regulated public utility that provides electric energy, gas (through a local distribution system or transportation by pipeline), water, or sewerage disposal services if all of the following apply:",
     "(A) The amount is contribution in aid of construction.",
     "(B) Where the contribution is in property that is other than electric energy, gas steam, water, or sewerage disposal facilities, the amount meets the requirements of the expenditure rule of paragraph (2).",
     "(C) The amounts (or any property acquired or constructed with those amounts) are not included in the taxpayer’s rate base for ratemaking purposes.",
     "(2) An amount meets the requirements of this paragraph if all of the following apply:",
     "(A) An amount equal to that amount is expended for the acquisition or construction of tangible property described in Section 1231(b) of the Internal Revenue Code and both of the following apply:",
     "(i) The expenditure was the purpose motivating the contribution.",
     "(ii) The property is used predominantly in the trade or business of furnishing electric energy, gas, steam, water, or sewerage disposal services.",
     "(B) The expenditure referred to in subparagraph (A) occurs before the end of the second taxable year after the taxable year in which that amount was received.",
     "(C) Accurate records are kept of the amount contributed and expenditures made on the basis of the project for which the contribution was made and on the basis of the year of contribution or expenditure.",
     "(3) For purposes of this section:",
     "(A) “Contribution in aid of construction” does not include amounts paid as customer connection fees (including amounts paid to connect the customer’s line to an electric line, a gas main, a steam line, or a main water or sewer line) and amounts paid as service charges for starting or stopping services.",
     "(B) “Contribution in aid of construction” includes amounts received by a regulated public utility from a contributor to recover the federal tax imposed upon contributions in aid of construction, provided that the method used to recover the tax is authorized by Public Utilities Commission Decision 87-09-026.",
     "(C) “Predominantly” means 80 percent or more.",
     "(D) “Regulated public utility” means a regulated public utility as defined by Section 7701(a)(33) of the Internal Revenue Code, except that it does not include any utility which is not required to provide electric energy, gas, water, or sewerage disposal services to members of the general public (including, in the case of a gas transmission utility, the provision of gas services by sale for resale to the general public) in its service area.",
     "(4) Notwithstanding any other provision of this part, no deduction or credit shall be allowed for, or by reason of, the expenditure which constitutes a contribution in aid of construction to which this section applies. The adjusted basis of any property acquired with contributions in aid of construction to which this section applies shall be zero.",
     "(c) This section shall apply to contributions in aid of construction made on or after January 1, 1977, and before January 1, 1992."]
  -- CA:24325@RTC24325.199269820
  | .pipelines =>
    ["Section 118 of the Internal Revenue Code, relating to contributions to the capital of a corporation, shall apply to contributions made on or after January 1, 1992."]
  -- CA:24326@RTC24326.199761179
  | .conservation =>
    ["(a) Section 136 of the Internal Revenue Code, relating to energy conservation subsidies provided by public utilities, shall apply, except as otherwise provided.",
     "(b) Section 136 of the Internal Revenue Code, relating to energy conservation subsidies provided by public utilities, shall apply to amounts received on or after January 1, 1997."]
  -- CA:24601@RTC24601.2025231109
  | .employers =>
    ["(a) Subchapter D of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to deferred compensation, etc., shall apply, except as otherwise provided.",
     "(b) Notwithstanding the date specified in paragraph (1) of subdivision (a) of Section 23051.5, Part I of Subchapter D of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to pension, profitsharing, stock bonus plans, etc., and Part III of Subchapter D of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to rules relating to minimum funding standards and benefit limitations, shall apply, except as otherwise provided, without regard to taxable year to the same extent as applicable for federal income tax purposes."]
  -- CA:24611@RTC24611.2000862173
  | .acquisitions =>
    ["(a) Section 404(k) of the Internal Revenue Code, relating to dividends paid deduction, shall apply to taxable years beginning on or after January 1, 1995.",
     "(b) For taxable years beginning on or after January 1, 1998, Section 404(a)(9) of the Internal Revenue Code, relating to certain contributions to employee ownership plans, is modified to provide that Section 404(a)(9) of the Internal Revenue Code shall not apply to an “S corporation.”",
     "(c) For taxable years beginning on or after January l, 1998, Section 404(k)(1) of the Internal Revenue Code, relating to deduction for dividends on certain employer securities, is modified to provide that the phrase “a corporation” shall read “a C corporation.”"]
  -- CA:24612@RTC24612.199269822
  | .twoClauses =>
    ["Sections 413(b)(6) and 413(c)(5) of the Internal Revenue Code, relating to liability for funding tax, shall not apply."]
  -- CA:24341@RTC24341.1984193127
  | .ledgerDefinition =>
    ["“Net income” means the gross income, computed under Chapter 6 (commencing with Section 24271), less the deductions allowed under this article and Article 2 (commencing with Section 24401)."]
  -- CA:24401@RTC24401.1984193130
  | .deductionAddition =>
    ["In addition to the deductions provided in Article 1 (commencing with Section 24341), there shall be allowed as deductions in computing taxable income the items specified in this article."]
  -- CA:24421@RTC24421.1955938
  | .overrideCosts =>
    ["In computing “net income” of taxpayers under this part, no deduction shall be allowed for the items specified in this article."]
  -- CA:24345@RTC24345.2000862128
  | .taxesInNet =>
    ["A deduction shall be allowed for taxes or licenses paid or accrued during the taxable year, except:",
     "(a) Taxes paid to the state under this part.",
     "(b) Taxes on or according to or measured by income or profits paid or accrued within the taxable year imposed by the authority of any of the following:",
     "(1) The Government of the United States or any foreign country.",
     "(2) Any state, territory, county, school district, municipality, or other taxing subdivision of any state or territory.",
     "(c) Taxes assessed against local benefits of a kind tending to increase the value of the property assessed, but this does not exclude the allowance as a deduction of so much of the taxes assessed against local benefits as is properly allocable to maintenance or interest charges. Nor does this exclude the allowance of any irrigation or other water district taxes or assessments which are levied for the payment of the principal of any improvement or other bonds for which a general assessment on all lands within the district is levied as distinguished from a special assessment levied on part of the area within the district.",
     "(d) Federal stamp taxes (not described in subdivision (b) or (c)); but this subdivision shall not prevent such taxes from being deducted under Section 24343 (relating to trade or business expenses).",
     "(e) State and local general sales or use taxes. However, there shall be allowed as a deduction, state and local sales or use taxes which are paid or accrued within the taxable year in carrying on a trade or business or an activity described in Section 212 of the Internal Revenue Code (relating to expenses for production of income). Notwithstanding the preceding sentence, any sales or use tax (except where a tax credit is claimed under Section 23612.2) which is paid or accrued by the taxpayer in connection with an acquisition or disposition of property shall be treated as part of the cost of the acquired property or, in the case of a disposition, as a reduction in the amount realized on the disposition.",
     "(f) For purposes of subdivision (b), “taxes on or according to or measure by income” shall include any taxes imposed on a dividend that is eliminated from the income of the recipient under Section 25106."]
  -- CA:24344.7@RTC24344.7.2000862127
  | .interestAmendment =>
    ["The amendments to Section 163 of the Internal Revenue Code made by Section 13228 of the Revenue Reconciliation Act of 1993 (P.L. 103-66), relating to modification to limitation on deduction for certain interest, shall apply to taxable years beginning on or after January 1, 1996."]
  -- CA:24430@RTC24430.2025231101
  | .benefitAmendment =>
    ["The amendments made by Section 13304 of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) to Section 274 of the Internal Revenue Code, relating to limitation on deduction by employers of expenses for fringe benefits, shall not apply."]
  -- CA:24345.6@RTC24345.6.202523190
  | .stockExcise =>
    ["A deduction shall not be allowed for the excise tax imposed by Section 4501 of the Internal Revenue Code, relating to repurchase of corporate stock."]
  -- CA:24345.7@RTC24345.7.202523191
  | .drugExcise =>
    ["A deduction shall not be allowed for the excise tax imposed by Section 5000D of the Internal Revenue Code, relating to designated drugs during noncompliance periods."]
  -- CA:24422@RTC24422.2011296285
  | .restoredAsset =>
    ["No deduction shall be allowed for both of the following:",
     "(a) Any amount paid out for new buildings or for permanent improvements or betterments made to increase the value of any property or estate. This subdivision shall not apply to:",
     "(1) Expenditures for the development of mines or deposits deductible under Section 616 of the Internal Revenue Code.",
     "(2) Soil and water conservation expenditures deductible under Section 24369.",
     "(3) Expenditures for farmers for fertilizer, etc., deductible under Section 24377.",
     "(4) Research and experimental expenditures deductible under Section 24365.",
     "(5) Expenditures for which a deduction is allowed under Section 24356.7.",
     "(6) Expenditures for removal of architectural and transportation barriers to the handicapped and elderly that the taxpayer elects to deduct under Section 24383.",
     "(b) Any amount expended in restoring property or in making good the exhaustion thereof for which an allowance is or has been made."]
  -- US:266
  | .carryingUS =>
    ["No deduction shall be allowed for amounts paid or accrued for such taxes and carrying charges as, under regulations prescribed by the Secretary, are chargeable to capital account with respect to property, if the taxpayer elects, in accordance with such regulations, to treat such taxes or charges as so chargeable."]
  -- CA:24426@RTC24426.1955938
  | .carryingCA =>
    ["Amounts paid or accrued for such taxes and carrying charges as, under regulations prescribed by the Franchise Tax Board, are chargeable to capital account with respect to property, if the taxpayer elects, in accordance with such regulations, to treat such taxes or charges as so chargeable."]
  -- US:280B
  | .demolitionUS =>
    ["In the case of the demolition of any structure—",
     "no deduction otherwise allowable under this chapter shall be allowed to the owner or lessee of such structure for—",
     "any amount expended for such demolition, or",
     "any loss sustained on account of such demolition; and",
     "amounts described in paragraph (1) shall be treated as properly chargeable to capital account with respect to the land on which the demolished structure was located."]
  -- CA:24442@RTC24442.19851461114
  | .demolitionCA =>
    ["In the case of the demolition of any structure—",
     "(1) No deduction otherwise allowable under this part shall be allowed to the owner or lessee of such structure for—",
     "(A) Any amount expended for such demolition, or",
     "(B) Any loss sustained on account of such demolition; and",
     "(2) Amounts described in paragraph (1) shall be treated as property chargeable to capital account with respect to the land on which the demolished structure was located."]
  -- US:317
  | .ownShares =>
    ["For purposes of this part, the term “property” means money, securities, and any other property; except that such term does not include stock in the corporation making the distribution (or rights to acquire such stock).",
     "For purposes of this part, stock shall be treated as redeemed by a corporation if the corporation acquires its stock from a shareholder in exchange for property, whether or not the stock so acquired is cancelled, retired, or held as treasury stock."]
  -- US:4501
  | .listedRepurchase =>
    ["There is hereby imposed on each covered corporation a tax equal to 1 percent of the fair market value of any stock of the corporation which is repurchased by such corporation during the taxable year.",
     "For purposes of this section, the term “covered corporation” means any domestic corporation the stock of which is traded on an established securities market (within the meaning of section 7704(b)(1)).",
     "For purposes of this section—",
     "The term “repurchase” means—",
     "a redemption within the meaning of section 317(b) with regard to the stock of a covered corporation, and",
     "any transaction determined by the Secretary to be economically similar to a transaction described in subparagraph (A).",
     "The acquisition of stock of a covered corporation by a specified affiliate of such covered corporation, from a person who is not the covered corporation or a specified affiliate of such covered corporation, shall be treated as a repurchase of the stock of the covered corporation by such covered corporation.",
     "For purposes of this section, the term “specified affiliate” means, with respect to any corporation—",
     "any corporation more than 50 percent of the stock of which is owned (by vote or by value), directly or indirectly, by such corporation, and",
     "any partnership more than 50 percent of the capital interests or profits interests of which is held, directly or indirectly, by such corporation.",
     "The amount taken into account under subsection (a) with respect to any stock repurchased by a covered corporation shall be reduced by the fair market value of any stock issued by the covered corporation during the taxable year, including the fair market value of any stock issued or provided to employees of such covered corporation or employees of a specified affiliate of such covered corporation during the taxable year, whether or not such stock is issued or provided in response to the exercise of an option to purchase such stock.",
     "In the case of an acquisition of stock of an applicable foreign corporation by a specified affiliate of such corporation (other than a foreign corporation or a foreign partnership (unless such partnership has a domestic entity as a direct or indirect partner)) from a person who is not the applicable foreign corporation or a specified affiliate of such applicable foreign corporation, for purposes of this section—",
     "such specified affiliate shall be treated as a covered corporation with respect to such acquisition,",
     "such acquisition shall be treated as a repurchase of stock of a covered corporation by such covered corporation, and",
     "the adjustment under subsection (c)(3) shall be determined only with respect to stock issued or provided by such specified affiliate to employees of the specified affiliate.",
     "In the case of a repurchase of stock of a covered surrogate foreign corporation by such covered surrogate foreign corporation, or an acquisition of stock of a covered surrogate foreign corporation by a specified affiliate of such corporation, for purposes of this section—",
     "the expatriated entity with respect to such covered surrogate foreign corporation shall be treated as a covered corporation with respect to such repurchase or acquisition,",
     "such repurchase or acquisition shall be treated as a repurchase of stock of a covered corporation by such covered corporation, and",
     "the adjustment under subsection (c)(3) shall be determined only with respect to stock issued or provided by such expatriated entity to employees of the expatriated entity.",
     "For purposes of this subsection—",
     "The term “applicable foreign corporation” means any foreign corporation the stock of which is traded on an established securities market (within the meaning of section 7704(b)(1)).",
     "The term “covered surrogate foreign corporation” means any surrogate foreign corporation (as determined under section 7874(a)(2)(B) by substituting “ September 20, 2021 ” for “ March 4, 2003 ” each place it appears) the stock of which is traded on an established securities market (within the meaning of section 7704(b)(1)), but only with respect to taxable years which include any portion of the applicable period with respect to such corporation under section 7874(d)(1).",
     "The term “expatriated entity” has the meaning given such term by section 7874(a)(2)(A).",
     "Subsection (a) shall not apply—",
     "to the extent that the repurchase is part of a reorganization (within the meaning of section 368(a)) and no gain or loss is recognized on such repurchase by the shareholder under chapter 1 by reason of such reorganization,",
     "in any case in which the stock repurchased is, or an amount of stock equal to the value of the stock repurchased is, contributed to an employer-sponsored retirement plan, employee stock ownership plan, or similar plan,",
     "in any case in which the total value of the stock repurchased during the taxable year does not exceed $1,000,000,",
     "under regulations prescribed by the Secretary, in cases in which the repurchase is by a dealer in securities in the ordinary course of business,",
     "to repurchases by a regulated investment company (as defined in section 851) or a real estate investment trust, or",
     "to the extent that the repurchase is treated as a dividend for purposes of this title.",
     "The Secretary shall prescribe such regulations and other guidance as are necessary or appropriate to carry out, and to prevent the avoidance of, the purposes of this section, including regulations and other guidance—",
     "to prevent the abuse of the exceptions provided by subsection (e),",
     "to address special classes of stock and preferred stock, and",
     "for the application of the rules under subsection (d)."]
  -- US:248
  | .organizedUS =>
    ["If a corporation elects the application of this subsection (in accordance with regulations prescribed by the Secretary) with respect to any organizational expenditures—",
     "the corporation shall be allowed a deduction for the taxable year in which the corporation begins business in an amount equal to the lesser of—",
     "the amount of organizational expenditures with respect to the taxpayer, or",
     "$5,000, reduced (but not below zero) by the amount by which such organizational expenditures exceed $50,000, and",
     "the remainder of such organizational expenditures shall be allowed as a deduction ratably over the 180-month period beginning with the month in which the corporation begins business.",
     "The term “organizational expenditures” means any expenditure which—",
     "is incident to the creation of the corporation;",
     "is chargeable to capital account; and",
     "is of a character which, if expended incident to the creation of a corporation having a limited life, would be amortizable over such life.",
     "The election provided by subsection (a) may be made for any taxable year but only if made not later than the time prescribed by law for filing the return for such taxable year (including extensions thereof). The period so elected shall be adhered to in computing the taxable income of the corporation for the taxable year for which the election is made and all subsequent taxable years."]
  -- CA:24407@RTC24407.200569166
  | .organizedState =>
    ["(a) The organizational expenditures of a corporation may, at the election of the corporation (made in accordance with regulations prescribed by the Franchise Tax Board), be treated as deferred expenses. In computing net income, the deferred expenses remaining, if any, after the application of subdivision (b) shall be allowed as a deduction ratably over that period of not less than 180 months as may be selected by the corporation (beginning with the month in which the corporation begins business).",
     "(b) (1) The corporation shall be allowed a deduction for the deferred expenses under subdivision (a) in an amount equal to the lesser of either of the following:",
     "(A) The amount of organizational expenditures of the taxpayer that are treated as deferred expenses under subdivision (a).",
     "(B) Five thousand dollars ($5,000), reduced, but not below zero, by an amount equal to the excess of the amount of the taxpayer’s organizational expenditures treated as deferred expenses under subdivision (a) over fifty thousand dollars ($50,000).",
     "(2) The deduction under paragraph (1) shall be allowed in the taxable year in which the first month of the period specified in subdivision (a) occurs.",
     "(c) The amendments made to this section by the act adding this subdivision shall apply to amounts paid or incurred on or after January 1, 2005."]
  -- CA:24408@RTC24408.199760592
  | .typeOfCost =>
    ["The term “organizational expenditures” means any expenditure that meets all of the following requirements:",
     "(a) Is incident to the creation of the corporation.",
     "(b) Is chargeable to capital account.",
     "(c) Is of a character which, if expended incident to the creation of a corporation having a limited life, would be amortizable over that life."]
  -- CA:24409@RTC24409.2000862156
  | .opensElection =>
    ["The election provided by Section 24407 may be made for any taxable year beginning after December 31, 1960, but only if made not later than the time prescribed by law for filing the return for that taxable year (including extensions thereof). The period so elected shall be adhered to in computing the income of the corporation for the taxable year for which the election is made and all subsequent taxable years. The election shall apply only with respect to the expenditures paid or incurred on or after June 23, 1961."]
  -- US:195
  | .startExpenses =>
    ["Except as otherwise provided in this section, no deduction shall be allowed for start-up expenditures.",
     "If a taxpayer elects the application of this subsection with respect to any start-up expenditures—",
     "the taxpayer shall be allowed a deduction for the taxable year in which the active trade or business begins in an amount equal to the lesser of—",
     "the amount of start-up expenditures with respect to the active trade or business, or",
     "$5,000, reduced (but not below zero) by the amount by which such start-up expenditures exceed $50,000, and",
     "the remainder of such start-up expenditures shall be allowed as a deduction ratably over the 180-month period beginning with the month in which the active trade or business begins.",
     "In any case in which a trade or business is completely disposed of by the taxpayer before the end of the period to which paragraph (1) applies, any deferred expenses attributable to such trade or business which were not allowed as a deduction by reason of this section may be deducted to the extent allowable under section 165.",
     "In the case of a taxable year beginning in 2010, paragraph (1)(A)(ii) shall be applied—",
     "by substituting “$10,000” for “$5,000”, and",
     "by substituting “$60,000” for “$50,000”.",
     "For purposes of this section—",
     "The term “start-up expenditure” means any amount—",
     "paid or incurred in connection with—",
     "investigating the creation or acquisition of an active trade or business, or",
     "creating an active trade or business, or",
     "any activity engaged in for profit and for the production of income before the day on which the active trade or business begins, in anticipation of such activity becoming an active trade or business, and",
     "which, if paid or incurred in connection with the operation of an existing active trade or business (in the same field as the trade or business referred to in subparagraph (A)), would be allowable as a deduction for the taxable year in which paid or incurred.",
     "The term “start-up expenditure” does not include any amount with respect to which a deduction is allowable under section 163(a), 164, 174, or 174A.",
     "Except as provided in subparagraph (B), the determination of when an active trade or business begins shall be made in accordance with such regulations as the Secretary may prescribe.",
     "An acquired active trade or business shall be treated as beginning when the taxpayer acquires it.",
     "An election under subsection (b) shall be made not later than the time prescribed by law for filing the return for the taxable year in which the trade or business begins (including extensions thereof).",
     "The period selected under subsection (b) shall be adhered to in computing taxable income for the taxable year for which the election is made and all subsequent taxable years."]
  -- CA:24414@RTC24414.199387817
  | .stateOpening =>
    ["(a) Section 195 of the Internal Revenue Code, relating to startup expenditures, shall apply, except as otherwise provided.",
     "(b) References to Sections 163(a), 164, 165, and 174 of the Internal Revenue Code, relating to interest, taxes, losses, and research and experimental expenditures, are modified to refer to Sections 24344, 24345, 24347, and 24365, respectively."]
  -- US:275
  | .taxNotDeducted =>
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
  -- US:5000D
  | .designatedPrice =>
    ["There is hereby imposed on the sale by the manufacturer, producer, or importer of any designated drug during a day described in subsection (b) a tax in an amount such that the applicable percentage is equal to the ratio of—",
     "such tax, divided by",
     "the sum of such tax and the price for which so sold.",
     "A day is described in this subsection with respect to a designated drug if it is a day during one of the following periods:",
     "The period beginning on the March 1st (or, in the case of initial price applicability year 2026, the October 2nd) immediately following the date on which such drug is included on the list published under section 1192(a) of the Social Security Act and ending on the earlier of—",
     "the first date on which the manufacturer of such designated drug has in place an agreement described in section 1193(a) of such Act with respect to such drug, or",
     "the date that the Secretary of Health and Human Services has made a determination described in section 1192(c)(1) of such Act with respect to such designated drug.",
     "The period beginning on the November 2nd immediately following the March 1st described in paragraph (1) (or, in the case of initial price applicability year 2026, the August 2nd immediately following the October 2nd described in such paragraph) and ending on the earlier of—",
     "the first date on which the manufacturer of such designated drug and the Secretary of Health and Human Services have agreed to a maximum fair price under an agreement described in section 1193(a) of the Social Security Act, or",
     "the date that the Secretary of Health and Human Services has made a determination described in section 1192(c)(1) of such Act with respect to such designated drug.",
     "In the case of any designated drug which is a selected drug (as defined in section 1192(c) of the Social Security Act) that the Secretary of Health and Human Services has selected for renegotiation under section 1194(f) of such Act, the period beginning on the November 2nd of the year that begins 2 years prior to the first initial price applicability year of the price applicability period for which the maximum fair price established pursuant to such renegotiation applies and ending on the earlier of—",
     "the first date on which the manufacturer of such designated drug has agreed to a renegotiated maximum fair price under such agreement, or",
     "the date that the Secretary of Health and Human Services has made a determination described in section 1192(c)(1) of such Act with respect to such designated drug.",
     "With respect to information that is required to be submitted to the Secretary of Health and Human Services under an agreement described in section 1193(a) of the Social Security Act, the period beginning on the date on which such Secretary certifies that such information is overdue and ending on the date that such information is so submitted.",
     "A day shall not be taken into account as a day during a period described in subsection (b) if such day is also a day during the period—",
     "beginning on the first date on which—",
     "the notice of terminations of all applicable agreements of the manufacturer have been received by the Secretary of Health and Human Services, and",
     "none of the drugs of the manufacturer of the designated drug are covered by an agreement under section 1860D–14A or 1860D–14C of the Social Security Act, and",
     "ending on the last day of February following the earlier of—",
     "the first day after the date described in subparagraph (A) on which the manufacturer enters into any subsequent applicable agreement, or",
     "the first date any drug of the manufacturer of the designated drug is covered by an agreement under section 1860D–14A or 1860D–14C of the Social Security Act.",
     "For purposes of this subsection, the term “applicable agreement” means the following:",
     "An agreement under—",
     "the Medicare coverage gap discount program under section 1860D–14A of the Social Security Act, or",
     "the manufacturer discount program under section 1860D–14C of such Act.",
     "A rebate agreement described in section 1927(b) of such Act.",
     "For purposes of this section, the term “applicable percentage” means—",
     "in the case of sales of a designated drug during the first 90 days described in subsection (b) with respect to such drug, 65 percent,",
     "in the case of sales of such drug during the 91st day through the 180th day described in subsection (b) with respect to such drug, 75 percent,",
     "in the case of sales of such drug during the 181st day through the 270th day described in subsection (b) with respect to such drug, 85 percent, and",
     "in the case of sales of such drug during any subsequent day, 95 percent.",
     "For purposes of this section—",
     "The term “designated drug” means any negotiation-eligible drug (as defined in section 1192(d) of the Social Security Act) included on the list published under section 1192(a) of such Act which is manufactured or produced in the United States or entered into the United States for consumption, use, or warehousing.",
     "The term “United States” has the meaning given such term by section 4612(a)(4).",
     "The terms “initial price applicability year”, “price applicability period”, and “maximum fair price” have the meaning given such terms in section 1191 of the Social Security Act.",
     "Rules similar to the rules of paragraphs (2) and (4) of section 4132(c) shall apply for purposes of this section.",
     "In the case of a sale which was timed for the purpose of avoiding the tax imposed by this section, the Secretary may treat such sale as occurring during a day described in subsection (b).",
     "Rules similar to the rules of section 4662(e) (other than section 4662(e)(2)(A)(ii)(II)) shall apply for purposes of this chapter.",
     "The Secretary shall prescribe such regulations and other guidance as may be necessary to carry out this section."]
  -- US:171
  | .bondUS =>
    ["In the case of any bond, as defined in subsection (d), the following rules shall apply to the amortizable bond premium (determined under subsection (b)) on the bond:",
     "In the case of a bond (other than a bond the interest on which is excludable from gross income), the amount of the amortizable bond premium for the taxable year shall be allowed as a deduction.",
     "In the case of any bond the interest on which is excludable from gross income, no deduction shall be allowed for the amortizable bond premium for the taxable year.",
     "For adjustment to basis on account of amortizable bond premium, see section 1016(a)(5).",
     "For purposes of paragraph (2), the amount of bond premium, in the case of the holder of any bond, shall be determined—",
     "with reference to the amount of the basis (for determining loss on sale or exchange) of such bond,",
     "with reference to the amount payable on maturity (or if it results in a smaller amortizable bond premium attributable to the period before the call date, with reference to the amount payable on the earlier call date), in the case of a bond described in subsection (a)(1), and",
     "with reference to the amount payable on maturity or on an earlier call date, in the case of a bond described in subsection (a)(2).",
     "with adjustments proper to reflect unamortized bond premium, with respect to the bond, for the period before the date as of which subsection (a) becomes applicable with respect to the taxpayer with respect to such bond.",
     "In no case shall the amount of bond premium on a convertible bond include any amount attributable to the conversion features of the bond.",
     "The amortizable bond premium of the taxable year shall be the amount of the bond premium attributable to such year. In the case of a bond to which paragraph (1)(B)(i) applies and which has a call date, the amount of bond premium attributable to the taxable year in which the bond is called shall include an amount equal to the excess of the amount of the adjusted basis (for determining loss on sale or exchange) of such bond as of the beginning of the taxable year over the amount received on redemption of the bond or (if greater) the amount payable on maturity.",
     "Except as provided in regulations prescribed by the Secretary, the determinations required under paragraphs (1) and (2) shall be made on the basis of the taxpayer’s yield to maturity determined by—",
     "using the taxpayer’s basis (for purposes of determining loss on sale or exchange) of the obligation, and",
     "compounding at the close of each accrual period (as defined in section 1272(a)(5)).",
     "For purposes of subparagraph (A), if the amount payable on an earlier call date is used under paragraph (1)(B)(i) in determining the amortizable bond premium attributable to the period before the earlier call date, such bond shall be treated as maturing on such date for the amount so payable and then reissued on such date for the amount so payable.",
     "If—",
     "a bond is acquired by any person in exchange for other property, and",
     "the basis of such bond is determined (in whole or in part) by reference to the basis of such other property,",
     "for purposes of applying this subsection to such bond while held by such person, the basis of such bond shall not exceed its fair market value immediately after the exchange. A similar rule shall apply in the case of such bond while held by any other person whose basis is determined (in whole or in part) by reference to the basis in the hands of the person referred to in clause (i).",
     "Subparagraph (A) shall not apply to an exchange by the taxpayer of a bond for another bond if such exchange is a part of a reorganization (as defined in section 368). If any portion of the basis of the taxpayer in a bond transferred in such an exchange is not taken into account in determining bond premium by reason of this paragraph, such portion shall not be taken into account in determining the amount of bond premium on any bond received in the exchange.",
     "In the case of bonds the interest on which is not excludible from gross income, this section shall apply only if the taxpayer has so elected.",
     "The election authorized under this subsection shall be made in accordance with such regulations as the Secretary shall prescribe. If such election is made with respect to any bond (described in paragraph (1)) of the taxpayer, it shall also apply to all such bonds held by the taxpayer at the beginning of the first taxable year to which the election applies and to all such bonds thereafter acquired by him and shall be binding for all subsequent taxable years with respect to all such bonds of the taxpayer, unless, on application by the taxpayer, the Secretary permits him, subject to such conditions as the Secretary deems necessary, to revoke such election. In the case of bonds held by a common trust fund, as defined in section 584(a), the election authorized under this subsection shall be exercisable with respect to such bonds only by the common trust fund. In case of bonds held by an estate or trust, the election authorized under this subsection shall be exercisable with respect to such bonds only by the fiduciary.",
     "For purposes of this section, the term “bond” means any bond, debenture, note, or certificate or other evidence of indebtedness, but does not include any such obligation which constitutes stock in trade of the taxpayer or any such obligation of a kind which would properly be included in the inventory of the taxpayer if on hand at the close of the taxable year, or any such obligation held by the taxpayer primarily for sale to customers in the ordinary course of his trade or business.",
     "Except as provided in regulations, in the case of any taxable bond—",
     "the amount of any bond premium shall be allocated among the interest payments on the bond under rules similar to the rules of subsection (b)(3), and",
     "in lieu of any deduction under subsection (a), the amount of any premium so allocated to any interest payment shall be applied against (and operate to reduce) the amount of such interest payment.",
     "For purposes of the preceding sentence, the term “taxable bond” means any bond the interest of which is not excludable from gross income.",
     "For special rules applicable, in the case of dealers in securities, with respect to premium attributable to certain wholly tax-exempt securities, see section 75."]
  -- CA:24360@RTC24360.2000862147
  | .premiumDeduct =>
    ["In the case of any bond, as defined in Section 24363, the following rules shall apply to the amortizable bond premium (determined under Section 24361 on the bond):",
     "(a) In the case of a bond, the amount of the amortizable bond premium for the taxable year shall be allowed as a deduction.",
     "(b) In the case of any bond the interest on which is excludable from gross income under Chapter 3 (commencing with Section 23501), no deduction shall be allowed for the amortizable bond premium for the taxable year."]
  -- CA:24361@RTC24361.2000862148
  | .determiningPremium =>
    ["(a) For purposes of subsection (b), the amount of bond premium, in the case of the holder of any bond, shall be determined—",
     "(1) With reference to the amount of the basis (for determining loss on sale or exchange) of such bond;",
     "(2) With reference to the amount payable on maturity or on earlier call date; and",
     "(3) With adjustments proper to reflect unamortized bond premium, with respect to the bond, for the period before the date as of which Section 24360 becomes applicable with respect to the taxpayer with respect to such bond.",
     "In no case shall the amount of bond premium on a convertible bond include any amount attributable to the conversion features of the bond.",
     "(b) The amortizable bond premium of the taxable year shall be the amount of the bond premium attributable to such year. In the case of a bond described in Section 24362(a) issued after January 22, 1951, and acquired after January 22, 1954, which has a call date not more than three years after the date of such issue, the amount of bond premium attributable to the taxable year in which the bond is called shall include an amount equal to the excess of the amount of the adjusted basis (for determining loss on sale or exchange) of such bond as of the beginning of the taxable year over the amount received on redemption of the bond or (if greater) the amount payable on maturity.",
     "(c) (1) Except as provided in regulations, the determinations required under subdivisions (a) and (b) shall be made on the basis of the taxpayer’s yield to maturity determined by—",
     "(A) Using the taxpayer’s basis for purposes of determining loss on sale or exchange of the obligation, and",
     "(B) Compounding at the close of each accrual period (as defined in Section 1272(a)(5) of the Internal Revenue Code).",
     "(2) For purposes of paragraph (1), if the amount payable on an earlier call date is used under subparagraph (B) of paragraph (1) in determining the amortizable bond premium attributable to the period before the earlier call date, that bond shall be treated as maturing on that date for the amount so payable and then reissued on that date for the amount so payable."]
  -- CA:24362@RTC24362.2000862149
  | .premiumElection =>
    ["(a) Sections 24360 to 24363.5, inclusive, shall apply to the bonds only if the taxpayer has elected to have these sections apply; in the case of any taxpayer, bonds the interest on which is not excludable from gross income.",
     "(b) The election authorized under this section shall be made in accordance with such regulations as the Franchise Tax Board shall prescribe. If such election is made with respect to any bond (described in subsection (a)) of the taxpayer, it shall also apply to all such bonds held by the taxpayer at the beginning of the first taxable year to which the election applies and to all such bonds thereafter acquired by him and shall be binding for all subsequent taxable years with respect to all such bonds of the taxpayer, unless, on application by the taxpayer, the Franchise Tax Board permits him, subject to such conditions as the Franchise Tax Board deems necessary, to revoke such election."]
  -- CA:24363@RTC24363.2000862150
  | .bondMeaning =>
    ["For purposes of Sections 24360 to 24363.5, inclusive, the term “bond” means any bond, debenture, note, or certificate or other evidence of indebtedness, but does not include any such obligation which constitutes stock in trade of the taxpayer or any such obligation of a kind which would properly be included in the inventory of the taxpayer if on hand at the close of the taxable year, or any such obligation held by the taxpayer primarily for sale to customers in the ordinary course of its trade or business."]
  -- CA:24363.5@RTC24363.5.19891352107
  | .reducedInterest =>
    ["(a) Except as provided in regulations, in the case of any taxable bond each of the following shall apply:",
     "(1) The amount of any bond premium shall be allocated among the interest payments on the bond under rules similar to the rules of subdivision (c) of Section 24361.",
     "(2) In lieu of any deduction under Section 24360, the amount of any premium so allocated to any interest payment shall be applied against (and operate to reduce) the amount of the interest payment.",
     "(b) For purposes of this section, the term “taxable bond” means any bond the interest of which is not excludable from gross income."]
  -- US:249
  | .convertible =>
    ["No deduction shall be allowed to the issuing corporation for any premium paid or incurred upon the repurchase of a bond, debenture, note, or certificate or other evidence of indebtedness which is convertible into the stock of the issuing corporation, or a corporation in the same parent-subsidiary controlled group (within the meaning of section 1563(a)(1)) as the issuing corporation, to the extent the repurchase price exceeds an amount equal to the adjusted issue price plus a normal call premium on bonds or other evidences of indebtedness which are not convertible. The preceding sentence shall not apply to the extent that the corporation can demonstrate to the satisfaction of the Secretary that such excess is attributable to the cost of borrowing and is not attributable to the conversion feature.",
     "For purposes of subsection (a), the adjusted issue price is the issue price (as defined in sections 1273(b) and 1274) increased by any amount of discount deducted before repurchase, or decreased by any amount of premium included in gross income before repurchase by the issuing corporation."]
  -- CA:24439@RTC24439.201535933
  | .convertibleState =>
    ["(a) No deduction shall be allowed to the issuing corporation for any premium paid or incurred upon the repurchase of a bond, debenture, note, or certificate or other evidence of indebtedness which is convertible into the stock of the issuing corporation, or a corporation in the same parent-subsidiary controlled group, within the meaning of Section 1563(a)(1) of the Internal Revenue Code, relating to parent-subsidiary controlled group, as the issuing corporation, to the extent the repurchase price exceeds an amount equal to the adjusted issue price plus a normal call premium on bonds or other evidences of indebtedness which are not convertible. The preceding sentence shall not apply to the extent that the corporation can demonstrate to the satisfaction of the Franchise Tax Board that such excess is attributable to the cost of borrowing and is not attributable to the conversion feature.",
     "(b) For purposes of subdivision (a), the adjusted issue price is the issue price, as defined in Sections 1273(b) and 1274 of the Internal Revenue Code, increased by any amount of discount deducted before repurchase, or, in the case of bonds or other evidences of indebtedness issued after February 28, 1913, decreased by any amount of premium included in gross income before repurchase by the issuing corporation.",
     "(c) The provisions of this section shall not apply to a convertible bond or other convertible evidence of indebtedness repurchased pursuant to a binding obligation incurred on or before April 22, 1969, to repurchase such bond or other evidence of indebtedness at a specified call premium, but no inference shall be drawn from the fact that this section does not apply to the repurchase of such convertible bond or other convertible evidence of indebtedness.",
     "(d) The amendments made to this section by the act adding this subdivision shall apply to repurchases on or after January 1, 2015."]
  -- US:277
  | .clubs =>
    ["In the case of a social club or other membership organization which is operated primarily to furnish services or goods to members and which is not exempt from taxation, deductions for the taxable year attributable to furnishing services, insurance, goods, or other items of value to members shall be allowed only to the extent of income derived during such year from members or transactions with members (including income derived during such year from institutes and trade shows which are primarily for the education of members). If for any taxable year such deductions exceed such income, the excess shall be treated as a deduction attributable to furnishing services, insurance, goods, or other items of value to members paid or incurred in the succeeding taxable year. The deductions provided by sections 243 and 245 (relating to dividends received by corporations) shall not be allowed to any organization to which this section applies for the taxable year.",
     "Subsection (a) shall not apply to any organization—",
     "which for the taxable year is subject to taxation under subchapter H or L,",
     "which has made an election before October 9, 1969 , under section 456(c) or which is affiliated with such an organization,",
     "which for each day of any taxable year is a national securities exchange subject to regulation under the Securities Exchange Act of 1934 or a contract market subject to regulation under the Commodity Exchange Act, or",
     "which is engaged primarily in the gathering and distribution of news to its members for publication."]
  -- US:1381
  | .subchapterT =>
    ["This part shall apply to—",
     "any organization exempt from tax under section 521 (relating to exemption of farmers’ cooperatives from tax), and",
     "any corporation operating on a cooperative basis other than an organization—",
     "which is exempt from tax under this chapter,",
     "which is subject to the provisions of—",
     "part II of subchapter H (relating to mutual savings banks, etc.), or",
     "subchapter L (relating to insurance companies), or",
     "which is engaged in furnishing electric energy, or providing telephone service, to persons in rural areas.",
     "An organization described in subsection (a)(1) shall be subject to the tax imposed by section 11.",
     "For treatment of income from load loss transactions of organizations described in subsection (a)(2)(C), see section 501(c)(12)(H)."]
  -- CA:24370@RTC24370.19961064806
  | .savingsBank =>
    ["There shall also be allowed as a deduction, under Chapter 2 of this part, in the case of a mutual savings bank, the entire amount of interest paid to depositors possessing no proprietary interest in the institution or in its surplus, and interest on their deposits to members possessing a proprietary interest in the institution or in its surplus at a rate determined by the Commissioner of Financial Institutions to be the going rate of interest upon savings deposits in this state during the calendar year preceding the taxable year, such rate to be certified by the Commissioner of Financial Institutions to the Franchise Tax Board on or before the first day of March of each year."]
  -- CA:24403@RTC24403.1955938
  | .withdrawable =>
    ["In the case of a building and loan association, organized and operating wholly or partly on a mutual plan, or a federal savings and loan association, organized and operating wholly or partly on a mutual plan, the return paid or credited on or apportioned to their withdrawable shares."]
  -- CA:24404@RTC24404.2000862155
  | .producerAllocation =>
    ["In the case of farmers, fruit growers, or like associations organized and operated in whole or in part on a cooperative or mutual basis, (a) for the purpose of marketing the products of members or other producers, and turning back to them the proceeds of sales, less the necessary marketing expenses, which may include reasonable reserves, on the basis of either the quantity or the value of the products furnished by them, or (b) for the purpose of purchasing, or producing, supplies and equipment for the use of members or other persons, and turning over such supplies and equipment to them at actual cost, plus necessary expenses, all income resulting from or arising out of such business activities for or with their members carried on by them or their agents; or when done on a nonprofit basis for or with nonmembers.",
     "For the purposes of this section “all income resulting from or arising out of such business activities for or with their members” shall include all amounts, whether or not derived from patronage, allocated to members during the taxable year. Amounts allocated include cash, merchandise, capital stock, revolving fund certificates, certificates of indebtedness, retain certificates, letters of advice, or written instruments which in some other manner disclose to each member the dollar amount allocated to him. Allocations made after the close of the taxable year and on or before the fifteenth day of the ninth month following the close of such year shall be considered as made on the last day of such taxable year to the extent the allocations are attributable to income derived before the close of such year."]
  -- CA:24405@RTC24405.199311212
  | .associationIncome =>
    ["(a) In the case of other associations organized and operated in whole or in part on a cooperative or a mutual basis, all income resulting from or arising out of business activities for or with their members carried on by them or their agents, or when done on a nonprofit basis for or with nonmembers, shall be an allowable deduction. However, the deduction allowable under this section shall not apply to those cooperative or mutual associations whose income is principally derived from the sale in the regular course of business of tangible personal property other than water, agricultural products, or food sold at wholesale.",
     "(b) For the purposes of subdivision (a), “food sold at wholesale” means a sale of food to anyone engaged in the business of selling food who holds a seller’s permit issued pursuant to Section 6066, and who at the time of purchasing the food either:",
     "(1) Intends to sell it in the regular course of business.",
     "(2) Is unable to ascertain at the time of purchase whether the food will be sold or used for some other purpose.",
     "(c) For the purposes of subdivision (a), a credit union’s activities are “for or with” the members of the credit union if the activities involve the investment of surplus member savings capital in investments permitted for credit unions pursuant to Sections 14406, 14652, 14653, 14653.5, 14654, 14655, and 14656 of the Financial Code. “Surplus member savings capital” means the savings capital of credit union members which is in excess of the amount of savings capital which is loaned to members of the credit union. The term “savings capital” shall have the meaning set forth in subdivision (a) of Section 14400 of the Financial Code.",
     "(d) For purposes of subdivision (a), “income resulting from or arising out of business activities for or with their members” includes, but is not limited to, all income resulting from reciprocal transactions with member credit unions."]
  -- CA:24406@RTC24406.19611934
  | .retailPatron =>
    ["In the case of other associations organized and operated as co-operative corporations pursuant to Part 2 (commencing with Section 12200), Division 3, Title 1 of the Corporations Code, whose income is principally derived from the sale in the regular course of business of tangible personal property other than water, agricultural products or food sold at wholesale, all patronage refunds paid or accrued to patrons if the patronage refunds are made and allocated as follows:",
     "(a) Made pursuant to a pre-existing obligation which is created by the association’s bylaws or other written instrument.",
     "(b) Made from earnings which are attributable to business done by the association with the patrons to whom the patronage refunds are made, and allocated ratably according to patronage.",
     "(c) Allocated, and the patrons to whom the patronage refunds are to be made are notified of the allocation, on or before the due date for the filing of the association’s franchise tax return, including any extension of time, pursuant to this part, for the year in which the patronage occurred."]
  -- CA:24406.5@RTC24406.5.19893493
  | .gasPatron =>
    ["(a) In the case of gas producers’ cooperative associations organized and operated as cooperative corporations pursuant to Chapter 1 (commencing with Section 3001) of Part 4 of Division 1 of the Public Utilities Code, whose income is principally derived from the sale in the regular course of business of tangible personal property other than water, agricultural products or food sold at wholesale, all patronage refunds paid or accrued to patrons if the patronage refunds are made and allocated as follows:",
     "(1) Made pursuant to a preexisting obligation which is created by the association’s bylaws or other written instrument.",
     "(2) Made from earnings which are attributable to business done by the association with the patrons to whom the patronage refunds are made, and allocated ratably according to patronage.",
     "(3) Allocated, and the patrons to whom the patronage refunds are to be made are notified of the allocation, on or before the due date for the filing of the association’s franchise tax return, including any extension of time, pursuant to this part, for the year in which the patronage occurred.",
     "(b) Each cooperative corporation shall certify to the Franchise Tax Board its eligibility for the deduction provided by this section. Certification shall be made at the time and in the manner prescribed by the Franchise Tax Board in forms or instructions."]
  -- CA:24406.6@RTC24406.6.200569165
  | .netPatrons =>
    ["For purposes of Section 24373.5, and Sections 24404 to 24406.5, inclusive, net earnings shall not be reduced by amounts paid during the year as dividends on capital stock or other proprietary capital interests of the organization to the extent that the articles of incorporation, bylaws of the organization, or other contract with patrons provide that those dividends are in addition to amounts otherwise payable to patrons that are derived from business done for or with patrons during the taxable year."]
  -- US:1382
  | .subchapterCost =>
    ["Except as provided in subsection (b), the gross income of any organization to which this part applies shall be determined without any adjustment (as a reduction in gross receipts, an increase in cost of goods sold, or otherwise) by reason of any allocation or distribution to a patron out of the net earnings of such organization or by reason of any amount paid to a patron as a per-unit retain allocation (as defined in section 1388(f)).",
     "In determining the taxable income of an organization to which this part applies, there shall not be taken into account amounts paid during the payment period for the taxable year—",
     "as patronage dividends (as defined in section 1388(a)), to the extent paid in money, qualified written notices of allocation (as defined in section 1388(c)), or other property (except nonqualified written notices of allocation (as defined in section 1388(d))) with respect to patronage occurring during such taxable year;",
     "in money or other property (except written notices of allocation) in redemption of a nonqualified written notice of allocation which was paid as a patronage dividend during the payment period for the taxable year during which the patronage occurred;",
     "as per-unit retain allocations (as defined in section 1388(f)), to the extent paid in money, qualified per-unit retain certificates (as defined in section 1388(h)), or other property (except nonqualified per-unit retain certificates, as defined in section 1388(i)) with respect to marketing occurring during such taxable year; or",
     "in money or other property (except per-unit retain certificates) in redemption of a nonqualified per-unit retain certificate which was paid as a per-unit retain allocation during the payment period for the taxable year during which the marketing occurred.",
     "For purposes of this title, any amount not taken into account under the preceding sentence shall, in the case of an amount described in paragraph (1) or (2), be treated in the same manner as an item of gross income and as a deduction therefrom, and in the case of an amount described in paragraph (3) or (4), be treated as a deduction in arriving at gross income.",
     "In determining the taxable income of an organization described in section 1381(a)(1), there shall be allowed as a deduction (in addition to other deductions allowable under this chapter)—",
     "amounts paid during the taxable year as dividends on its capital stock; and",
     "amounts paid during the payment period for the taxable year—",
     "in money, qualified written notices of allocation, or other property (except nonqualified written notices of allocation) on a patronage basis to patrons with respect to its earnings during such taxable year which are derived from business done for the United States or any of its agencies or from sources other than patronage, or",
     "in money or other property (except written notices of allocation) in redemption of a nonqualified written notice of allocation which was paid, during the payment period for the taxable year during which the earnings were derived, on a patronage basis to a patron with respect to earnings derived from business or sources described in subparagraph (A).",
     "For purposes of subsections (b) and (c)(2), the payment period for any taxable year is the period beginning with the first day of such taxable year and ending with the fifteenth day of the ninth month following the close of such year. For purposes of subsections (b)(1) and (c)(2)(A), a qualified check issued during the payment period shall be treated as an amount paid in money during such period if endorsed and cashed on or before the 90th day after the close of such period.",
     "For purposes of subsection (b), in the case of a pooling arrangement for the marketing of products—",
     "the patronage shall (to the extent provided in regulations prescribed by the Secretary) be treated as patronage occurring during the taxable year in which the pool closes, and",
     "the marketing of products shall be treated as occurring during any of the taxable years in which the pool is open.",
     "If any portion of the earnings from business done with or for patrons is includible in the organization’s gross income for a taxable year after the taxable year during which the patronage occurred, then for purposes of applying paragraphs (1) and (2) of subsection (b) to such portion the patronage shall, to the extent provided in regulations prescribed by the Secretary, be considered to have occurred during the taxable year of the organization during which such earnings are includible in gross income.",
     "An organization described in section 1381(a) which is engaged in pooling arrangements for the marketing of products may compute its taxable income with respect to any pool opened prior to March 1, 1978 , under the completed crop pool method of accounting if—",
     "the organization has computed its taxable income under such method for the 10 taxable years ending with its first taxable year beginning after December 31, 1976 , and",
     "with respect to the pool, the organization has entered into an agreement with the United States or any of its agencies which includes provisions to the effect that—",
     "the United States or such agency shall provide a loan to the organization with the products comprising the pool serving as collateral for such loan,",
     "the organization shall use an amount equal to the proceeds of such loan to make price support advances to eligible producers (as determined by the United States or such agency), to defray costs of handling, processing, and storing such products, or to pay all or part of any administrative costs associated with the price support program,",
     "an amount equal to the net proceeds (as determined under such agreement) from the sale or exchange of the products in the pool shall be used to repay such loan until such loan is repaid in full (or all the products in the pool are disposed of), and",
     "the net gains (as determined under such agreement) from the sale or exchange of such products shall be distributed to eligible producers, except to the extent that the United States or such agency permits otherwise.",
     "For purposes of this subsection, the term “completed crop pool method of accounting” means a method of accounting under which gain or loss is computed separately for each crop year pool in the year in which the last of the products in the pool are disposed of."]
  -- US:1383
  | .subchapterRerun =>
    ["If, under section 1382(b)(2) or (4), or (c)(2)(B), a deduction is allowable to an organization for the taxable year for amounts paid in redemption of nonqualified written notices of allocation or nonqualified per-unit retain certificates, then the tax imposed by this chapter on such organization for the taxable year shall be the lesser of the following:",
     "the tax for the taxable year computed with such deduction; or",
     "an amount equal to—",
     "the tax for the taxable year computed without such deduction, minus",
     "the decrease in tax under this chapter for any prior taxable year (or years) which would result solely from treating such nonqualified written notices of allocation or nonqualified per-unit retain certificates as qualified written notices of allocation or qualified per-unit retain certificates (as the case may be).",
     "If the decrease in tax ascertained under subsection (a)(2)(B) exceeds the tax for the taxable year (computed without the deduction described in subsection (a)) such excess shall be considered to be a payment of tax on the last day prescribed by law for the payment of tax for the taxable year, and shall be refunded or credited in the same manner as if it were an overpayment for such taxable year.",
     "For purposes of determining the decrease in tax under subsection (a)(2)(B), the stated dollar amount of any nonqualified written notice of allocation or nonqualified per-unit retain certificate which is to be treated under such subsection as a qualified written notice of allocation or qualified per-unit retain certificate (as the case may be) shall be the amount paid in redemption of such written notice of allocation or per-unit retain certificate which is allowable as a deduction under section 1382(b)(2) or (4), or (c)(2)(B) for the taxable year.",
     "If the tax imposed by this chapter for the taxable year is the amount determined under subsection (a)(2), then the deduction described in subsection (a) shall not be taken into account for any purpose of this subtitle other than for purposes of this section."]
  -- US:1385
  | .subchapterPatron =>
    ["Except as otherwise provided in subsection (b), each person shall include in gross income—",
     "the amount of any patronage dividend which is paid in money, a qualified written notice of allocation, or other property (except a nonqualified written notice of allocation), and which is received by him during the taxable year from an organization described in section 1381(a),",
     "any amount, described in section 1382 (c)(2)(A) (relating to certain nonpatronage distributions by tax-exempt farmers’ cooperatives), which is paid in money, a qualified written notice of allocation, or other property (except a nonqualified written notice of allocation), and which is received by him during the taxable year from an organization described in section 1381(a)(1), and",
     "the amount of any per-unit retain allocation which is paid in qualified per-unit retain certificates and which is received by him during the taxable year from an organization described in section 1381(a).",
     "Under regulations prescribed by the Secretary, the amount of any patronage dividend, and any amount received on the redemption, sale, or other disposition of a nonqualified written notice of allocation which was paid as a patronage dividend, shall not be included in gross income to the extent that such amount—",
     "is properly taken into account as an adjustment to basis of property, or",
     "is attributable to personal, living, or family items.",
     "This subsection shall apply to—",
     "any nonqualified written notice of allocation which—",
     "was paid as a patronage dividend, or",
     "was paid by an organization described in section 1381(a)(1) on a patronage basis with respect to earnings derived from business or sources described in section 1382(c)(2)(A), and",
     "any nonqualified per-unit retain certificate which was paid as a per-unit retain allocation.",
     "In the case of any nonqualified written notice of allocation or nonqualified per-unit retain certificate to which this subsection applies, for purposes of this chapter—",
     "the basis of such written notice of allocation or per-unit retain certificate in the hands of the patron to whom such written notice of allocation or per-unit retain certificate was paid shall be zero,",
     "the basis of such written notice of allocation or per-unit retain certificate which was acquired from a decedent shall be its basis in the hands of the decedent, and",
     "gain on the redemption, sale, or other disposition of such written notice of allocation or per-unit retain certificate by any person shall, to the extent that the stated dollar amount of such written notice of allocation or per-unit retain certificate exceeds its basis, be considered as ordinary income."]
  -- US:1388
  | .subchapterNotice =>
    ["For purposes of this subchapter, the term “patronage dividend” means an amount paid to a patron by an organization to which part I of this subchapter applies—",
     "on the basis of quantity or value of business done with or for such patron,",
     "under an obligation of such organization to pay such amount, which obligation existed before the organization received the amount so paid, and",
     "which is determined by reference to the net earnings of the organization from business done with or for its patrons.",
     "Such term does not include any amount paid to a patron to the extent that (A) such amount is out of earnings other than from business done with or for patrons, or (B) such amount is out of earnings from business done with or for other patrons to whom no amounts are paid, or to whom smaller amounts are paid, with respect to substantially identical transactions. For purposes of paragraph (3), net earnings shall not be reduced by amounts paid during the year as dividends on capital stock or other proprietary capital interests of the organization to the extent that the articles of incorporation or bylaws of such organization or other contract with patrons provide that such dividends are in addition to amounts otherwise payable to patrons which are derived from business done with or for patrons during the taxable year.",
     "For purposes of this subchapter, the term “written notice of allocation” means any capital stock, revolving fund certificate, retain certificate, certificate of indebtedness, letter of advice, or other written notice, which discloses to the recipient the stated dollar amount allocated to him by the organization and the portion thereof, if any, which constitutes a patronage dividend.",
     "For purposes of this subchapter, the term “qualified written notice of allocation” means—",
     "a written notice of allocation which may be redeemed in cash at its stated dollar amount at any time within a period beginning on the date such written notice of allocation is paid and ending not earlier than 90 days from such date, but only if the distributee receives written notice of the right of redemption at the time he receives such written notice of allocation; and",
     "a written notice of allocation which the distributee has consented, in the manner provided in paragraph (2), to take into account at its stated dollar amount as provided in section 1385(a).",
     "Such term does not include any written notice of allocation which is paid as part of a patronage dividend or as part of a payment described in section 1382(c)(2)(A), unless 20 percent or more of the amount of such patronage dividend, or such payment, is paid in money or by qualified check.",
     "A distributee shall consent to take a written notice of allocation into account as provided in paragraph (1)(B) only by—",
     "making such consent in writing,",
     "obtaining or retaining membership in the organization after—",
     "such organization has adopted (after October 16, 1962 ) a bylaw providing that membership in the organization constitutes such consent, and",
     "he has received a written notification and copy of such bylaw, or",
     "if neither subparagraph (A) nor (B) applies, endorsing and cashing a qualified check, paid as a part of the patronage dividend or payment of which such written notice of allocation is also a part, on or before the 90th day after the close of the payment period for the taxable year of the organization for which such patronage dividend or payment is paid.",
     "Except as provided in subparagraph (B)—",
     "a consent described in paragraph (2) (A) shall be a consent with respect to all patronage of the distributee with the organization occurring (determined with the application of section 1382(e)) during the taxable year of the organization during which such consent is made and all subsequent taxable years of the organization; and",
     "a consent described in paragraph (2) (B) shall be a consent with respect to all patronage of the distributee with the organization occurring (determined without the application of section 1382(e)) after he received the notification and copy described in paragraph (2)(B)(ii).",
     "Any consent described in paragraph (2)(A) may be revoked (in writing) by the distributee at any time. Any such revocation shall be effective with respect to patronage occurring on or after the first day of the first taxable year of the organization beginning after the revocation is filed with such organization; except that in the case of a pooling arrangement described in section 1382(e), a revocation made by a distributee shall not be effective as to any pool with respect to which the distributee has been a patron before such revocation.",
     "Any consent described in paragraph (2)(B) shall not be effective with respect to any patronage occurring (determined without the application of section 1382(e)) after the distributee ceases to be a member of the organization or after the bylaws of the organization cease to contain the provision described in paragraph (2)(B)(i).",
     "For purposes of this subchapter, the term “qualified check” means only a check (or other instrument which is redeemable in money) which is paid as a part of a patronage dividend, or as a part of a payment described in section 1382(c)(2)(A), to a distributee who has not given consent as provided in paragraph (2)(A) or (B) with respect to such patronage dividend or payment, and on which there is clearly imprinted a statement that the endorsement and cashing of the check (or other instrument) constitutes the consent of the payee to include in his gross income, as provided in the Federal income tax laws, the stated dollar amount of the written notice of allocation which is a part of the patronage dividend or payment of which such qualified check is also a part. Such term does not include any check (or other instrument) which is paid as part of a patronage dividend or payment which does not include a written notice of allocation (other than a written notice of allocation described in paragraph (1)(A)).",
     "For purposes of this subchapter, the term “nonqualified written notice of allocation” means a written notice of allocation which is not described in subsection (c) or a qualified check which is not cashed on or before the 90th day after the close of the payment period for the taxable year for which the distribution of which it is a part is paid.",
     "For purposes of this subchapter, in determining amounts paid or received—",
     "property (other than a written notice of allocation or a per-unit retain certificate) shall be taken into account at its fair market value, and",
     "a qualified written notice of allocation or qualified per-unit retain certificate shall be taken into account at its stated dollar amount.",
     "For purposes of this subchapter, the term “per-unit retain allocation” means any allocation, by an organization to which part I of this subchapter applies, to a patron with respect to products marketed for him, the amount of which is fixed without reference to the net earnings of the organization pursuant to an agreement between the organization and the patron.",
     "For purposes of this subchapter, the term “per-unit retain certificate” means any written notice which discloses to the recipient the stated dollar amount of a per-unit retain allocation to him by the organization.",
     "For purposes of this subchapter, the term “qualified per-unit retain certificate” means any per-unit retain certificate which the distributee has agreed, in the manner provided in paragraph (2), to take into account at its stated dollar amount as provided in section 1385(a).",
     "A distributee shall agree to take a per-unit retain certificate into account as provided in paragraph (1) only by—",
     "making such agreement in writing, or",
     "obtaining or retaining membership in the organization after—",
     "such organization has adopted (after November 13, 1966 ) a bylaw providing that membership in the organization constitutes such agreement, and",
     "he has received a written notification and copy of such bylaw.",
     "Except as provided in subparagraph (B)—",
     "an agreement described in paragraph (2)(A) shall be an agreement with respect to all products delivered by the distributee to the organization during the taxable year of the organization during which such agreement is made and all subsequent taxable years of the organization; and",
     "an agreement described in paragraph (2)(B) shall be an agreement with respect to all products delivered by the distributee to the organization after he received the notification and copy described in paragraph (2)(B)(ii).",
     "Any agreement described in paragraph (2)(A) may be revoked (in writing) by the distributee at any time. Any such revocation shall be effective with respect to products delivered by the distributee on or after the first day of the first taxable year of the organization beginning after the revocation is filed with the organization; except that in the case of a pooling arrangement described in section 1382(e) a revocation made by a distributee shall not be effective as to any products which were delivered to the organization by the distributee before such revocation.",
     "Any agreement described in paragraph (2)(B) shall not be effective with respect to any products delivered after the distributee ceases to be a member of the organization or after the bylaws of the organization cease to contain the provision described in paragraph (2)(B)(i).",
     "For purposes of this subchapter, the term “nonqualified per-unit retain certificate” means a per-unit retain certificate which is not described in subsection (h).",
     "For purposes of this subchapter, in the case of any organization to which part I of this subchapter applies—",
     "The net earnings of such organization may, at its option, be determined by offsetting patronage losses (including any patronage loss carried to such year) which are attributable to 1 or more allocation units (whether such units are functional, divisional, departmental, geographic, or otherwise) against patronage earnings of 1 or more other such allocation units.",
     "If such an organization acquires the assets of another such organization in a transaction described in section 381(a), the acquiring organization may, in computing its net earnings for taxable years ending after the date of acquisition, offset losses of 1 or more allocation units of the acquiring or acquired organization against earnings of the acquired or acquiring organization, respectively, but only to the extent—",
     "such earnings are properly allocable to periods after the date of acquisition, and",
     "such earnings could have been offset by such losses if such earnings and losses had been derived from allocation units of the same organization.",
     "In the case of any organization which exercises its option under paragraph (1) for any taxable year, such organization shall, on or before the 15th day of the 9th month following the close of such taxable year, provide to its patrons a written notice which—",
     "states that the organization has offset earnings and losses from 1 or more of its allocation units and that such offset may have affected the amount which is being distributed to its patrons,",
     "states generally the identity of the offsetting allocation units, and",
     "states briefly what rights, if any, its patrons may have to additional financial information of such organization under terms of its charter, articles of incorporation, or bylaws, or under any provision of law.",
     "An organization may exclude from the information required to be provided under clause (ii) of subparagraph (A) any detailed or specific data regarding earnings or losses of such units which such organization determines would disclose commercially sensitive information which—",
     "could result in a competitive disadvantage to such organization, or",
     "could create a competitive advantage to the benefit of a competitor of such organization.",
     "If the Secretary determines that an organization failed to provide sufficient notice under this paragraph—",
     "the Secretary shall notify such organization, and",
     "such organization shall, upon receipt of such notification, provide to its patrons a revised notice meeting the requirements of this paragraph.",
     "Any such failure shall not affect the treatment of the organization under any provision of this subchapter or section 521.",
     "For purposes of this subsection, the terms “patronage earnings” and “patronage losses” means 1 1 So in original. Probably should be “mean”. earnings and losses, respectively, which are derived from business done with or for patrons of the organization.",
     "For purposes of section 521 and this subchapter, the marketing of the products of members or other producers shall include the feeding of such products to cattle, hogs, fish, chickens, or other animals and the sale of the resulting animals or animal products."]
  -- US:216
  | .tenantStock =>
    ["In the case of a tenant-stockholder (as defined in subsection (b)(2)), there shall be allowed as a deduction amounts (not otherwise deductible) paid or accrued to a cooperative housing corporation within the taxable year, but only to the extent that such amounts represent the tenant-stockholder’s proportionate share of—",
     "the real estate taxes allowable as a deduction to the corporation under section 164 which are paid or incurred by the corporation on the houses or apartment building and on the land on which such houses (or building) are situated, or",
     "the interest allowable as a deduction to the corporation under section 163 which is paid or incurred by the corporation on its indebtedness contracted—",
     "in the acquisition, construction, alteration, rehabilitation, or maintenance of the houses or apartment building, or",
     "in the acquisition of the land on which the houses (or apartment building) are situated.",
     "For purposes of this section—",
     "The term “cooperative housing corporation” means a corporation—",
     "having one and only one class of stock outstanding,",
     "each of the stockholders of which is entitled, solely by reason of his ownership of stock in the corporation, to occupy for dwelling purposes a house, or an apartment in a building, owned or leased by such corporation,",
     "no stockholder of which is entitled (either conditionally or unconditionally) to receive any distribution not out of earnings and profits of the corporation except on a complete or partial liquidation of the corporation, and",
     "meeting 1 or more of the following requirements for the taxable year in which the taxes and interest described in subsection (a) are paid or incurred:",
     "80 percent or more of the corporation’s gross income for such taxable year is derived from tenant-stockholders.",
     "At all times during such taxable year, 80 percent or more of the total square footage of the corporation’s property is used or available for use by the tenant-stockholders for residential purposes or purposes ancillary to such residential use.",
     "90 percent or more of the expenditures of the corporation paid or incurred during such taxable year are paid or incurred for the acquisition, construction, management, maintenance, or care of the corporation’s property for the benefit of the tenant-stockholders.",
     "The term “tenant-stockholder” means a person who is a stockholder in a cooperative housing corporation, and whose stock is fully paid-up in an amount not less than an amount shown to the satisfaction of the Secretary as bearing a reasonable relationship to the portion of the value of the corporation’s equity in the houses or apartment building and the land on which situated which is attributable to the house or apartment which such person is entitled to occupy.",
     "Except as provided in subparagraph (B), the term “tenant-stockholder’s proportionate share” means that proportion which the stock of the cooperative housing corporation owned by the tenant-stockholder is of the total outstanding stock of the corporation (including any stock held by the corporation).",
     "If, for any taxable year—",
     "each dwelling unit owned or leased by a cooperative housing corporation is separately allocated a share of such corporation’s real estate taxes described in subsection (a)(1) or a share of such corporation’s interest described in subsection (a)(2), and",
     "such allocations reasonably reflect the cost to such corporation of such taxes, or of such interest, attributable to the tenant-stockholder’s dwelling unit (and such unit’s share of the common areas),",
     "then the term “tenant-stockholder’s proportionate share” means the shares determined in accordance with the allocations described in subclause (II).",
     "Clause (i) shall apply with respect to any cooperative housing corporation only if such corporation elects its application. Such an election, once made, may be revoked only with the consent of the Secretary.",
     "For purposes of this subsection, in determining whether a corporation is a cooperative housing corporation, stock owned and apartments leased by the United States or any of its possessions, a State or any political subdivision thereof, or any agency or instrumentality of the foregoing empowered to acquire shares in a cooperative housing corporation for the purpose of providing housing facilities, shall not be taken into account.",
     "For purposes of this section, in the following cases there shall not be taken into account the fact that (by agreement with the cooperative housing corporation) the person or his nominee may not occupy the house or apartment without the prior approval of such corporation:",
     "In any case where a person acquires stock of a cooperative housing corporation by operation of law.",
     "In any case where a person other than an individual acquires stock of a cooperative housing corporation.",
     "In any case where the original seller acquires any stock of the cooperative housing corporation from the corporation not later than 1 year after the date on which the apartments or houses (or leaseholds therein) are transferred by the original seller to the corporation.",
     "For purposes of paragraph (5), the term “original seller” means the person from whom the corporation has acquired the apartments or houses (or leaseholds therein).",
     "So much of the stock of a tenant-stockholder in a cooperative housing corporation as is allocable, under regulations prescribed by the Secretary, to a proprietary lease or right of tenancy in property subject to the allowance for depreciation under section 167(a) shall, to the extent such proprietary lease or right of tenancy is used by such tenant-stockholder in a trade or business or for the production of income, be treated as property subject to the allowance for depreciation under section 167(a). The preceding sentence shall not be construed to limit or deny a deduction for depreciation under section 167(a) by a cooperative housing corporation with respect to property owned by such a corporation and leased to tenant-stockholders.",
     "The amount of any deduction for depreciation allowable under section 167(a) to a tenant-stockholder with respect to any stock for any taxable year by reason of paragraph (1) shall not exceed the adjusted basis of such stock as of the close of the taxable year of the tenant-stockholder in which such deduction was incurred.",
     "The amount of any deduction which is not allowed by reason of subparagraph (A) shall, subject to the provisions of subparagraph (A), be treated as a deduction allowable under section 167(a) in the succeeding taxable year.",
     "No deduction shall be allowed to a stockholder in a cooperative housing corporation for any amount paid or accrued to such corporation during any taxable year (in excess of the stockholder’s proportionate share of the items described in subsections (a)(1) and (a)(2)) to the extent that, under regulations prescribed by the Secretary, such amount is properly allocable to amounts paid or incurred at any time by the corporation which are chargeable to the corporation’s capital account. The stockholder’s adjusted basis in the stock in the corporation shall be increased by the amount of such disallowance.",
     "Except as provided in regulations no gain or loss shall be recognized on the distribution by a cooperative housing corporation of a dwelling unit to a stockholder in such corporation if such distribution is in exchange for the stockholder’s stock in such corporation and such dwelling unit is used as his principal residence (within the meaning of section 121)."]
  -- CA:24382@RTC24382.199387753
  | .leaseShares =>
    ["(a) Section 216 of the Internal Revenue Code, relating to deduction of taxes, interest, and business depreciation by cooperative housing corporation tenant-stockholder, shall apply, except as otherwise provided.",
     "(b) Section 6282(b) of Public Law 100-647, relating to the effective date for distributions by cooperative housing corporations, shall apply."]
  -- US:167
  | .termAmortization =>
    ["There shall be allowed as a depreciation deduction a reasonable allowance for the exhaustion, wear and tear (including a reasonable allowance for obsolescence)—",
     "of property used in the trade or business, or",
     "of property held for the production of income.",
     "For determination of depreciation deduction in case of property to which section 168 applies, see section 168.",
     "The basis on which exhaustion, wear and tear, and obsolescence are to be allowed in respect of any property shall be the adjusted basis provided in section 1011, for the purpose of determining the gain on the sale or other disposition of such property.",
     "If any property is acquired subject to a lease—",
     "no portion of the adjusted basis shall be allocated to the leasehold interest, and",
     "the entire adjusted basis shall be taken into account in determining the depreciation deduction (if any) with respect to the property subject to the lease.",
     "In the case of property held by one person for life with remainder to another person, the deduction shall be computed as if the life tenant were the absolute owner of the property and shall be allowed to the life tenant. In the case of property held in trust, the allowable deduction shall be apportioned between the income beneficiaries and the trustee in accordance with the pertinent provisions of the instrument creating the trust, or, in the absence of such provisions, on the basis of the trust income allocable to each. In the case of an estate, the allowable deduction shall be apportioned between the estate and the heirs, legatees, and devisees on the basis of the income of the estate allocable to each.",
     "No depreciation deduction shall be allowed under this section (and no depreciation or amortization deduction shall be allowed under any other provision of this subtitle) to the taxpayer for any term interest in property for any period during which the remainder interest in such property is held (directly or indirectly) by a related person.",
     "This subsection shall not apply to any term interest to which section 273 applies.",
     "This subsection shall not apply to the holder of the dividend rights which were separated from any stripped preferred stock to which section 305(e)(1) applies.",
     "If, but for this subsection, a depreciation or amortization deduction would be allowable to the taxpayer with respect to any term interest in property—",
     "the taxpayer’s basis in such property shall be reduced by any depreciation or amortization deductions disallowed under this subsection, and",
     "the basis of the remainder interest in such property shall be increased by the amount of such disallowed deductions (properly adjusted for any depreciation deductions allowable under subsection (d) to the taxpayer).",
     "No increase in the basis of the remainder interest shall be made under paragraph (3)(B) for any disallowed deductions attributable to periods during which the term interest was held—",
     "by an organization exempt from tax under this subtitle, or",
     "by a nonresident alien individual or foreign corporation but only if income from the term interest is not effectively connected with the conduct of a trade or business in the United States.",
     "If, but for this subsection, a depreciation or amortization deduction would be allowable to any person with respect to any term interest in property, the principles of subsection (d) shall apply to such person with respect to such term interest.",
     "For purposes of this subsection—",
     "The term “term interest in property” has the meaning given such term by section 1001(e)(2).",
     "The term “related person” means any person bearing a relationship to the taxpayer described in subsection (b) or (e) of section 267.",
     "The Secretary shall prescribe such regulations as may be necessary to carry out the purposes of this subsection, including regulations preventing avoidance of this subsection through cross-ownership arrangements or otherwise.",
     "If a depreciation deduction is allowable under subsection (a) with respect to any computer software, such deduction shall be computed by using the straight line method and a useful life of 36 months.",
     "For purposes of this section, the term “computer software” has the meaning given to such term by section 197(e)(3)(B); except that such term shall not include any such software which is an amortizable section 197 intangible.",
     "In the case of computer software which would be tax-exempt use property as defined in subsection (h) of section 168 if such section applied to computer software, the useful life under subparagraph (A) shall not be less than 125 percent of the lease term (within the meaning of section 168(i)(3)).",
     "If a depreciation deduction is allowable under subsection (a) with respect to any property described in subparagraph (B), (C), or (D) of section 197(e)(4), such deduction shall be computed in accordance with regulations prescribed by the Secretary. If such property would be tax-exempt use property as defined in subsection (h) of section 168 if such section applied to such property, the useful life under such regulations shall not be less than 125 percent of the lease term (within the meaning of section 168(i)(3)).",
     "If a depreciation deduction is allowable under subsection (a) with respect to any right described in section 197(e)(6), such deduction shall be computed by using the straight line method and a useful life of 108 months.",
     "If the depreciation deduction allowable under this section to any taxpayer with respect to any property is determined under the income forecast method or any similar method—",
     "the income from the property to be taken into account in determining the depreciation deduction under such method shall be equal to the amount of income earned in connection with the property before the close of the 10th taxable year following the taxable year in which the property was placed in service,",
     "the adjusted basis of the property shall only include amounts with respect to which the requirements of section 461(h) are satisfied,",
     "the depreciation deduction under such method for the 10th taxable year beginning after the taxable year in which the property was placed in service shall be equal to the adjusted basis of such property as of the beginning of such 10th taxable year, and",
     "such taxpayer shall pay (or be entitled to receive) interest computed under the look-back method of paragraph (2) for any recomputation year.",
     "The interest computed under the look-back method of this paragraph for any recomputation year shall be determined by—",
     "first determining the depreciation deductions under this section with respect to such property which would have been allowable for prior taxable years if the determination of the amounts so allowable had been made on the basis of the sum of the following (instead of the estimated income from such property)—",
     "the actual income earned in connection with such property for periods before the close of the recomputation year, and",
     "an estimate of the future income to be earned in connection with such property for periods after the recomputation year and before the close of the 10th taxable year following the taxable year in which the property was placed in service,",
     "second, determining (solely for purposes of computing such interest) the overpayment or underpayment of tax for each such prior taxable year which would result solely from the application of subparagraph (A), and",
     "then using the adjusted overpayment rate (as defined in section 460(b)(7)), compounded daily, on the overpayment or underpayment determined under subparagraph (B).",
     "For purposes of the preceding sentence, any cost incurred after the property is placed in service (which is not treated as a separate property under paragraph (5)) shall be taken into account by discounting (using the Federal mid-term rate determined under section 1274(d) as of the time such cost is incurred) such cost to its value as of the date the property is placed in service. The taxpayer may elect with respect to any property to have the preceding sentence not apply to such property.",
     "Paragraph (1)(D) shall not apply with respect to any property which had a cost basis of $100,000 or less.",
     "For purposes of this subsection, except as provided in regulations, the term “recomputation year” means, with respect to any property, the 3d and the 10th taxable years beginning after the taxable year in which the property was placed in service, unless the actual income earned in connection with the property for the period before the close of such 3d or 10th taxable year is within 10 percent of the income earned in connection with the property for such period which was taken into account under paragraph (1)(A).",
     "For purposes of this subsection, the following costs shall be treated as separate properties:",
     "Any costs incurred with respect to any property after the 10th taxable year beginning after the taxable year in which the property was placed in service.",
     "Any costs incurred after the property is placed in service and before the close of such 10th taxable year if such costs are significant and give rise to a significant increase in the income from the property which was not included in the estimated income from the property.",
     "In the case of property which is 1 or more episodes in a television series, income from syndicating such series shall not be required to be taken into account under this subsection before the earlier of—",
     "the 4th taxable year beginning after the date the first episode in such series is placed in service, or",
     "the earliest taxable year in which the taxpayer has an arrangement relating to the future syndication of such series.",
     "For purposes of this subsection, in the case of television and motion picture films, the income from the property shall include income from the exploitation of characters, designs, scripts, scores, and other incidental income associated with such films, but only to the extent that such income is earned in connection with the ultimate use of such items by, or the ultimate sale of merchandise to, persons who are not related persons (within the meaning of section 267(b)) to the taxpayer.",
     "For purposes of subtitle F (other than sections 6654 and 6655), any interest required to be paid by the taxpayer under paragraph (1) for any recomputation year shall be treated as an increase in the tax imposed by this chapter for such year.",
     "For purposes of this subsection, the income with respect to any property shall be the taxpayer’s gross income from such property.",
     "For purposes of paragraph (2), determinations of the amount of income earned in connection with any property shall be made in the same manner as for purposes of applying the income forecast method; except that any income from the disposition of such property shall be taken into account.",
     "Rules similar to the rules of section 460(b)(4) shall apply for purposes of this subsection.",
     "The depreciation deduction allowable under this section may be determined under the income forecast method or any similar method only with respect to—",
     "property described in paragraph (3) or (4) of section 168(f),",
     "copyrights,",
     "books,",
     "patents, and",
     "other property specified in regulations.",
     "Such methods may not be used with respect to any amortizable section 197 intangible (as defined in section 197(c)).",
     "For purposes of determining the depreciation deduction allowable with respect to a property under this subsection, the taxpayer may include participations and residuals with respect to such property in the adjusted basis of such property for the taxable year in which the property is placed in service, but only to the extent that such participations and residuals relate to income estimated (for purposes of this subsection) to be earned in connection with the property before the close of the 10th taxable year referred to in paragraph (1)(A).",
     "For purposes of this paragraph, the term “participations and residuals” means, with respect to any property, costs the amount of which by contract varies with the amount of income earned in connection with such property.",
     "If the adjusted basis of any property is determined under this paragraph, paragraph (4) shall be applied by substituting “for each taxable year in such period” for “for such period”.",
     "Notwithstanding subparagraph (A), the taxpayer may exclude participations and residuals from the adjusted basis of such property and deduct such participations and residuals in the taxable year that such participations and residuals are paid.",
     "Deductions computed in accordance with this paragraph shall be allowable notwithstanding paragraph (1)(B), section 263, 263A, 404, 419, or 461(h).",
     "The Secretary shall prescribe appropriate adjustments to the basis of property and to the look-back method for the additional amounts allowable as a deduction solely by reason of this paragraph.",
     "If an election is in effect under this paragraph for any taxable year, then, notwithstanding paragraph (1), any expense which—",
     "is paid or incurred by the taxpayer in creating or acquiring any applicable musical property placed in service during the taxable year, and",
     "is otherwise properly chargeable to capital account,",
     "shall be amortized ratably over the 5-year period beginning with the month in which the property was placed in service. The preceding sentence shall not apply to any expense which, without regard to this paragraph, would not be allowable as a deduction.",
     "Except as provided in this paragraph, no depreciation or amortization deduction shall be allowed with respect to any expense to which subparagraph (A) applies.",
     "For purposes of this paragraph—",
     "The term “applicable musical property” means any musical composition (including any accompanying words), or any copyright with respect to a musical composition, which is property to which this subsection applies without regard to this paragraph.",
     "Such term shall not include any property—",
     "with respect to which expenses are treated as qualified creative expenses to which section 263A(h) applies,",
     "to which a simplified procedure established under section 263A(i)(2) 1 1 See References in Text note below. applies, or",
     "which is an amortizable section 197 intangible (as defined in section 197(c)).",
     "An election under this paragraph shall be made at such time and in such form as the Secretary may prescribe and shall apply to all applicable musical property placed in service during the taxable year for which the election applies.",
     "An election may not be made under this paragraph for any taxable year beginning after December 31, 2010 .",
     "Any geological and geophysical expenses paid or incurred in connection with the exploration for, or development of, oil or gas within the United States (as defined in section 638) shall be allowed as a deduction ratably over the 24-month period beginning on the date that such expense was paid or incurred.",
     "For purposes of paragraph (1), any payment paid or incurred during the taxable year shall be treated as paid or incurred on the mid-point of such taxable year.",
     "Except as provided in this subsection, no depreciation or amortization deduction shall be allowed with respect to such payments.",
     "If any property with respect to which geological and geophysical expenses are paid or incurred is retired or abandoned during the 24-month period described in paragraph (1), no deduction shall be allowed on account of such retirement or abandonment and the amortization deduction under this subsection shall continue with respect to such payment.",
     "In the case of a major integrated oil company, paragraphs (1) and (4) shall be applied by substituting “7-year” for “24 month”.",
     "For purposes of this paragraph, the term “major integrated oil company” means, with respect to any taxable year, a producer of crude oil—",
     "which has an average daily worldwide production of crude oil of at least 500,000 barrels for the taxable year,",
     "which had gross receipts in excess of $1,000,000,000 for its last taxable year ending during calendar year 2005, and",
     "to which subsection (c) of section 613A does not apply by reason of paragraph (4) of section 613A(d), determined—",
     "by substituting “15 percent” for “5 percent” each place it occurs in paragraph (3) of section 613A(d), and",
     "without regard to whether subsection (c) of section 613A does not apply by reason of paragraph (2) of section 613A(d).",
     "For purposes of clauses (i) and (ii), all persons treated as a single employer under subsections (a) and (b) of section 52 shall be treated as 1 person and, in case of a short taxable year, the rule under section 448(c)(3)(B) shall apply.",
     "For additional rule applicable to depreciation of improvements in the case of mines, oil and gas wells, other natural deposits, and timber, see section 611.",
     "For amortization of goodwill and certain other intangibles, see section 197."]
  -- CA:24368.1@RTC24368.1.199111771
  | .termRelated =>
    ["(a) Section 167(e) of the Internal Revenue Code, relating to certain term interests not depreciable, shall apply.",
     "(b) The provisions of Section 7622(b) of Public Law 101-239, relating to the effective date of changes in treatment of transfers of franchises, trademarks, and trade names, shall apply.",
     "(c) The provisions of Section 7645(b) of Public Law 101-239, relating to the effective date of disallowance of depreciation for certain term interests, shall apply."]
  -- CA:24343.5@RTC24343.5.2000862123
  | .rideExpense =>
    ["(a) In addition to the deduction allowed by Section 24343, a deduction shall be allowed to an employer as an ordinary and necessary expense paid or incurred during the taxable year in carrying on any trade or business for those expenses involved in any of the following ridesharing arrangements:",
     "(1) Subsidizing employees commuting in vanpools.",
     "(2) Subsidizing employees commuting in private commuter buses or buspools.",
     "(3) Subsidizing monthly transit passes for its employees or for use by the employee’s dependents, except that no deduction shall be allowed for transit passes issued for the use of elementary and secondary school students.",
     "(4) Subsidizing employees commuting in subscription taxipools.",
     "(5) Subsidizing employees commuting in a carpool.",
     "(6) In the case of an employer who offers free parking to its employees, offering a cash equivalent to employees who do not require parking, including a parking cash-out program, as defined by subdivision (f) of Section 65088.1 of the Government Code.",
     "(7) Providing free or preferential parking to carpools, vanpools, or any other vehicle used in a ridesharing arrangement.",
     "(8) Making facility improvements to encourage employees, for the purpose of commuting from their homes, to participate in ridesharing arrangements, to use bicycles, or to walk. These facility improvements may include, but are not limited to, any of the following: the construction of bus shelters; the installation of bicycle racks and other bicycle-related facilities, such as showers and locker rooms; and parking lot modifications to provide carpools, vanpools, or buspools with preferential treatment. The cost of these facility improvements shall be allowed as a depreciation deduction. Notwithstanding subdivision (c), the depreciation deduction shall be allowable over a 36-month period.",
     "(9) Providing company commuter van or bus service to its employees and to others for commuting from their homes, but not for transportation required as part of the employer’s business activities, except as otherwise provided in this section. The capital costs of providing this service shall not be an eligible deduction under this section.",
     "(10) Providing to employees transportation services which are required as part of the employer’s business activities to the extent that the transportation would be provided by employees without reimbursement in the absence of an employer-sponsored ridesharing incentive program. The capital costs of providing this service shall not be an eligible deduction under this section.",
     "(b) For purposes of this section:",
     "(1) “Employer” means either of the following:",
     "(A) A taxpayer for whom services are performed by employees, except entities which are not subject to tax under this part.",
     "(B) A taxpayer which is a private or public educational institution which enrolls students at higher than the secondary level.",
     "(2) “Employee” means either of the following:",
     "(A) An individual who performs service for an employer for more than eight hours per week for remuneration.",
     "(B) Any commuting student, as defined in paragraph (3).",
     "(3) “Commuting student” means a registered full-time student at a college, university, or other postsecondary educational institution, who lives apart from the property which is designated as the “employment site” for the purpose of this section, and who travels between his or her residence and the designated employment site on a regular, though not necessarily daily, basis.",
     "(4) “Employer-sponsored ridesharing incentive program” means a program undertaken by an employer either alone or in cooperation with other employers to encourage or provide, or both, fiscal other incentives to employees to make the home-to-work commute trip by any mode other than the single-occupant motor vehicle.",
     "(5) “Company commuter bus or van” means a highway vehicle which meets all of the following criteria:",
     "(A) Has at least seven or more persons commuting on a daily basis to and from work.",
     "(B) At least 50 percent of the mileage of which can be reasonably expected to be used for the purpose of transporting employees to and from work.",
     "(C) Is acquired by the taxpayer on or after the date of enactment of this legislation.",
     "(6) “Vanpool” means seven or more persons commuting on a daily basis to and from work by means of a vehicle with a seating arrangement designed to carry 7 to 15 adult persons.",
     "(7) “Monthly transit pass” means any bulk purchase of transit rides that entitles the purchaser to 40 or more rides per month, whether at a discount rate or the base fare rate.",
     "(8) “Transit” means transportation service for use by the general public that utilizes buses, railcars, or ferries with a seating capacity of 16 or more persons.",
     "(9) “Subscription taxipool” means a type of service in which employers or groups of employees contract with a public or private taxi operator to provide daily commuter service for a group of preassembled subscribers on a prepaid or daily-fare basis, following a relatively fixed route and schedule tailored to meet the needs of the subscribers.",
     "(10) “Ridesharing arrangement” means the transportation of persons in a motor vehicle where that transportation is incidental to another purpose of the driver. The term includes ridesharing arrangements known as carpools, vanpools, and buspools.",
     "(11) “Carpool” means two or more persons commuting on a daily basis to and from work by means of a vehicle with a seating arrangement designed to carry less than seven adults, including the driver.",
     "(12) “Buspool” means 16 or more persons commuting on a daily basis to and from work by means of a vehicle with a seating arrangement designed to carry more than 15 adult passengers.",
     "(13) “Private commuter bus” means a highway vehicle which meets all of the following criteria:",
     "(A) Has a seating capacity of at least seven adults, including the driver.",
     "(B) At least 50 percent of the mileage of which can be reasonably expected to be used for the purpose of transporting employees to and from work.",
     "(C) Is acquired by the taxpayer on or after the date of enactment of this section.",
     "(D) With respect to which the taxpayer makes an election under this paragraph on its return for the taxable year in which the vehicle is placed in service."]
  -- US:269
  | .acquisitionPurpose =>
    ["If—",
     "any person or persons acquire, directly or indirectly, control of a corporation, or",
     "any corporation acquires, directly or indirectly, property of another corporation, not controlled, directly or indirectly, immediately before such acquisition, by such acquiring corporation or its stockholders, the basis of which property, in the hands of the acquiring corporation, is determined by reference to the basis in the hands of the transferor corporation,",
     "and the principal purpose for which such acquisition was made is evasion or avoidance of Federal income tax by securing the benefit of a deduction, credit, or other allowance which such person or corporation would not otherwise enjoy, then the Secretary may disallow such deduction, credit, or other allowance. For purposes of paragraphs (1) and (2), control means the ownership of stock possessing at least 50 percent of the total combined voting power of all classes of stock entitled to vote or at least 50 percent of the total value of shares of all classes of stock of the corporation.",
     "If—",
     "there is a qualified stock purchase by a corporation of another corporation,",
     "an election is not made under section 338 with respect to such purchase,",
     "the acquired corporation is liquidated pursuant to a plan of liquidation adopted not more than 2 years after the acquisition date, and",
     "the principal purpose for such liquidation is the evasion or avoidance of Federal income tax by securing the benefit of a deduction, credit, or other allowance which the acquiring corporation would not otherwise enjoy,",
     "then the Secretary may disallow such deduction, credit, or other allowance.",
     "For purposes of paragraph (1), the terms “qualified stock purchase” and “acquisition date” have the same respective meanings as when used in section 338.",
     "In any case to which subsection (a) or (b) applies the Secretary is authorized—",
     "to allow as a deduction, credit, or allowance any part of any amount disallowed by such subsection, if he determines that such allowance will not result in the evasion or avoidance of Federal income tax for which the acquisition was made; or",
     "to distribute, apportion, or allocate gross income, and distribute, apportion, or allocate the deductions, credits, or allowances the benefit of which was sought to be secured, between or among the corporations, or properties, or parts thereof, involved, and to allow such deductions, credits, or allowances so distributed, apportioned, or allocated, but to give effect to such allowance only to such extent as he determines will not result in the evasion or avoidance of Federal income tax for which the acquisition was made; or",
     "to exercise his powers in part under paragraph (1) and in part under paragraph (2)."]
  -- CA:24431@RTC24431.19851461111
  | .localPurpose =>
    ["(a) If—",
     "(1) Any person or persons acquire, or acquired on or after October 8, 1940, directly or indirectly, control of a corporation; or",
     "(2) Any corporation acquires, or acquired on or after October 8, 1940, directly or indirectly, property of another corporation, not controlled, directly or indirectly, immediately before such acquisition, by such acquiring corporation or its stockholders, the basis of which property, in the hands of the acquiring corporation, is determined by reference to the basis in the hands of the transferor corporation;",
     "and the principal purpose for which such acquisition was made is evasion or avoidance of tax under this part by securing the benefit of a deduction, credit, or other allowance which such person or corporation would not otherwise enjoy, then such deduction, credit, or other allowance shall not be allowed. For purposes of this subdivision, control means the ownership of stock possessing at least 50 percent of the total combined voting power of all classes of stock entitled to vote or at least 50 percent of the total value of shares of all classes of stock of the corporation.",
     "(b) (1) If—",
     "(A) There is a qualified stock purchase by a corporation of another corporation,",
     "(B) An election is not made under Section 24519 with respect to that purchase,",
     "(C) The acquired corporation is liquidated pursuant to a plan of liquidation adopted not more than two years after the acquisition date, and",
     "(D) The principal purpose for that liquidation is the evasion or avoidance of tax under this part by securing the benefit of a deduction, credit, or other allowance which the acquiring corporation would not otherwise enjoy,",
     "then the Franchise Tax Board may disallow that deduction, credit, or other allowance.",
     "(2) For purposes of paragraph (1), the terms “qualified stock purchase” and “acquisition date” have the same respective meanings as when used in Section 24519.",
     "(c) In any case to which subdivision (a) applies, the Franchise Tax Board may do any of the following:",
     "(1) Allow as a deduction, credit, or allowance any part of any amount disallowed by that section, if it determines that such allowance will not result in the evasion or avoidance of tax under this part for which the acquisition was made.",
     "(2) Distribute, apportion, or allocate gross income, and distribute, apportion, or allocate the deductions, credits, or allowances the benefit of which was sought to be secured, between or among the corporations, or properties, or parts thereof, involved, and to allow those deductions, credits, or allowances so distributed, apportioned, or allocated, but to give effect to that allowance only to the extent which it determines shall not result in the evasion or avoidance of tax under this part for which the acquisition was made.",
     "(3) Exercise its powers, in part, under paragraph (1) and, in part, under paragraph (2)."]
  -- US:280H
  | .serviceFirm =>
    ["If—",
     "an election by a personal service corporation under section 444 is in effect for a taxable year, and",
     "such corporation does not meet the minimum distribution requirements of subsection (c) for such taxable year,",
     "then the deduction otherwise allowed under this chapter for applicable amounts paid or incurred by such corporation to employee-owners shall not exceed the maximum deductible amount. The preceding sentence shall not apply for purposes of subchapter G (relating to personal holding companies).",
     "If any amount is not allowed as a deduction for a taxable year under subsection (a), such amount shall be treated as paid or incurred in the succeeding taxable year.",
     "For purposes of this section—",
     "A personal service corporation meets the minimum distribution requirements of this subsection if the applicable amounts paid or incurred during the deferral period of the taxable year (determined without regard to subsection (b)) equal or exceed the lesser of—",
     "the product of—",
     "the applicable amounts paid during the preceding taxable year, divided by the number of months in such taxable year, multiplied by",
     "the number of months in the deferral period of the preceding taxable year, or",
     "the applicable percentage of the adjusted taxable income for the deferral period of the taxable year.",
     "The term “applicable percentage” means the percentage (not in excess of 95 percent) determined by dividing—",
     "the applicable amounts paid or incurred during the 3 taxable years immediately preceding the taxable year, by",
     "the adjusted taxable income of such corporation for such 3 taxable years.",
     "For purposes of this section, the term “maximum deductible amount” means the sum of—",
     "the applicable amounts paid during the deferral period, plus",
     "an amount equal to the product of—",
     "the amount determined under paragraph (1), divided by the number of months in the deferral period, multiplied by",
     "the number of months in the nondeferral period.",
     "No net operating loss carryback shall be allowed to (or from) any taxable year of a personal service corporation to which an election under section 444 applies.",
     "For purposes of this section—",
     "The term “applicable amount” means any amount paid to an employee-owner which is includible in the gross income of such employee, other than—",
     "any gain from the sale or exchange of property between the owner-employee and the corporation, or",
     "any dividend paid by the corporation.",
     "The term “employee-owner” has the meaning given such term by section 269A(b)(2) (as modified by section 441(i)(2)).",
     "The term “deferral period” has the meaning given to such term by section 444(b)(4).",
     "The term “nondeferral period” means the portion of the taxable year of the personal service corporation which occurs after the portion of such year constituting the deferral period.",
     "The term “adjusted taxable income” means taxable income determined without regard to—",
     "any amount paid to an employee-owner which is includible in the gross income of such employee-owner, and",
     "any net operating loss carryover to the extent such carryover is attributable to amounts described in subparagraph (A).",
     "The term “personal service corporation” has the meaning given to such term by section 441(i)(2)."]
  -- CA:24442.5@RTC24442.5.2000862170
  | .paymentsCA =>
    ["Section 280H of the Internal Revenue Code, relating to limitation on certain amounts paid to employee-owners by personal service corporations electing alternative taxable years, shall apply to taxable years beginning on or after January 1, 1989, except as otherwise provided."]
  -- US:279
  | .purchaseDebt =>
    ["No deduction shall be allowed for any interest paid or incurred by a corporation during the taxable year with respect to its corporate acquisition indebtedness to the extent that such interest exceeds—",
     "$5,000,000, reduced by",
     "the amount of interest paid or incurred by such corporation during such year on obligations (A) issued to provide consideration for an acquisition described in paragraph (1) of subsection (b), but (B) which are not corporate acquisition indebtedness.",
     "For purposes of this section, the term “corporate acquisition indebtedness” means any obligation evidenced by a bond, debenture, note, or certificate or other evidence of indebtedness issued by a corporation (hereinafter in this section referred to as “issuing corporation”) if—",
     "such obligation is issued to provide consideration for the acquisition of—",
     "stock in another corporation (hereinafter in this section referred to as “acquired corporation”), or",
     "assets of another corporation (hereinafter in this section referred to as “acquired corporation”) pursuant to a plan under which at least two-thirds (in value) of all the assets (excluding money) used in trades and businesses carried on by such corporation are acquired,",
     "such obligation is either—",
     "subordinated to the claims of trade creditors of the issuing corporation generally, or",
     "expressly subordinated in right of payment to the payment of any substantial amount of unsecured indebtedness, whether outstanding or subsequently issued, of the issuing corporation,",
     "the bond or other evidence of indebtedness is either—",
     "convertible directly or indirectly into stock of the issuing corporation, or",
     "part of an investment unit or other arrangement which includes, in addition to such bond or other evidence of indebtedness, an option to acquire, directly or indirectly, stock in the issuing corporation, and",
     "as of a day determined under subsection (c)(1), either—",
     "the ratio of debt to equity (as defined in subsection (c)(2)) of the issuing corporation exceeds 2 to 1, or",
     "the projected earnings (as defined in subsection (c)(3)) do not exceed 3 times the annual interest to be paid or incurred (determined under subsection (c)(4)).",
     "For purposes of subsection (b)(4)—",
     "Determinations are to be made as of the last day of any taxable year of the issuing corporation in which it issues any obligation to provide consideration for an acquisition described in subsection (b)(1) of stock in, or assets of, the acquired corporation.",
     "The term “ratio of debt to equity” means the ratio which the total indebtedness of the issuing corporation bears to the sum of its money and all its other assets (in an amount equal to their adjusted basis for determining gain) less such total indebtedness.",
     "The term “projected earnings” means the “average annual earnings” (as defined in subparagraph (B)) of—",
     "the issuing corporation only, if clause (ii) does not apply, or",
     "both the issuing corporation and the acquired corporation, in any case where the issuing corporation has acquired control (as defined in section 368(c)), or has acquired substantially all of the properties, of the acquired corporation.",
     "The average annual earnings referred to in subparagraph (A) is, for any corporation, the amount of its earnings and profits for any 3-year period ending with the last day of a taxable year of the issuing corporation described in paragraph (1), computed without reduction for—",
     "interest paid or incurred,",
     "depreciation or amortization allowed under this chapter,",
     "liability for tax under this chapter, and",
     "distributions to which section 301(c)(1) applies (other than such distributions from the acquired to the issuing corporation),",
     "and reduced to an annual average for such 3-year period pursuant to regulations prescribed by the Secretary. Such regulations shall include rules for cases where any corporation was not in existence for all of such 3-year period or such period includes only a portion of a taxable year of any corporation.",
     "The term “annual interest to be paid or incurred” means—",
     "if subparagraph (B) does not apply, the annual interest to be paid or incurred by the issuing corporation only, determined by reference to its total indebtedness outstanding, or",
     "if projected earnings are determined under clause (ii) of paragraph (3)(A), the annual interest to be paid or incurred by both the issuing corporation and the acquired corporation, determined by reference to their combined total indebtedness outstanding.",
     "With respect to any corporation which is a bank (as defined in section 581) or is primarily engaged in a lending or finance business—",
     "in determining under paragraph (2) the ratio of debt to equity of such corporation (or of the affiliated group of which such corporation is a member), the total indebtedness of such corporation (and the assets of such corporation) shall be reduced by an amount equal to the total indebtedness owed to such corporation which arises out of the banking business of such corporation, or out of the lending or finance business of such corporation, as the case may be;",
     "in determining under paragraph (4) the annual interest to be paid or incurred by such corporation (or by the issuing and acquired corporations referred to in paragraph (4)(B) or by the affiliated group of which such corporation is a member) the amount of such interest (determined without regard to this paragraph) shall be reduced by an amount which bears the same ratio to the amount of such interest as the amount of the reduction for the taxable year under subparagraph (A) bears to the total indebtedness of such corporation; and",
     "in determining under paragraph (3)(B) the average annual earnings, the amount of the earnings and profits for the 3-year period shall be reduced by the sum of the reductions under subparagraph (B) for such period.",
     "For purposes of this paragraph, the term “lending or finance business” means a business of making loans or purchasing or discounting accounts receivable, notes, or installment obligations.",
     "In applying this section—",
     "The deduction of interest on any obligation shall not be disallowed under subsection (a) before the first taxable year of the issuing corporation as of the last day of which the application of either subparagraph (A) or subparagraph (B) of subsection (b)(4) results in such obligation being corporate acquisition indebtedness.",
     "Except as provided in paragraphs (3), (4), and (5), if an obligation is determined to be corporate acquisition indebtedness as of the last day of any taxable year of the issuing corporation, it shall be corporate acquisition indebtedness for such taxable year and all subsequent taxable years.",
     "If an obligation is determined to be corporate acquisition indebtedness as of the close of a taxable year of the issuing corporation in which clause (i) of subsection (c)(3)(A) applied, but would not be corporate acquisition indebtedness if the determination were made as of the close of the first taxable year of such corporation thereafter in which clause (ii) of subsection (c)(3)(A) could apply, such obligation shall be considered not to be corporate acquisition indebtedness for such later taxable year and all taxable years thereafter.",
     "If an obligation which has been determined to be corporate acquisition indebtedness for any taxable year would not be such indebtedness for each of any 3 consecutive taxable years thereafter if subsection (b)(4) were applied as of the close of each of such 3 years, then such obligation shall not be corporate acquisition indebtedness for all taxable years after such 3 consecutive taxable years.",
     "In the case of obligations issued to provide consideration for the acquisition of stock in another corporation, such obligations shall be corporate acquisition indebtedness for a taxable year only if at some time before the close of such year the issuing corporation owns 5 percent or more of the total combined voting power of all classes of stock entitled to vote of such other corporation.",
     "An acquisition of stock of a corporation of which the issuing corporation is in control (as defined in section 368(c)) in a transaction in which gain or loss is not recognized shall be deemed an acquisition described in paragraph (1) of subsection (b) only if immediately before such transaction (1) the acquired corporation was in existence, and (2) the issuing corporation was not in control (as defined in section 368(c)) of such corporation.",
     "For purposes of this section, the term “corporate acquisition indebtedness” does not include any indebtedness issued to any person to provide consideration for the acquisition of stock in, or assets of, any foreign corporation substantially all of the income of which, for the 3-year period ending with the date of such acquisition or for such part of such period as the foreign corporation was in existence, is from sources without the United States.",
     "In any case in which the issuing corporation is a member of an affiliated group, the application of this section shall be determined, pursuant to regulations prescribed by the Secretary, by treating all of the members of the affiliated group in the aggregate as the issuing corporation, except that the ratio of debt to equity of, projected earnings of, and annual interest to be paid or incurred by any corporation (other than the issuing corporation determined without regard to this subsection) shall be included in the determinations required under subparagraphs (A) and (B) of subsection (b)(4) as of any day only if such corporation is a member of the affiliated group on such day, and, in determining projected earnings of such corporation under subsection (c)(3), there shall be taken into account only the earnings and profits of such corporation for the period during which it was a member of the affiliated group. For purposes of the preceding sentence, the term “affiliated group” has the meaning assigned to such term by section 1504(a), except that all corporations other than the acquired corporation shall be treated as includible corporations (without any exclusion under section 1504(b)) and the acquired corporation shall not be treated as an includible corporation.",
     "For purposes of this section—",
     "Any extension, renewal, or refinancing of an obligation evidencing a preexisting indebtedness shall not be deemed to be the issuance of a new obligation.",
     "Any obligation which is corporate acquisition indebtedness of the issuing corporation is also corporate acquisition indebtedness of any corporation which becomes liable for such obligation as guarantor, endorser, or indemnitor or which assumes liability for such obligation in any transaction.",
     "No inference shall be drawn from any provision in this section that any instrument designated as a bond, debenture, note, or certificate or other evidence of indebtedness by its issuer represents an obligation or indebtedness of such issuer in applying any other provision of this title."]
  -- CA:24438@RTC24438.2000862169
  | .acquiredDebt =>
    ["(a) No deduction shall be allowed for any interest paid or incurred by a taxpayer during the taxable year with respect to its corporate acquisition indebtedness to the extent that such interest exceeds—",
     "(1) Five million dollars ($5,000,000), reduced by",
     "(2) The amount of interest paid or incurred by such corporation during such year on obligations (A) issued after December 31, 1967, to provide consideration for an acquisition described in paragraph (1) of subdivision (b), but (B) which are not corporate acquisition indebtedness.",
     "(b) For purposes of this section, the term “corporate acquisition indebtedness” means any obligation evidenced by a bond, debenture, note, or certificate or other evidence of indebtedness issued after October 9, 1969, by a corporation (hereinafter in this section referred to as “issuing corporation”) if—",
     "(1) Such obligation is issued to provide consideration for the acquisition of—",
     "(A) Stock in another corporation (hereinafter in this section referred to as “acquired corporation”), or",
     "(B) Assets of another corporation (hereinafter in this section referred to as “acquired corporation”) pursuant to a plan under which at least two-thirds (in value) of all the assets (excluding money) used in trades and businesses carried on by such corporation are acquired,",
     "(2) Such obligation is either—",
     "(A) Subordinated to the claims of trade creditors of the issuing corporation generally, or",
     "(B) Expressly subordinated in right of payment to the payment of any substantial amount of unsecured indebtedness, whether outstanding or subsequently issued, of the issuing corporation,",
     "(3) The bond or other evidence of indebtedness is either—",
     "(A) Convertible directly or indirectly into stock of the issuing corporation, or",
     "(B) Part of an investment unit or other arrangement which includes, in addition to such bond or other evidence of indebtedness, an option to acquire, directly or indirectly, stock in the issuing corporation, and",
     "(4) As of a day determined under paragraph (1) of subdivision (c) either—",
     "(A) The ratio of debt to equity (as defined in paragraph (2) of subdivision (c)) of the issuing corporation exceeds 2 to 1, or",
     "(B) The projected earnings (as defined in paragraph (3) of subdivision (c)), do not exceed three times the annual interest to be paid or incurred (determined under paragraph (4) of subdivision (c)).",
     "(c) For purposes of paragraph (4) of subdivision (b)—",
     "(1) Determinations are to be made as of the last day of any taxable year of the issuing corporation in which it issues any obligation to provide consideration for an acquisition described in paragraph (1) of subdivision (b) of stock in, or assets of, the acquired corporation.",
     "(2) The term “ratio of debt to equity” means the ratio which the total indebtedness of the issuing corporation bears to the sum of its money and all its other assets (in an amount equal to their adjusted basis for determining gain) less such total indebtedness.",
     "(3) (A) The term “projected earnings” means the “average annual earnings” (as defined in subparagraph (B)) of—",
     "(i) The issuing corporation only, if cause (ii) does not apply, or",
     "(ii) Both the issuing corporation and the acquired corporation, in any case where the issuing corporation has acquired control (as defined in Section 24564), or has acquired substantially all of the properties of the acquired corporation.",
     "(B) The average annual earnings referred to in subparagraph (A) is, for any corporation, the amount of its earnings and profits for any three-year period ending with the last day of a taxable year of the issuing corporation described in paragraph (1), computed without reduction for—",
     "(i) Interest paid or incurred,",
     "(ii) Depreciation or amortization allowed under this part,",
     "(iii) Liability for tax under this part, and",
     "(iv) Distributions to which Section 301(c)(1) of the Internal Revenue Code, relating to property distributions, applies (other than such distributions from the acquired to the issuing corporation), and reduced to an annual average for such three-year period pursuant to regulations prescribed by the Franchise Tax Board. Such regulations shall include rules for cases where any corporation was not in existence for all of such three-year period or such period includes only a portion of a taxable year of any corporation.",
     "(4) The term “annual interest to be paid or incurred” means—",
     "(A) If subparagraph (B) does not apply, the annual interest to be paid or incurred by the issuing corporation only, determined by reference to its total indebtedness outstanding, or",
     "(B) If projected earnings are determined under clause (ii) of subparagraph (A) of paragraph (3), the annual interest to be paid or incurred by both the issuing corporation and the acquired corporation, determined by reference to their combined total indebtedness outstanding.",
     "(5) With respect to any corporation which is a bank or is primarily engaged in a lending or finance business—",
     "(A) In determining under paragraph (2) the ratio of debt to equity of such corporation (or of the affiliated group of which such corporation is a member), the total indebtedness of such corporation (and the assets of such corporation) shall be reduced by an amount equal to the total indebtedness owed to such corporation which arises out of the banking business of such corporation, or out of the lending or finance business of such corporation, as the case may be;",
     "(B) In determining under paragraph (4) the annual interest to be paid or incurred by such corporation (or by the issuing and acquired corporations referred to in subparagraph (B) of paragraph (4) or by the affiliated group of which such corporation is a member) the amount of such interest (determined without regard to this paragraph) shall be reduced by an amount which bears the same ratio to the amount of such interest as the amount of the reduction for the taxable year under subparagraph (A) bears to the total indebtedness of such corporation; and",
     "(C) In determining under subparagraph (B) of paragraph (3), the average annual earnings, the amount of the earnings and profits for the three-year period shall be reduced by the sum of the reductions under subparagraph (B) for such period.",
     "For purposes of this paragraph, the term “lending or finance business” means a business of making loans or purchasing or discounting accounts receivable, notes, or installment obligations.",
     "(d) In applying this section—",
     "(1) The deduction of interest on any obligation shall not be disallowed under subdivision (a) before the first taxable year of the issuing corporation as of the last day of which the application of either subparagraph (A) or subparagraph (B) of paragraph (4) of subdivision (b) results in such obligation being corporate acquisition indebtedness.",
     "(2) Except as provided in paragraphs (3), (4), and (5), if an obligation is determined to be corporate acquisition indebtedness as of the last day of any taxable year of the issuing corporation, it shall be corporate acquisition indebtedness for such taxable year and all subsequent taxable years.",
     "(3) If an obligation is determined to be corporate acquisition indebtedness as of the close of a taxable year of the issuing corporation in which clause (i) of subparagraph (A) of paragraph (3) of subdivision (c) applied, but would not be corporate acquisition indebtedness if the determination were made as of the close of the first taxable year of such corporation thereafter in which clause (ii) of subparagraph (A) of paragraph (3) of subdivision (c) could apply, such obligation shall be considered not to be corporate acquisition indebtedness for such later taxable year and all taxable years thereafter.",
     "(4) If an obligation which has been determined to be corporate acquisition indebtedness for any taxable year would not be such indebtedness for each of any three consecutive taxable years thereafter if paragraph (4) of subdivision (b) were applied as of the close of each of such three years, then such obligation shall not be corporate acquisition indebtedness for all taxable years after such three consecutive taxable years.",
     "(5) In the case of obligations issued to provide consideration for the acquisition of stock in another corporation, such obligations shall be corporate acquisition indebtedness for a taxable year only if the issuing corporation owns 5 percent or more of the total combined voting power of all classes of stock entitled to vote of such other corporation.",
     "(e) An acquisition of stock of a corporation of which the issuing corporation is in control (as defined in Section 24564) in a transaction in which gain or loss is not recognized shall be deemed an acquisition described in paragraph (1) of subdivision (b) only if immediately before such transaction (1) the acquired corporation was in existence, and (2) the issuing corporation was not in control (as defined in Section 24564) of such corporation.",
     "(f) For purposes of this section, the term “corporate acquisition indebtedness” does not include any indebtedness issued to any person to provide consideration for the acquisition of stock in, or assets of, any foreign corporation substantially all of the income of which, for the three-year period ending with the date of such acquisition or for such part of such period as the foreign corporation was in existence, is from sources without the United States.",
     "(g) In any case in which the issuing corporation is a member of an affiliated group, the application of this section shall be determined, pursuant to regulations prescribed by the Franchise Tax Board, by treating all of the members of the affiliated group in the aggregate as the issuing corporation, except that the ratio of debt to equity of, projected earnings of, and annual interest to be paid or incurred by any corporation (other than the issuing corporation determined without regard to this subdivision) shall be included in the determinations required under subparagraphs (A) and (B) of paragraph (4) of subdivision (b) as of any day only if such corporation is a member of the affiliated group on such day, and, in determining projected earnings of such corporation under paragraph (3) of subdivision (c), there shall be taken into account only the earnings and profits of such corporation for the period during which it was a member of the affiliated group. For purposes of this section, the term “affiliated group” has the meaning assigned to such term by Section 1504 of the Internal Revenue Code except that all corporations other than the acquired corporation shall be treated as includable corporations and the acquired corporation shall not be treated as an includable corporation.",
     "(h) For purposes of this section—",
     "(1) Any extension, renewal, or refinancing of an obligation evidencing a preexisting indebtedness shall not be deemed to be the issuance of a new obligation.",
     "(2) Any obligation which is corporate acquisition indebtedness of the issuing corporation is also corporate acquisition indebtedness of any corporation which becomes liable for such obligation as guarantor, endorser, or indemnitor or which assumes liability for such obligation in any transaction.",
     "(i) No inference shall be drawn from any provision in this section that any instrument designated as a bond, debenture, note, or certificate or other evidence of indebtedness by its issuer represents an obligation or indebtedness of such issuer in applying any other provision of this part.",
     "(j) This section shall apply to the determination of the allowability of the deduction of interest paid or incurred with respect to indebtedness incurred after December 31, 1970."]
end TaxLaw.CompanyGroupLaw
