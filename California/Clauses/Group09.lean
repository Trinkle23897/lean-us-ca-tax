import California.Snapshot
import California.Reading

namespace California.Statute
open Code
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def clause1800 : Clause snapshot :=
  ⟨(121, 9), "RTC25108.2000862216", 2, "(c) ",
   .meaning "Net income (loss) for state purposes" .means "the sum of the net income or loss of that corporation apportionable to this state and the income or loss allocable to this state as nonbusiness income, as provided by Chapter 17 (commencing with Section 25101)", "", by rfl⟩
def clause1801 : Clause snapshot :=
  ⟨(121, 10), "RTC2511.1.19984973", 1, "(1) ",
   .meaning "Credit card" .means "any card, plate, coupon book, or other credit device existing for the purpose of being used from time to time upon presentation to obtain money, property, labor, or services on credit", "", by rfl⟩
def clause1802 : Clause snapshot :=
  ⟨(121, 10), "RTC2511.1.19984973", 2, "(2) ",
   .meaning "Card issuer" .means "any person who issues a credit card and purchases credit card drafts, or the agent for those purposes with respect to a credit card", "", by rfl⟩
def clause1803 : Clause snapshot :=
  ⟨(121, 10), "RTC2511.1.19984973", 3, "(3) ",
   .meaning "Cardholder" .means "any person to whom a credit card is issued or any person who has agreed with the card issuer to pay obligations arising from the issuance of a credit card to another person", "", by rfl⟩
def clause1804 : Clause snapshot :=
  ⟨(121, 10), "RTC2511.1.19984973", 4, "(4) ",
   .meaning "Draft purchaser" .means "any person who purchases credit card drafts", "", by rfl⟩
def clause1805 : Clause snapshot :=
  ⟨(121, 12), "RTC25110.202623645", 24, "(4) ",
   .meaning "The United States" .means "the 50 states of the United States and the District of Columbia", "", by rfl⟩
def clause1806 : Clause snapshot :=
  ⟨(121, 13), "RTC25111.1.2000862219", 0, "(a) For any ",
   .period ⟨false, true, .since, ⟨1994, 1, 1⟩, none⟩, ", consideration for water’s-edge contracts in existence as of that date is no longer provided for by law. Contracts entered into for taxable years beginning prior to January 1, 1994, are rescinded for any periods remaining on those contracts commencing on the first day of the taxpayer’s first taxable year that begins on or after January 1, 1994. Any fiscal year taxpayer whose contract is in effect as of December 31, 1993, shall continue to be bound by that contract until\n\t\t\t\t\t\tthe close of its taxable year after January 1, 1994, and before December 31, 1994.", by rfl⟩
def clause1807 : Clause snapshot :=
  ⟨(121, 14), "RTC25111.20036339", 0, "(a) For ",
   .period ⟨true, true, .before, ⟨2003, 1, 1⟩, none⟩, ", the making of a water’s-edge election as provided for in Section 25110 shall be made by contract with the Franchise Tax Board in the original return for a year and shall be effective only if every taxpayer that is a member of the water’s-edge group and which is subject to tax under this part makes the election. A single taxpayer that is engaged in more than one business activity subject to allocation and\n\t\t\t\t\t\tapportionment as provided in Article 2 (commencing with Section 25120) of Chapter 17 may make a separate election for each business. The form and manner of making the water’s-edge election shall be prescribed by the Franchise Tax Board. Each contract making a water’s-edge election shall be for an initial term of 84 months, except as provided in subdivision (b). Each contract shall provide that on the anniversary date of the contract or any other annual date specified by the contract a year shall be added automatically to the initial term unless notice of nonrenewal is given as provided in subdivision (d). An affiliated corporation that is a member of the water’s-edge group and subsequently becomes subject to tax under this part or is a nonelecting taxpayer that is subsequently proved to be a member of the water’s-edge group pursuant to a Franchise Tax Board audit determination, as evidenced by a notice of deficiency proposed to be assessed or a notice of tax change, shall be deemed to have elected.", by rfl⟩
def clause1808 : Clause snapshot :=
  ⟨(121, 14), "RTC25111.20036339", 8, "(f) To the extent that a taxpayer would have been required to file on a water’s-edge basis in its first ",
   .period ⟨false, true, .since, ⟨2003, 1, 1⟩, none⟩, ", pursuant to a water’s-edge election made in a prior year under this section, the terms of this section no longer apply and that election shall be deemed to have been made under the terms of Section 25113. However, the commencement date of the election made in a prior year under this section shall continue to be treated as the commencement date of the water’s-edge election period for purposes of applying the provisions of Section 25113.", by rfl⟩
def clause1809 : Clause snapshot :=
  ⟨(121, 16), "RTC25113.20202974", 0, "(a) Except as provided in subdivision (f), for ",
   .period ⟨true, true, .since, ⟨2003, 1, 1⟩, none⟩, ", the election provided for in Section 25110 shall be made on an original, timely filed return for the year of the election. The election will be considered valid if both of the following conditions are satisfied:", by rfl⟩
def clause1810 : Clause snapshot :=
  ⟨(121, 16), "RTC25113.20202974", 10, "(5) If a unitary corporation not incorporated in the United\n\t\t\t\t\t\tStates that is not itself subject to taxation under this part in the year for which the valid water’s-edge election is made, but subsequently becomes subject to taxation under this part solely due to subdivision (b) of Section 23101 in a ",
   .period ⟨false, true, .since, ⟨2021, 1, 1⟩, none⟩, ", that corporation shall be deemed to have elected with the other members of the unitary combined reporting group.", by rfl⟩
def clause1811 : Clause snapshot :=
  ⟨(121, 16), "RTC25113.20202974", 40, "(f) To the extent that a taxpayer would have been required to file on a water’s-edge basis in its first ",
   .period ⟨false, true, .since, ⟨2003, 1, 1⟩, none⟩, ", pursuant to a water’s-edge election made in a prior year under Section 25111, the terms of Section 25111 may not apply and the election shall be deemed to have been made under the terms of this section. However, the commencement date of the election made in a prior year under Section 25111 shall continue to be treated as the commencement date of the water’s-edge\n\t\t\t\t\t\telection period for purposes of applying this section.", by rfl⟩
def clause1812 : Clause snapshot :=
  ⟨(121, 20), "RTC25120.20091710", 1, "(a) ",
   .meaning "Business income" .means "income arising from transactions and activity in the regular course of the taxpayer’s trade or business and includes income from tangible and intangible property if the acquisition, management, and disposition of the property constitute integral parts of the taxpayer’s regular trade or business operations", "", by rfl⟩
def clause1813 : Clause snapshot :=
  ⟨(121, 20), "RTC25120.20091710", 2, "(b) ",
   .meaning "Commercial domicile" .means "the principal place from which the trade or business of the taxpayer is directed or managed", "", by rfl⟩
def clause1814 : Clause snapshot :=
  ⟨(121, 20), "RTC25120.20091710", 3, "(c) ",
   .meaning "Compensation" .means "wages, salaries, commissions and any other form of remuneration paid to employees for personal services", "", by rfl⟩
def clause1815 : Clause snapshot :=
  ⟨(121, 20), "RTC25120.20091710", 4, "(d) ",
   .meaning "Nonbusiness income" .means "all income other than business income", "", by rfl⟩
def clause1816 : Clause snapshot :=
  ⟨(121, 20), "RTC25120.20091710", 5, "(e) For ",
   .period ⟨true, true, .before, ⟨2011, 1, 1⟩, none⟩, ", “sales” means all gross receipts of the taxpayer not allocated under Sections 25123 to 25127, inclusive.", by rfl⟩
def clause1817 : Clause snapshot :=
  ⟨(121, 20), "RTC25120.20091710", 6, "(f) For ",
   .period ⟨true, true, .since, ⟨2011, 1, 1⟩, none⟩, ":", by rfl⟩
def clause1818 : Clause snapshot :=
  ⟨(121, 20), "RTC25120.20091710", 7, "(1) ",
   .meaning "Sales" .means "all gross receipts of the taxpayer not allocated under Sections 25123\n\t\t\t\t\t\tto 25127, inclusive", "", by rfl⟩
def clause1819 : Clause snapshot :=
  ⟨(121, 20), "RTC25120.20091710", 22, "(4) The changes to this section by the act adding this sentence pertaining to ",
   .period ⟨true, true, .before, ⟨2011, 1, 1⟩, none⟩, ", constitute clarifying, nonsubstantive changes.", by rfl⟩
def clause1820 : Clause snapshot :=
  ⟨(121, 20), "RTC25120.20091710", 23, "(g) ",
   .meaning "State" .means "any state of the United States, the District of Columbia, the Commonwealth of Puerto Rico, any territory or possession of the United States, and any foreign country or political subdivision thereof", "", by rfl⟩
def clause1821 : Clause snapshot :=
  ⟨(122, 4), "RTC25128.20251722", 0, "(a) Notwithstanding Section 38006, for ",
   .period ⟨true, true, .before, ⟨2013, 1, 1⟩, none⟩, ", all business income shall be apportioned to this state by multiplying the business income by a fraction, the numerator of which is the property factor plus the payroll factor plus twice the sales factor, and the denominator of which is four, except as provided in subdivision (b) or (c).", by rfl⟩
def clause1822 : Clause snapshot :=
  ⟨(122, 4), "RTC25128.20251722", 3, "(1) For ",
   .period ⟨true, true, .before, ⟨2025, 1, 1⟩, none⟩, ":", by rfl⟩
def clause1823 : Clause snapshot :=
  ⟨(122, 4), "RTC25128.20251722", 8, "(2) For ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ":", by rfl⟩
def clause1824 : Clause snapshot :=
  ⟨(122, 4), "RTC25128.20251722", 12, "(1) ",
   .meaning "Gross business receipts" .means "gross receipts described in subdivision (e) or (f) of Section 25120, other than gross receipts from sales or other transactions within an apportioning trade or business between members of a group of corporations whose income and apportionment factors are required to be included in a combined report under Section 25101, limited, if applicable, by Section 25110, whether or not the receipts are excluded from the sales factor by operation of Section 25137", "", by rfl⟩
def clause1825 : Clause snapshot :=
  ⟨(122, 4), "RTC25128.20251722", 14, "(3) ",
   .meaning "Extractive business activity" .means "activities relating to the production, refining, or processing of oil, natural gas, or mineral ore", "", by rfl⟩
def clause1826 : Clause snapshot :=
  ⟨(122, 4), "RTC25128.20251722", 15, "(4) ",
   .meaning "Savings and loan activity" .means "any activities performed by savings and loan associations or savings banks that have been chartered by federal or state law", "", by rfl⟩
def clause1827 : Clause snapshot :=
  ⟨(122, 4), "RTC25128.20251722", 16, "(5) ",
   .meaning "Banking or financial business activity" .means "activities attributable to dealings in money or moneyed capital in substantial competition with the business of national banks", "", by rfl⟩
def clause1828 : Clause snapshot :=
  ⟨(122, 4), "RTC25128.20251722", 17, "(6) ",
   .meaning "Apportioning trade or business" .means "a distinct trade or business whose business income is required to be apportioned under Sections 25101 and 25120, limited, if applicable, by Section 25110, using the same denominator for each of the applicable payroll, property, and sales factors", "", by rfl⟩
def clause1829 : Clause snapshot :=
  ⟨(122, 5), "RTC25128.7.20126", 0, "Notwithstanding Section 38006, for ",
   .period ⟨true, true, .since, ⟨2013, 1, 1⟩, none⟩, ", all business income of an apportioning trade or business, other than an apportioning trade or business described in subdivision (b) of Section 25128, shall be apportioned to this state by multiplying the business income by the sales factor.", by rfl⟩
def clause1830 : Clause snapshot :=
  ⟨(122, 14), "RTC25135.20091712", 3, "(b) For ",
   .period ⟨true, true, .since, ⟨2011, 1, 1⟩, none⟩, ", for purposes of determining whether sales are in this state and included in the numerator of the sales factor, all sales of the combined reporting group properly assigned to this state under this section shall be included in the sales factor numerator for this state regardless of whether the member of the combined reporting group making the sale is subject to the taxes imposed under Chapter 2 (commencing with Section 23101) or Chapter 3 (commencing with Section 23501) of this part. All sales not assigned to this state pursuant to subdivision (a) shall not be included in the sales factor numerator for this state if a member of the combined reporting group of the taxpayer is taxable in the state of the purchaser.", by rfl⟩
def clause1831 : Clause snapshot :=
  ⟨(122, 15), "RTC25136.1.20129", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2013, 1, 1⟩, none⟩, ", a qualified taxpayer that apportions its business income under Section 25128.7 shall apply the following provisions:", by rfl⟩
def clause1832 : Clause snapshot :=
  ⟨(122, 15), "RTC25136.1.20129", 12, "(4) ",
   .meaning "Gross business receipts" .means "gross receipts as defined in paragraph (2)\n\t\t\t\t\t\tof subdivision (f) of Section 25120 (other than gross receipts from sales or other transactions between or among members of a combined reporting group, limited, if applicable, by Section 25110)", "", by rfl⟩
def clause1833 : Clause snapshot :=
  ⟨(122, 15), "RTC25136.1.20129", 13, "(5) ",
   .meaning "Minimum investment requirement" .means "qualified expenditures of not less than two hundred fifty million dollars ($250,000,000) by a combined reporting group during the calendar year that includes the beginning of the taxable year", "", by rfl⟩
def clause1834 : Clause snapshot :=
  ⟨(122, 15), "RTC25136.1.20129", 14, "(6) ",
   .meaning "Qualified expenditures" .means "any combination of expenditures attributable to this state for tangible property, payroll, services, franchise fees, or any intangible property distribution or other rights, paid or incurred by or on behalf of a member of a combined reporting group", "", by rfl⟩
def clause1835 : Clause snapshot :=
  ⟨(122, 15), "RTC25136.1.20129", 19, "(7) ",
   .meaning "Qualified partnership" .means "a partnership if the partnership’s income and apportionment factors are included in the income and apportionment factors of a member of the combined reporting\n\t\t\t\t\t\tgroup, but only to the extent of the member’s interest in the partnership", "", by rfl⟩
def clause1836 : Clause snapshot :=
  ⟨(122, 16), "RTC25136.20128", 0, "(a) Notwithstanding Section 38006, for ",
   .period ⟨true, true, .since, ⟨2013, 1, 1⟩, none⟩, ", sales, other than sales of tangible personal property, are in this state if:", by rfl⟩
def clause1837 : Clause snapshot :=
  ⟨(122, 22), "RTC25141.2000862226", 1, "(1) ",
   .meaning "Entity" .means "an individual, corporation, association, partnership, limited liability company, estate, trust, or any combination thereof", "", by rfl⟩
def clause1838 : Clause snapshot :=
  ⟨(122, 22), "RTC25141.2000862226", 2, "(2) ",
   .meaning "Person" .means "an individual or corporation", "", by rfl⟩
def clause1839 : Clause snapshot :=
  ⟨(123, 8), "RTC254.6.20183757", 9, "(2) The claimant may file an\n\t\t\t\t  appeal of the board staff’s finding of ineligibility with the board within 60 days of the date of mailing of the notice of ineligibility. ",
   .procedure .writing "The appeal of the board staff’s finding shall be in writing and shall state the specific grounds upon which the appeal is founded.", "", by rfl⟩
def clause1840 : Clause snapshot :=
  ⟨(123, 8), "RTC254.6.20183757", 13, "(3) The organization may file an appeal of the board staff’s revocation with the board within 60 days of the date of mailing of the notice revocation. ",
   .procedure .writing "The appeal of the revocation shall be in writing and shall state the specific grounds upon which the appeal is founded.", "", by rfl⟩
def clause1841 : Clause snapshot :=
  ⟨(125, 7), "RTC2611.6.20183914", 17, "(l) ",
   .window "This section" .startsOn ⟨2020, 1, 1⟩, "", by rfl⟩
def clause1842 : Clause snapshot :=
  ⟨(131, 1), "RTC30003.19591040", 0, "",
   .meaning "Cigarette" .means "any roll for smoking, made wholly or in part of tobacco, irrespective of size or shape and irrespective of whether the tobacco is flavored, adulterated or mixed with any other ingredient, where such roll has a wrapper or cover made of paper or any other material, except where such wrapper is wholly or in the greater part made of tobacco and such roll weighs over three pounds per thousand", "", by rfl⟩
def clause1843 : Clause snapshot :=
  ⟨(131, 2), "RTC30005.19591040", 0, "",
   .meaning "Untaxed cigarette" .means "any cigarette which has not yet been distributed in such manner as to result in a tax liability under this part", "", by rfl⟩
def clause1844 : Clause snapshot :=
  ⟨(131, 4), "RTC30006.19591040", 0, "",
   .meaning "Sale" .includes "any transfer of title or possession for a consideration, exchange or barter, in any manner or by any means whatever", "", by rfl⟩
def clause1845 : Clause snapshot :=
  ⟨(131, 6), "RTC30009.19984204", 0, "",
   .meaning "Use or consumption" .includes "the exercise of any right or power over cigarettes or tobacco products incident to the ownership thereof, other than the sale of the cigarettes or tobacco products or the keeping or retention thereof by a licensed distributor for the purpose of sale", "", by rfl⟩
def clause1846 : Clause snapshot :=
  ⟨(131, 7), "RTC30010.1994120070", 0, "",
   .meaning "Person" .includes "any individual, firm, partnership, joint venture, limited liability company, association, social club, fraternal organization, corporation, estate, trust, business trust, receiver, trustee, syndicate, this state, any county, city and county, municipality, district, or other political subdivision of the state, or any other group or combination acting as a unit", "", by rfl⟩
def clause1847 : Clause snapshot :=
  ⟨(131, 9), "RTC30012.19896346", 0, "",
   .meaning "Dealer" .includes "every person, other than one holding a distributor’s or wholesaler’s license, who engages in this state in the sale of cigarettes or tobacco products", "", by rfl⟩
def clause1848 : Clause snapshot :=
  ⟨(131, 14), "RTC30017.19896347", 0, "",
   .meaning "Wholesale cost" .means "the cost of tobacco products to the distributor prior to any discounts or trade allowances", "", by rfl⟩
def clause1849 : Clause snapshot :=
  ⟨(131, 15), "RTC30018.2002112454", 0, "(a) ",
   .meaning "Stamps and meter impressions" .means "the indicia of payment of tax, as required by Section 30161, and include, but are not limited to, stamps, meter impressions, or any other indicia developed using current technology", "", by rfl⟩
def clause1850 : Clause snapshot :=
  ⟨(131, 16), "RTC30019.200650114", 0, "",
   .meaning "Importer" .means "any purchaser for resale in the United States of cigarettes or tobacco products manufactured outside of the United States for the purpose of making a first sale or distribution within the United States", "", by rfl⟩
def clause1851 : Clause snapshot :=
  ⟨(132, 0), "RTC30101.7.20254625", 8, "(4) ",
   .meaning "Delivery seller" .means "a person who makes a delivery sale", "", by rfl⟩
def clause1852 : Clause snapshot :=
  ⟨(132, 0), "RTC30101.7.20254625", 11, "(7) ",
   .meaning "Interstate commerce" .means "commerce between a state and any place outside the state, commerce between a state and Indian country in the state, or commerce between points in the same state but through a place outside of the state or through any Indian country", "", by rfl⟩
def clause1853 : Clause snapshot :=
  ⟨(132, 14), "RTC30121.20163.1", 4, "(d) ",
   .meaning "Fund" .means "the Cigarette and Tobacco Products Surtax Fund created by Section 30122", "", by rfl⟩
def clause1854 : Clause snapshot :=
  ⟨(132, 17), "RTC30124.19951944", 9, "(d) ",
   .window "This section" .starts ⟨1996, 7, 1⟩, "", by rfl⟩
def clause1855 : Clause snapshot :=
  ⟨(134, 8), "RTC30162.20028812", 5, "(c) ",
   .window "This section" .startsOn ⟨2005, 1, 1⟩, "", by rfl⟩
def clause1856 : Clause snapshot :=
  ⟨(134, 11), "RTC30165.1.20224546", 1, "(1) ",
   .meaning "Department" .means "the California Department of Tax and Fee Administration", "", by rfl⟩
def clause1857 : Clause snapshot :=
  ⟨(134, 11), "RTC30165.1.20224546", 3, "(3) ",
   .meaning "Brand style" .means "any particular combination of trademark and modifiers within a brand family", "", by rfl⟩
def clause1858 : Clause snapshot :=
  ⟨(134, 11), "RTC30165.1.20224546", 5, "(5) ",
   .meaning "Directory" .means "the California Tobacco Directory developed by the Attorney General and published on its internet website pursuant to subdivision (c)", "", by rfl⟩
def clause1859 : Clause snapshot :=
  ⟨(134, 11), "RTC30165.1.20224546", 7, "(7) ",
   .meaning "MSA" .means "the Master Settlement Agreement, as defined in subdivision (e) of Section 104556 of the Health and Safety Code", "", by rfl⟩
def clause1860 : Clause snapshot :=
  ⟨(134, 11), "RTC30165.1.20224546", 8, "(8) ",
   .meaning "Nonparticipating manufacturer" .means "any tobacco product manufacturer that is not a participating manufacturer", "", by rfl⟩
def clause1861 : Clause snapshot :=
  ⟨(135, 18), "RTC30185.5.202247429", 1, "(b) ",
   .procedure .exemptRequest "If the department makes an extension pursuant to subdivision (a), any person in an area identified in a state of emergency proclamation shall not be required to file a request for the extension.", "", by rfl⟩
def clause1862 : Clause snapshot :=
  ⟨(135, 22), "RTC30190.200551910", 2, "(c) Any person remitting amounts due pursuant to subdivision (a) or (b) shall perform electronic funds transfer in compliance with the due dates set forth in Article 1 (commencing with Section 30181). Payment is deemed complete on the date the electronic funds transfer is initiated, if settlement to the state’s demand account occurs on or before the banking day following the date the transfer is initiated. ",
   .procedure .lateSettlement "If settlement to the state’s demand account does not occur on or before the banking day following the date the transfer is initiated, payment is deemed to occur on the date settlement occurs.", "", by rfl⟩
def clause1863 : Clause snapshot :=
  ⟨(136, 0), "RTC30192.200092316", 1, "(b) ",
   .meaning "Automated clearinghouse" .means "any federal reserve bank, or an organization established in agreement with the National Automated Clearing House Association, that operates as a clearinghouse for transmitting or receiving entries between banks or bank accounts and which authorizes an electronic transfer of funds between these banks or bank accounts", "", by rfl⟩
def clause1864 : Clause snapshot :=
  ⟨(136, 5), "RTC30204.19591040", 0, "",
   .procedure .negligence "If any part of the deficiency for which a deficiency determination is made is due to negligence or intentional disregard of this part or the rules and regulations adopted under this part, a penalty of 10 percent of the amount of the determination shall be added thereto.", "", by rfl⟩
def clause1865 : Clause snapshot :=
  ⟨(136, 6), "RTC30205.19591040", 0, "",
   .procedure .fraud "If any part of the deficiency for which a deficiency determination is made is due to fraud or an intent to evade this part or the rules and regulations adopted under this part, a penalty of 25 percent of the amount of the determination shall be added thereto.", "", by rfl⟩
def clause1866 : Clause snapshot :=
  ⟨(137, 4), "RTC30261.5.1967881", 0, "",
   .procedure .writing "Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded.", " The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision upon the petition for redetermination.", by rfl⟩
def clause1867 : Clause snapshot :=
  ⟨(137, 4), "RTC30261.5.1967881", 0, "Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded. ",
   .procedure .amendment "The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision upon the petition for redetermination.", "", by rfl⟩
def clause1868 : Clause snapshot :=
  ⟨(137, 5), "RTC30262.19591040", 0, "",
   .procedure .hearing "If a petition for redetermination is filed within the 30-day period, the board shall reconsider the determination and, if the person has so requested in his petition, shall grant him an oral hearing and shall give him at least 10 days’ notice of the time and place of the hearing.", " The board may continue the hearing from time to time as may be necessary.", by rfl⟩
def clause1869 : Clause snapshot :=
  ⟨(137, 6), "RTC30263.202449941", 0, "",
   .procedure .finality "The order or decision of the department upon a petition for redetermination becomes final 30 days after serving of notice thereof.", "", by rfl⟩
def clause1870 : Clause snapshot :=
  ⟨(137, 11), "RTC30281.5.202143226", 5, "(c) ",
   .procedure .businessDay "For purposes of this section, “business day” means any day other than a Saturday, Sunday, or any day designated as a state holiday.", "", by rfl⟩
def clause1871 : Clause snapshot :=
  ⟨(137, 12), "RTC30282.202247430", 3, "(2) ",
   .procedure .emergencyWindow "The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.", "", by rfl⟩
def clause1872 : Clause snapshot :=
  ⟨(137, 13), "RTC30283.202247431", 3, "(2) ",
   .procedure .emergencyWindow "The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.", "", by rfl⟩
def clause1873 : Clause snapshot :=
  ⟨(138, 20), "RTC30362.1.2000105227", 2, "(2) ",
   .procedure .activeAgent "A person shall not be treated as financially disabled during any period that the person’s spouse or any other person is authorized to act on behalf of the person in financial matters.", "", by rfl⟩
def clause1874 : Clause snapshot :=
  ⟨(138, 23), "RTC30363.19591040", 0, "",
   .procedure .writing "Every claim for refund or credit shall be in writing and shall state the specific grounds upon which it is founded.", "", by rfl⟩
def clause1875 : Clause snapshot :=
  ⟨(139, 0), "RTC30364.19591040", 0, "",
   .procedure .waiver "Failure to file a claim within the time prescribed in this article constitutes a waiver of all demands against the State on account of the overpayment.", "", by rfl⟩
def clause1876 : Clause snapshot :=
  ⟨(139, 3), "RTC30367.19984206", 0, "(a) ",
   .procedure .overpayment "If the board determines that any overpayment has been made intentionally or by reason of carelessness, it shall not allow any interest thereon.", "", by rfl⟩
def clause1877 : Clause snapshot :=
  ⟨(139, 9), "RTC30402.19591040", 0, "",
   .procedure .claimRequired "No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally determined or collected unless a claim for refund or credit has been duly filed.", "", by rfl⟩
def clause1878 : Clause snapshot :=
  ⟨(139, 11), "RTC30404.19591040", 0, "",
   .procedure .noAction "If the board fails to mail notice of its action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the board of its action on the claim, consider the claim disallowed and bring an action against the board on the grounds set forth in the claim for the recovery of the whole or any part of the amount claimed as an overpayment.", "", by rfl⟩
def clause1879 : Clause snapshot :=
  ⟨(139, 15), "RTC30421.202247434", 0, "If any amount has been illegally determined, the department shall set forth that fact in its records, certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made, and authorize the cancellation of the amount upon the records of the department. ",
   .procedure .publicAfter "Any determination by the department pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination.", "", by rfl⟩
def clause1880 : Clause snapshot :=
  ⟨(140, 20), "RTC30457.4.201410515", 0, "",
   .procedure .managedInterest "Upon completion of the managed audit and verification by the board, interest on any unpaid liability shall be computed at one-half the rate that would otherwise be imposed for liabilities covered by the audit period.", " Payment of the liabilities and interest shall be made within the time period specified by the board. If the requirements for the managed audit are not satisfied, the board may proceed to examine the records of the taxpayer in a manner to be determined by the board\n\t\t\t\t\t\tunder law.", by rfl⟩
def clause1881 : Clause snapshot :=
  ⟨(141, 6), "RTC30458.9.2000105229", 8, "(d) ",
   .procedure .awardBefore "Any proposed award by the board pursuant to subdivision (a) shall be available as a public record for at least 10 days prior to the effective date of the award.", "", by rfl⟩
def clause1882 : Clause snapshot :=
  ⟨(141, 8), "RTC30459.15.202247435", 44, "(q) ",
   .window "This section" .ends ⟨2028, 1, 1⟩, "", by rfl⟩
def clause1883 : Clause snapshot :=
  ⟨(141, 9), "RTC30459.15.202247436", 34, "(n) ",
   .window "This section" .startsOn ⟨2028, 1, 1⟩, "", by rfl⟩
def clause1884 : Clause snapshot :=
  ⟨(141, 10), "RTC30459.19924386", 5, "(1) ",
   .meaning "Investigation" .means "any oral or written inquiry directed to any person, organization, or governmental agency", "", by rfl⟩
def clause1885 : Clause snapshot :=
  ⟨(141, 10), "RTC30459.19924386", 6, "(2) ",
   .meaning "Surveillance" .means "the monitoring of persons, places, or events by means of electronic interception, overt or covert observations, or photography, and the use of\n\t\t\t\t\t\tinformants", "", by rfl⟩
def clause1886 : Clause snapshot :=
  ⟨(141, 14), "RTC30459.4.20132533", 3, "(b) Claims pursuant to this section shall be filed within 90 days from the date the bank and third-party charges were incurred by the taxpayer. ",
   .procedure .response "Within 30 days from the date the claim is received, the board shall respond to the claim.", " If the board denies the claim, the taxpayer shall be notified in writing of the reason or reasons for the denial of the claim.", by rfl⟩
def clause1887 : Clause snapshot :=
  ⟨(142, 17), "RTC31001.20214893", 1, "(a) ",
   .meaning "California Electronic Cigarette Excise Tax" .means "the tax imposed by Section 31002", "", by rfl⟩
def clause1888 : Clause snapshot :=
  ⟨(142, 17), "RTC31001.20214893", 2, "(b) ",
   .meaning "Department" .means "the California Department of Tax and Fee Administration", "", by rfl⟩
def clause1889 : Clause snapshot :=
  ⟨(142, 17), "RTC31001.20214893", 7, "(2) ",
   .meaning "Electronic cigarette" .excludes "a product that has been approved by the United States Food and Drug Administration for sale as a tobacco cessation product or for other therapeutic purposes if that product is marketed and sold solely for that approved use", "", by rfl⟩
def clause1890 : Clause snapshot :=
  ⟨(142, 17), "RTC31001.20214893", 8, "(d) ",
   .meaning "In this state" .means "within the exterior limits of California and includes all territory within these limits owned by or ceded to the United States of America", "", by rfl⟩
def clause1891 : Clause snapshot :=
  ⟨(142, 17), "RTC31001.20214893", 10, "(f) ",
   .meaning "Purchaser" .means "a person who purchases electronic cigarettes in a retail sale", "", by rfl⟩
def clause1892 : Clause snapshot :=
  ⟨(143, 8), "RTC31202.20175052", 1, "(a) ",
   .meaning "Heavy equipment property" .means "rental property of a qualified heavy equipment renter", "", by rfl⟩
def clause1893 : Clause snapshot :=
  ⟨(143, 14), "RTC32005.19551842", 0, "",
   .meaning "Taxpayer," .means "a person liable for the payment of a tax pursuant to this part", "", by rfl⟩
def clause1894 : Clause snapshot :=
  ⟨(145, 16), "RTC32252.5.202143229", 5, "(c) ",
   .procedure .businessDay "For purposes of this section, “business day” means any day other than a Saturday, Sunday, or any day designated as a state holiday.", "", by rfl⟩
def clause1895 : Clause snapshot :=
  ⟨(145, 18), "RTC32253.5.20222991", 1, "(b) ",
   .procedure .exemptRequest "If the board makes an extension pursuant to subdivision (a), any person in an area identified in a state of emergency proclamation shall not be required to file a request for the extension.", "", by rfl⟩
def clause1896 : Clause snapshot :=
  ⟨(146, 0), "RTC32260.200551912", 2, "(c) Any person remitting amounts due pursuant to subdivision (a) or (b) shall perform electronic funds transfer in compliance with the due dates set forth in Article 1 (commencing with Section 32251). Payment is deemed complete on the date the electronic funds transfer is initiated if settlement to the state’s demand account occurs on or before the banking day following the date the transfer is initiated. ",
   .procedure .lateSettlement "If settlement to the state’s demand account does not occur on or before the banking day following the date the transfer is initiated, payment is deemed to occur on the date settlement occurs.", "", by rfl⟩
def clause1897 : Clause snapshot :=
  ⟨(146, 2), "RTC32262.200092325", 1, "(b) ",
   .meaning "Automated clearinghouse" .means "any federal reserve bank, or an organization established in agreement with the National Automated Clearing House Association, that operates as a clearinghouse for transmitting or receiving entries between banks or bank accounts and which authorizes an electronic transfer of funds between these banks or bank accounts", "", by rfl⟩
def clause1898 : Clause snapshot :=
  ⟨(146, 4), "RTC32271.202449945", 1, "(b) ",
   .procedure .negligence "If any part of the deficiency for which a determination of an additional amount due is made is found to have been occasioned by negligence or intentional disregard of this part or authorized rules, a penalty of 10 percent of the amount of the determination shall be added, plus interest as above provided.", "", by rfl⟩
def clause1899 : Clause snapshot :=
  ⟨(146, 4), "RTC32271.202449945", 2, "(c) ",
   .procedure .fraud "If any part of the deficiency for which a determination of an additional amount due is made is found to be occasioned by fraud or an intent to evade this part or authorized rules, a penalty of 25 percent of the amount of the determination shall be added, plus interest as above provided.", "", by rfl⟩
def clause1900 : Clause snapshot :=
  ⟨(146, 8), "RTC32291.202449949", 0, "If any taxpayer fails to make a return required by this part, the board shall make an estimate, based upon any information available to it, for the period or periods with respect to which the taxpayer failed to make a return of all alcoholic beverages sold in this state by them. Upon the basis of this estimate the board shall compute and determine the amount required to be paid to the state, adding to the sum thus fixed a penalty equal to 10 percent thereof. One or more determinations may be made of the amount of tax due for one or for more than one period. The amount of tax so determined shall bear interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the 15th day of the month following the close of the period for which the amount of the tax, or any\n\t\t\t\t  portion thereof, should have been returned until the date of payment. In making a determination the board may offset overpayments for a period or periods against underpayments for another period or periods and against interest and penalties on the underpayments. ",
   .procedure .negligence "If any part of the deficiency for which a determination is made is due to negligence or intentional disregard of this part or authorized rules, an additional penalty of 10 percent of the amount of the determination shall be added.", " If the neglect or refusal of a taxpayer to file a return as required by this part was due to fraud or an intent to evade the tax, there shall be added to the tax a penalty equal to 25 percent thereof in addition to the 10 percent penalty. The board shall give to the taxpayer written notice of the estimate and determination, the notice to be served in the same manner as prescribed for service of notice by Section 32271.", by rfl⟩
def clause1901 : Clause snapshot :=
  ⟨(146, 11), "RTC32301.5.1967881", 0, "",
   .procedure .writing "Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded.", " The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision upon the petition for redetermination.", by rfl⟩
def clause1902 : Clause snapshot :=
  ⟨(146, 11), "RTC32301.5.1967881", 0, "Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded. ",
   .procedure .amendment "The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision upon the petition for redetermination.", "", by rfl⟩
def clause1903 : Clause snapshot :=
  ⟨(146, 12), "RTC32302.1967881", 0, "",
   .procedure .hearing "If a petition for redetermination is filed within the 30-day period, the board shall reconsider the amount determined to be due, and if the person has so requested in his petition, shall grant him an oral hearing and shall give him 10 days’ notice of the time and place of the hearing.", " The board may continue the hearing from time to time as may be necessary.", by rfl⟩
def clause1904 : Clause snapshot :=
  ⟨(146, 14), "RTC32304.1967881", 0, "",
   .procedure .finality "The order or decision of the board upon a petition for redetermination shall become final 30 days after service upon the petitioner of notice thereof.", "", by rfl⟩
def clause1905 : Clause snapshot :=
  ⟨(148, 0), "RTC32402.1.2000105235", 2, "(2) ",
   .procedure .activeAgent "A person shall not be treated as financially disabled during any period that the person’s spouse or any other person is authorized to act on behalf of the person in financial matters.", "", by rfl⟩
def clause1906 : Clause snapshot :=
  ⟨(148, 2), "RTC32402.2002664209", 2, "(c) ",
   .procedure .writing "Every claim for refund or credit shall be in writing and shall state the specific grounds upon which the claim is founded.", "", by rfl⟩
def clause1907 : Clause snapshot :=
  ⟨(148, 4), "RTC32403.19551842", 0, "",
   .procedure .waiver "Failure to file a claim within the time prescribed in this article constitutes a waiver of all demands against the State on account of the overpayment.", "", by rfl⟩
def clause1908 : Clause snapshot :=
  ⟨(148, 7), "RTC32406.19984207", 0, "(a) ",
   .procedure .overpayment "If the board determines that any overpayment has been made intentionally or by reason of carelessness, it shall not allow any interest thereon.", "", by rfl⟩
def clause1909 : Clause snapshot :=
  ⟨(148, 10), "RTC32412.19551842", 0, "",
   .procedure .claimRequired "No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally assessed or collected unless a claim for refund or credit has been duly filed.", "", by rfl⟩
def clause1910 : Clause snapshot :=
  ⟨(148, 12), "RTC32414.19551842", 0, "",
   .procedure .noAction "If the board fails to mail notice of action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the board, consider the claim disallowed and bring an action against the board on the grounds set forth in the claim for the recovery of the whole or any part of the amount claimed as an overpayment.", "", by rfl⟩
def clause1911 : Clause snapshot :=
  ⟨(148, 13), "RTC32415.19551842", 0, "",
   .procedure .waiver "Failure to bring suit or action within the time specified in this article constitutes a waiver of all demands against the State on account of any alleged overpayments.", "", by rfl⟩
def clause1912 : Clause snapshot :=
  ⟨(148, 21), "RTC32440.202351110", 0, "If any amount has been illegally determined, either by the person filing the return or by the board, the board shall certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made, and shall authorize the cancellation of the amount upon the records of the board. ",
   .procedure .publicAfter "Any cancellation by the board pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination.", "", by rfl⟩
def clause1913 : Clause snapshot :=
  ⟨(149, 13), "RTC32458.4.201410520", 0, "",
   .procedure .managedInterest "Upon completion of the managed audit and verification by the board, interest on any unpaid liability shall be computed at one-half the rate that would otherwise be imposed for liabilities covered by the audit period.", " Payment of the liabilities and interest shall be made within the time period specified by the board. If the requirements for the managed audit are not satisfied, the board may proceed to examine the records of the taxpayer in a manner to be determined by the board\n\t\t\t\t\t\tunder law.", by rfl⟩
def clause1914 : Clause snapshot :=
  ⟨(149, 23), "RTC32469.2000105237", 8, "(d) ",
   .procedure .awardBefore "Any proposed award by the board pursuant to subdivision (a) shall be available as a public record for at least 10 days prior to the effective date of the award.", "", by rfl⟩
def clause1915 : Clause snapshot :=
  ⟨(150, 0), "RTC32470.19924388", 5, "(1) ",
   .meaning "Investigation" .means "any oral or written inquiry directed to any person, organization, or governmental agency", "", by rfl⟩
def clause1916 : Clause snapshot :=
  ⟨(150, 0), "RTC32470.19924388", 6, "(2) ",
   .meaning "Surveillance" .means "the monitoring of persons, places, or events by means of electronic interception, overt or covert observations, or photography, and the use of informants", "", by rfl⟩
def clause1917 : Clause snapshot :=
  ⟨(150, 2), "RTC32471.5.202247438", 2, "(1) ",
   .meaning "Board" .means "the State Board of Equalization or its delegates", "", by rfl⟩
def clause1918 : Clause snapshot :=
  ⟨(150, 2), "RTC32471.5.202247438", 3, "(2) ",
   .meaning "Delegates" .includes "the California Department of Tax and Fee Administration", "", by rfl⟩
def clause1919 : Clause snapshot :=
  ⟨(150, 2), "RTC32471.5.202247438", 4, "(3) ",
   .meaning "A final tax liability" .means "any final tax liability arising under Part 14 (commencing with Section 32001), or related interest, additions to tax, penalties, or other amounts assessed under this part", "", by rfl⟩
def clause1920 : Clause snapshot :=
  ⟨(150, 2), "RTC32471.5.202247438", 41, "(r) ",
   .window "This section" .ends ⟨2028, 1, 1⟩, "", by rfl⟩
def clause1921 : Clause snapshot :=
  ⟨(150, 3), "RTC32471.5.202247439", 2, "(1) ",
   .meaning "Board" .means "the State Board of Equalization or its delegates", "", by rfl⟩
def clause1922 : Clause snapshot :=
  ⟨(150, 3), "RTC32471.5.202247439", 3, "(2) ",
   .meaning "Delegates" .includes "the California Department of Tax and Fee Administration", "", by rfl⟩
def clause1923 : Clause snapshot :=
  ⟨(150, 3), "RTC32471.5.202247439", 4, "(3) ",
   .meaning "A final tax liability" .means "any final tax liability arising under Part 14 (commencing with Section 32001), or related interest, additions to tax, penalties, or other amounts assessed under this part", "", by rfl⟩
def clause1924 : Clause snapshot :=
  ⟨(150, 3), "RTC32471.5.202247439", 32, "(n) ",
   .window "This section" .startsOn ⟨2028, 1, 1⟩, "", by rfl⟩
def clause1925 : Clause snapshot :=
  ⟨(150, 7), "RTC32474.20132534", 3, "(b) Claims pursuant to this section shall be filed within 90 days from the date the bank and third-party charges were incurred by the taxpayer. ",
   .procedure .response "Within 30 days from the date the claim is received, the board shall respond to the claim.", " If the board denies the claim, the taxpayer shall be notified in writing of the reason or reasons for the denial of the claim.", by rfl⟩
def clause1926 : Clause snapshot :=
  ⟨(151, 23), "RTC34010.202524848", 2, "(1) ",
   .meaning "2020–21 fiscal year baseline" .means "the total amount of funds disbursed in the sub-trust accounts in fiscal year 2021–22 for the third allocation of the fiscal year 2020–21 revenue, pursuant to subdivision (f) of Section 34019, as determined by the Department of Finance", "", by rfl⟩
def clause1927 : Clause snapshot :=
  ⟨(151, 23), "RTC34010.202524848", 10, "(6) ",
   .meaning "Cannabis flowers" .means "the dried flowers of the cannabis plant as defined by the department", "", by rfl⟩
def clause1928 : Clause snapshot :=
  ⟨(151, 23), "RTC34010.202524848", 11, "(7) ",
   .meaning "Cannabis leaves" .means "all parts of the cannabis plant other than cannabis flowers that are sold or consumed", "", by rfl⟩
def clause1929 : Clause snapshot :=
  ⟨(151, 23), "RTC34010.202524848", 12, "(8) ",
   .meaning "Cannabis retailer" .means "a person required to be licensed pursuant to Division 10 (commencing with Section 26000) of the Business and Professions Code as a retailer, non-storefront retailer, microbusiness, or nonprofit, or any other person otherwise authorized under Division 10 (commencing with Section 26000) of the Business and Professions Code to engage in retail sales", "", by rfl⟩
def clause1930 : Clause snapshot :=
  ⟨(151, 23), "RTC34010.202524848", 14, "(10) ",
   .meaning "Cultivator" .means "all persons required to be licensed to cultivate cannabis pursuant to Division 10 (commencing with Section 26000) of the Business and Professions Code", "", by rfl⟩
def clause1931 : Clause snapshot :=
  ⟨(151, 23), "RTC34010.202524848", 15, "(11) ",
   .meaning "Department" .means "the California Department of Tax and Fee Administration or its successor agency", "", by rfl⟩
def clause1932 : Clause snapshot :=
  ⟨(151, 23), "RTC34010.202524848", 16, "(12) ",
   .meaning "Designated for donation" .means "medicinal cannabis donated by a cultivator to a cannabis retailer for subsequent donation to a medicinal cannabis patient pursuant to Section 26071 of the Business and Professions Code", "", by rfl⟩
def clause1933 : Clause snapshot :=
  ⟨(151, 23), "RTC34010.202524848", 17, "(13) ",
   .meaning "Distributor" .means "a person required to be licensed as a distributor pursuant to Division 10 (commencing with Section\n\t\t\t\t\t\t26000) of the Business and Professions Code", "", by rfl⟩
def clause1934 : Clause snapshot :=
  ⟨(151, 23), "RTC34010.202524848", 18, "(14) ",
   .meaning "Enters the commercial market" .means "cannabis or cannabis products, except for immature cannabis plants and seeds, that complete and comply with a quality assurance review and testing, as described in Section 26110 of the Business and Professions Code", "", by rfl⟩
def clause1935 : Clause snapshot :=
  ⟨(151, 23), "RTC34010.202524848", 20, "(16) ",
   .meaning "Manufacturer" .means "a person required to be licensed as a manufacturer pursuant to Division 10 (commencing with Section 26000) of the Business and Professions Code", "", by rfl⟩
def clause1936 : Clause snapshot :=
  ⟨(151, 23), "RTC34010.202524848", 27, "(23) ",
   .meaning "Sub-trust accounts" .means "the sub-trust accounts created under subdivision (f) of Section 34019", "", by rfl⟩
def clause1937 : Clause snapshot :=
  ⟨(151, 23), "RTC34010.202524848", 29, "(25) ",
   .meaning "Tax fund" .means "the California Cannabis Tax Fund created by Section 34018", "", by rfl⟩
def clause1938 : Clause snapshot :=
  ⟨(151, 23), "RTC34010.202524848", 30, "(26) ",
   .meaning "Transfer" .means "to grant, convey, hand over, assign, sell, exchange, or\n\t\t\t\t\t\tbarter, in any manner or by any means, with or without consideration", "", by rfl⟩
def clause1939 : Clause snapshot :=
  ⟨(151, 23), "RTC34010.202524848", 31, "(27) ",
   .meaning "Unprocessed cannabis" .includes "cannabis flowers, cannabis leaves, or other categories of harvested cannabis, categories for unprocessed or frozen cannabis or immature plants, or cannabis that is shipped directly to manufacturers", "", by rfl⟩
def clause1940 : Clause snapshot :=
  ⟨(152, 1), "RTC34011.1.20225621", 7, "(b) ",
   .window "This section" .startsOn ⟨2023, 1, 1⟩, "", by rfl⟩
def clause1941 : Clause snapshot :=
  ⟨(152, 9), "RTC34012.3.20225624", 1, "(b) ",
   .window "This section" .startsOn ⟨2023, 1, 1⟩, "", by rfl⟩
def clause1942 : Clause snapshot :=
  ⟨(152, 17), "RTC34015.20225630", 3, "(d) ",
   .window "This section" .startsOn ⟨2023, 1, 1⟩, "", by rfl⟩
def clause1943 : Clause snapshot :=
  ⟨(154, 1), "RTC36001.20251724", 2, "(b) ",
   .meaning "Department" .means "the California Department of Tax and Fee Administration", "", by rfl⟩
def clause1944 : Clause snapshot :=
  ⟨(154, 1), "RTC36001.20251724", 4, "(d) ",
   .meaning "Firearms manufacturer" .means "any entity licensed to manufacture firearms pursuant to Chapter 44 (commencing with Section 921)\n\t\t\t\t\t\tof Title 18 of the United States Code that engages in any retail sale of a firearm or firearm precursor part to a consumer in California", "", by rfl⟩
def clause1945 : Clause snapshot :=
  ⟨(154, 1), "RTC36001.20251724", 6, "(f) ",
   .meaning "Law enforcement agency" .means "any department or agency of the state or of any county, city, or other political subdivision thereof that employs any peace officer who is authorized to carry a firearm while on duty, or any department or agency of the federal government or a federally recognized Indian tribe with jurisdiction that has tribal land in California that employs any police officer or criminal investigator authorized to carry a firearm while on duty", "", by rfl⟩
def clause1946 : Clause snapshot :=
  ⟨(154, 1), "RTC36001.20251724", 13, "(D) ",
   .window "This paragraph" .startsOn ⟨2025, 10, 1⟩, "", by rfl⟩
def clause1947 : Clause snapshot :=
  ⟨(154, 20), "RTC3691.20181192", 13, "(I) ",
   .meaning "Notice date" .means "a date not less than 45 days nor more than 120 days before an\n\t\t\t\t  intended sale or not less than 45 days nor more than 120 days before the date upon which the property may be sold", "", by rfl⟩
def clause1948 : Clause snapshot :=
  ⟨(155, 1), "RTC3692.1.200419413", 4, "(b) ",
   .meaning "Date of the sale" .means "the date upon which a public auction begins", "", by rfl⟩
def clause1949 : Clause snapshot :=
  ⟨(155, 1), "RTC3692.1.200419413", 5, "(c) ",
   .meaning "Public auction" .means "any venue or medium to sell property under this chapter that provides reasonable access to the public to bid on and purchase this property", "", by rfl⟩
def clause1950 : Clause snapshot :=
  ⟨(155, 8), "RTC3693.20224516", 8, "(c) ",
   .window "This section" .startsOn ⟨2029, 1, 1⟩, "", by rfl⟩
def clause1951 : Clause snapshot :=
  ⟨(157, 10), "RTC3772.5.199983173", 1, "(a) ",
   .meaning "Low-income persons" .means "persons and families of low or moderate income, as defined by Section 50093 of the Health and Safety Code", "", by rfl⟩
def clause1952 : Clause snapshot :=
  ⟨(158, 7), "RTC38.10.2021821", 1, "(b) ",
   .window "This section" .ends ⟨2027, 1, 1⟩, "", by rfl⟩
def clause1953 : Clause snapshot :=
  ⟨(159, 2), "RTC38103.1.1976176", 0, "",
   .meaning "Timberland" .means "privately or publicly owned land which is devoted to and used for growing and harvesting timber, or for growing and harvesting timber and compatible uses, and which is capable of growing an average annual volume of wood fiber of at least 15 cubic feet per acre", "", by rfl⟩
def clause1954 : Clause snapshot :=
  ⟨(159, 3), "RTC38103.1976176", 0, "",
   .meaning "Timber" .means "trees of any species maintained for eventual harvest for forest products purposes, whether planted or of natural growth, standing or down, including Christmas trees, on privately or publicly owned land, but does not mean nursery stock", "", by rfl⟩
def clause1955 : Clause snapshot :=
  ⟨(159, 6), "RTC38106.1994120071", 0, "",
   .meaning "Person" .includes "any individual, firm, partnership, joint venture, association, social club, fraternal organization, corporation, limited liability company, estate, trust, business trust, receiver, trustee, syndicate, this state, any county, city and county, municipality, district, or other political subdivision of the state, or any other group or combination acting as a unit", "", by rfl⟩
def clause1956 : Clause snapshot :=
  ⟨(159, 7), "RTC38108.1981714426", 0, "",
   .meaning "Scaling date" .means "the date when the quantity of timber harvested, by species, is first definitely determined", "", by rfl⟩
def clause1957 : Clause snapshot :=
  ⟨(159, 10), "RTC38110.1976176", 0, "",
   .meaning "Yield tax" .means "the dollar amount derived by multiplying the net volume of harvested timber by the appropriate immediate harvest value per unit and by the yield tax rate", "", by rfl⟩
def clause1958 : Clause snapshot :=
  ⟨(159, 23), "RTC38405.5.202247444", 1, "(b) ",
   .procedure .exemptRequest "If the department makes an extension pursuant to subdivision (a), any person in an area identified in a state of emergency proclamation shall not be required to file a request for the extension.", "", by rfl⟩
def clause1959 : Clause snapshot :=
  ⟨(160, 4), "RTC38414.1976176", 0, "",
   .procedure .negligence "If any part of the deficiency for which a deficiency determination is made is due to negligence or intentional disregard of this part or authorized rules and regulations, a penalty of 10 percent of the amount of the determination shall be added thereto.", "", by rfl⟩
def clause1960 : Clause snapshot :=
  ⟨(160, 5), "RTC38415.1976176", 0, "",
   .procedure .fraud "If any part of the deficiency for which a deficiency determination is made is due to fraud or an intent to evade this part or authorized rules and regulations, a penalty of 25 percent of the amount of the determination shall be added thereto.", "", by rfl⟩
def clause1961 : Clause snapshot :=
  ⟨(160, 21), "RTC38442.1976176", 0, "",
   .procedure .writing "Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded.", " The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision upon the petitioner for redetermination.", by rfl⟩
def clause1962 : Clause snapshot :=
  ⟨(160, 22), "RTC38443.1976176", 0, "",
   .procedure .hearing "If a petition for redetermination is filed within the 30-day period, the board shall reconsider the determination and, if the person has so requested in his petition, shall grant the person an oral hearing and shall give him 10 days’ notice of the time and place of the hearing.", " The board may continue the hearing from time to time as may be necessary.", by rfl⟩
def clause1963 : Clause snapshot :=
  ⟨(161, 0), "RTC38445.1976176", 0, "",
   .procedure .finality "The order or decision of the board upon a petition for redetermination becomes final 30 days after service upon the petitioner of notice thereof.", "", by rfl⟩
def clause1964 : Clause snapshot :=
  ⟨(161, 4), "RTC38451.5.202143236", 5, "(1) ",
   .meaning "Business day" .means "any day other than a Saturday, Sunday, or any day designated as a state holiday", "", by rfl⟩
def clause1965 : Clause snapshot :=
  ⟨(161, 4), "RTC38451.5.202143236", 5, "(1) ",
   .procedure .businessDay "“Business day” means any day other than a Saturday, Sunday, or any day designated as a state holiday.", "", by rfl⟩
def clause1966 : Clause snapshot :=
  ⟨(161, 4), "RTC38451.5.202143236", 6, "(2) ",
   .meaning "Department" .means "the California Department of Tax and Fee Administration", "", by rfl⟩
def clause1967 : Clause snapshot :=
  ⟨(161, 5), "RTC38452.202247445", 3, "(2) ",
   .procedure .emergencyWindow "The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.", "", by rfl⟩
def clause1968 : Clause snapshot :=
  ⟨(161, 6), "RTC38453.202247446", 3, "(2) ",
   .procedure .emergencyWindow "The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.", "", by rfl⟩
def clause1969 : Clause snapshot :=
  ⟨(163, 3), "RTC38602.5.2000105239", 2, "(2) ",
   .procedure .activeAgent "A person shall not be treated as financially disabled during any period that the person’s spouse or any other person is authorized to act on behalf of the person in financial matters.", "", by rfl⟩
def clause1970 : Clause snapshot :=
  ⟨(163, 4), "RTC38603.1976176", 0, "",
   .procedure .writing "Every claim shall be in writing and shall state the specific grounds upon which the claim is founded.", "", by rfl⟩
def clause1971 : Clause snapshot :=
  ⟨(163, 5), "RTC38604.1976176", 0, "",
   .procedure .waiver "Failure to file a claim within the time prescribed in this article constitutes a waiver of any demand against the state on account of overpayment.", "", by rfl⟩
def clause1972 : Clause snapshot :=
  ⟨(163, 8), "RTC38607.1976176", 0, "(a) ",
   .procedure .overpayment "If the board determines that any overpayment has been made intentionally or by reason of carelessness, it shall not allow any interest thereon.", "", by rfl⟩
def clause1973 : Clause snapshot :=
  ⟨(163, 10), "RTC38612.198749834", 0, "",
   .procedure .claimRequired "No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally determined or collected unless a claim for refund or credit has been duly filed pursuant to Article 1 (commencing with Section 38601).", "", by rfl⟩
def clause1974 : Clause snapshot :=
  ⟨(163, 12), "RTC38614.1976176", 0, "",
   .procedure .noAction "If the board fails to mail notice of action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the board of its action on the claim, consider the claim disallowed and bring an action against the board on the grounds set forth in the claim for the recovery of the whole or any part of the amount claimed as an overpayment.", "", by rfl⟩
def clause1975 : Clause snapshot :=
  ⟨(163, 20), "RTC38631.202247449", 0, "If any amount has been illegally determined either by the person filing the return or by the department, the department shall set forth that fact in its records, certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made, and authorize the cancellation of the amount upon the records of the department. ",
   .procedure .publicAfter "Any determination by the department pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination.", "", by rfl⟩
def clause1976 : Clause snapshot :=
  ⟨(164, 4), "RTC38708.2000105239.5", 8, "(d) ",
   .procedure .awardBefore "Any proposed award by the board pursuant to this section shall be available as a public record for at least 10 days prior to the effective date of the award.", "", by rfl⟩
def clause1977 : Clause snapshot :=
  ⟨(165, 19), "RTC40003.1974991", 0, "",
   .meaning "Surcharge" .means "a tax levied by this state", "", by rfl⟩
def clause1978 : Clause snapshot :=
  ⟨(165, 20), "RTC40004.1994120072", 0, "",
   .meaning "Person" .includes "any individual, firm, cooperative organization, fraternal organization, corporation, limited liability company, estate, trust, business trust, receiver, trustee, syndicate, this state, any county, city and county, municipality, district, public agency or subdivision of this state or any other group or combination acting as a unit", "", by rfl⟩
def clause1979 : Clause snapshot :=
  ⟨(165, 22), "RTC40006.1974991", 0, "",
   .meaning "In this state" .means "within the exterior limits of the State of Caliornia and includes all territory within those limits owned by or ceded to the United States of America", "", by rfl⟩
def clause1980 : Clause snapshot :=
  ⟨(166, 1), "RTC40009.1974991", 0, "",
   .meaning "Consumer" .means "any person receiving for consumption electrical energy furnished by an electric utility and includes a person receiving electrical energy for redistribution for the use of his tenants", "", by rfl⟩
def clause1981 : Clause snapshot :=
  ⟨(167, 5), "RTC40065.5.202247450", 1, "(b) ",
   .procedure .exemptRequest "If the department makes an extension pursuant to subdivision (a), any person in an area identified in a state of emergency proclamation shall not be required to file a request for the extension.", "", by rfl⟩
def clause1982 : Clause snapshot :=
  ⟨(167, 6), "RTC40067.200551915", 2, "(c) Any person remitting amounts due pursuant to subdivision (a) or (b) shall perform electronic funds transfer in compliance with the due dates set forth in Article 1 (commencing with Section 40051) and Article 2 (commencing with Section 40061). Payment is deemed complete on the date the electronic funds transfer is initiated if settlement to the state’s demand account occurs on or before the banking day following the date the transfer is initiated. ",
   .procedure .lateSettlement "If settlement to the state’s demand account does not occur on or before the banking day following the date the transfer is initiated, payment is deemed to occur on the date settlement occurs.", "", by rfl⟩
def clause1983 : Clause snapshot :=
  ⟨(167, 8), "RTC40069.200092329", 1, "(b) ",
   .meaning "Automated clearinghouse" .means "any federal reserve bank, or an organization established in agreement with the National Automated Clearing House Association, that operates as a clearinghouse for transmitting or receiving entries between banks or bank accounts and which authorizes an electronic transfer of funds between these banks or bank accounts", "", by rfl⟩
def clause1984 : Clause snapshot :=
  ⟨(167, 13), "RTC40074.1974991", 0, "",
   .procedure .negligence "If any part of the deficiency for which a deficiency determination is made is due to negligence or intentional disregard of this part or authorized rules and regulations, a penalty of 10 percent of the amount of the determination shall be added thereto.", "", by rfl⟩
def clause1985 : Clause snapshot :=
  ⟨(168, 1), "RTC40092.1974991", 0, "",
   .procedure .writing "Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded.", " The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision upon the petition for redetermination.", by rfl⟩
def clause1986 : Clause snapshot :=
  ⟨(168, 1), "RTC40092.1974991", 0, "Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded. ",
   .procedure .amendment "The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision upon the petition for redetermination.", "", by rfl⟩
def clause1987 : Clause snapshot :=
  ⟨(168, 2), "RTC40093.1974991", 0, "",
   .procedure .hearing "If a petition for redetermination is filed within the 30-day period, the board shall reconsider the determination and, if the person has so requested in his petition, shall grant the person an oral hearing and shall give him 10 days’ notice of the time and place of the hearing.", " The board may continue the hearing from time to time as may be necessary.", by rfl⟩
def clause1988 : Clause snapshot :=
  ⟨(168, 4), "RTC40095.1974991", 0, "",
   .procedure .finality "The order or decision of the board upon a petition for redetermination becomes final 30 days after service upon the petitioner of notice thereof.", "", by rfl⟩
def clause1989 : Clause snapshot :=
  ⟨(168, 7), "RTC401.10.20214335", 6, "(i) ",
   .meaning "High density" .means "Category 1 (densely urban) as established by the State Board of Equalization", "", by rfl⟩
def clause1990 : Clause snapshot :=
  ⟨(168, 7), "RTC401.10.20214335", 7, "(ii) ",
   .meaning "Transitional\n\t\t\t\t  density" .means "Category 2 (urban) as established by the State Board of Equalization", "", by rfl⟩
def clause1991 : Clause snapshot :=
  ⟨(168, 7), "RTC401.10.20214335", 8, "(iii) ",
   .meaning "Low density" .means "Category 3 (valley-agricultural), Category 4 (grazing), and Category 5 (mountain and desert) as established by the State Board of Equalization", "", by rfl⟩
def clause1992 : Clause snapshot :=
  ⟨(168, 12), "RTC401.17.20154401", 38, "(1) ",
   .meaning "Converted freighter" .means "a certificated aircraft, as defined in Section 1150, that, following its original manufacture, was used for passenger transportation, but was later converted to be used primarily for cargo transportation purposes", "", by rfl⟩
def clause1993 : Clause snapshot :=
  ⟨(168, 12), "RTC401.17.20154401", 42, "(3) ",
   .meaning "Production Freighter" .means "a\n\t\t\t\t  certificated aircraft, as defined in Section 1150, that immediately following its manufacture is deployed primarily for cargo transportation purposes", "", by rfl⟩
def clause1994 : Clause snapshot :=
  ⟨(168, 12), "RTC401.17.20154401", 47, "(6) ",
   .meaning "Net revenue per available seat mile" .means "operating revenue per available seat mile less cost per available seat mile as determined by the United States Department of Transportation", "", by rfl⟩
def clause1995 : Clause snapshot :=
  ⟨(168, 12), "RTC401.17.20154401", 48, "(7) ",
   .meaning "Net load factor" .means "actual passenger load factor less break-even passenger load factor, as determined by the United States Department of Transportation", "", by rfl⟩
def clause1996 : Clause snapshot :=
  ⟨(168, 12), "RTC401.17.20154401", 49, "(8) ",
   .meaning "Net revenue per available ton mile" .means "operating revenue per ton mile less cost per available ton mile as determined by the United States Department of Transportation", "", by rfl⟩
def clause1997 : Clause snapshot :=
  ⟨(168, 12), "RTC401.17.20154401", 50, "(9) ",
   .meaning "Yield" .means "average revenue per revenue passenger mile as determined by the United States Department of Transportation", "", by rfl⟩
def clause1998 : Clause snapshot :=
  ⟨(168, 12), "RTC401.17.20154401", 51, "(10) ",
   .meaning "Ton Load Factor" .means "that percentage of effective use of cargo capacity as determined by the United States Department of Transportation", "", by rfl⟩
def clause1999 : Clause snapshot :=
  ⟨(168, 18), "RTC401.6.19953991", 5, "(2) ",
   .meaning "Total costs" .means "both direct costs of construction, including, but not limited to, the costs of land, building materials, and labor, and indirect costs of construction, including, but not limited to, the costs of construction capital and permit fees", "", by rfl⟩
def g1800 := [clause1800, clause1801, clause1802, clause1803, clause1804, clause1805, clause1806, clause1807, clause1808, clause1809, clause1810, clause1811, clause1812, clause1813, clause1814, clause1815, clause1816, clause1817, clause1818, clause1819, clause1820, clause1821, clause1822, clause1823, clause1824, clause1825, clause1826, clause1827, clause1828, clause1829, clause1830, clause1831, clause1832, clause1833, clause1834, clause1835, clause1836, clause1837, clause1838, clause1839, clause1840, clause1841, clause1842, clause1843, clause1844, clause1845, clause1846, clause1847, clause1848, clause1849, clause1850, clause1851, clause1852, clause1853, clause1854, clause1855, clause1856, clause1857, clause1858, clause1859, clause1860, clause1861, clause1862, clause1863, clause1864, clause1865, clause1866, clause1867, clause1868, clause1869, clause1870, clause1871, clause1872, clause1873, clause1874, clause1875, clause1876, clause1877, clause1878, clause1879, clause1880, clause1881, clause1882, clause1883, clause1884, clause1885, clause1886, clause1887, clause1888, clause1889, clause1890, clause1891, clause1892, clause1893, clause1894, clause1895, clause1896, clause1897, clause1898, clause1899, clause1900, clause1901, clause1902, clause1903, clause1904, clause1905, clause1906, clause1907, clause1908, clause1909, clause1910, clause1911, clause1912, clause1913, clause1914, clause1915, clause1916, clause1917, clause1918, clause1919, clause1920, clause1921, clause1922, clause1923, clause1924, clause1925, clause1926, clause1927, clause1928, clause1929, clause1930, clause1931, clause1932, clause1933, clause1934, clause1935, clause1936, clause1937, clause1938, clause1939, clause1940, clause1941, clause1942, clause1943, clause1944, clause1945, clause1946, clause1947, clause1948, clause1949, clause1950, clause1951, clause1952, clause1953, clause1954, clause1955, clause1956, clause1957, clause1958, clause1959, clause1960, clause1961, clause1962, clause1963, clause1964, clause1965, clause1966, clause1967, clause1968, clause1969, clause1970, clause1971, clause1972, clause1973, clause1974, clause1975, clause1976, clause1977, clause1978, clause1979, clause1980, clause1981, clause1982, clause1983, clause1984, clause1985, clause1986, clause1987, clause1988, clause1989, clause1990, clause1991, clause1992, clause1993, clause1994, clause1995, clause1996, clause1997, clause1998, clause1999]
end California.Statute
