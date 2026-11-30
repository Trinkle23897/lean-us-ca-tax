import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.SingleDecisionsSpecificLevyLaw
open Lean

inductive Code where
  | byUS_5854
  | byCA_7238
  | byCA_7282
  | byCA_7284_2
  | byCA_7284_4
  | byCA_7287_9
  | byCA_7288_5
  | byCA_2203
  | byCA_2208_5
  | byCA_2208
  | byCA_7202_8
  | byCA_75_13
  | byCA_75_14
  | byCA_75_20
  | byCA_75_22
  | byCA_75_32
  | byCA_75_71
  | byCA_75_7
  | byUS_442
  | byUS_64
  | byUS_65
  | byUS_1501
  | byUS_612
  | byUS_581
  | byUS_722
  | byUS_723
  | byUS_741
  | byUS_742
  | byUS_753
  | byUS_2002
  | byUS_2203
  | byUS_878
  | byUS_78
  | byUS_82
  | byUS_671
  | byUS_1461
  | byUS_1462
  | byCA_24632
  | byCA_24633
  | byCA_17131_13
  | byCA_17131_14
  | byCA_17131_18
  | byCA_17131_9
  | byCA_17132_1
  | byCA_17132_7
  | byCA_17141_1
  | byCA_17153_5
  | byCA_17155_5
  | byCA_17156_5
  | byCA_17157
  | byCA_24315
  | byCA_17134
  | byCA_17005
  | byCA_17007
  | byCA_17009
  | byCA_17011
  | byCA_17017
  | byCA_17018
  | byCA_17019
  | byCA_17020_5
  | byCA_17026
  | byCA_17030
  | byCA_17031
  | byCA_17033
  | byCA_23032
  | byCA_23034
  | byCA_23049_1
  | byCA_23049_2
  | byCA_23054
  | byCA_23055
  | byCA_23057
  | byCA_17133
  | byCA_17273
  | byCA_17299_8
  | byCA_24447
  | byCA_17851_5
  | byCA_17853
  | byCA_17854
  | byCA_17131_6
  | byCA_17146
  | byCA_17154
  | byCA_24870
  | byCA_24874
  | byCA_6006_3
  | byCA_6023
  | byCA_6024
  | byCA_6094_1
  | byCA_24301
  | byCA_17087_6
  | byCA_24272_2
  | byCA_24276
  | byCA_18155
  | byCA_24323
  | byCA_24442_5
  | byCA_24302
  | byCA_6352
  | byCA_6354
  | byCA_6356
  | byCA_6357
  | byCA_6358_2
  | byCA_6358_4
  | byCA_6359_1
  | byCA_6359_3
  | byCA_6359_7
  | byCA_6360_1
  | byCA_6360
  | byCA_6361_5
  | byCA_6362_3
  | byCA_6363_2
  | byCA_6363_7
  | byCA_6363_8
  | byCA_6366_5
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .byUS_5854 => "US:5854"
  | .byCA_7238 => "7238"
  | .byCA_7282 => "7282"
  | .byCA_7284_2 => "7284.2"
  | .byCA_7284_4 => "7284.4"
  | .byCA_7287_9 => "7287.9"
  | .byCA_7288_5 => "7288.5"
  | .byCA_2203 => "2203"
  | .byCA_2208_5 => "2208.5"
  | .byCA_2208 => "2208"
  | .byCA_7202_8 => "7202.8"
  | .byCA_75_13 => "75.13"
  | .byCA_75_14 => "75.14"
  | .byCA_75_20 => "75.20"
  | .byCA_75_22 => "75.22"
  | .byCA_75_32 => "75.32"
  | .byCA_75_71 => "75.71"
  | .byCA_75_7 => "75.7"
  | .byUS_442 => "US:442"
  | .byUS_64 => "US:64"
  | .byUS_65 => "US:65"
  | .byUS_1501 => "US:1501"
  | .byUS_612 => "US:612"
  | .byUS_581 => "US:581"
  | .byUS_722 => "US:722"
  | .byUS_723 => "US:723"
  | .byUS_741 => "US:741"
  | .byUS_742 => "US:742"
  | .byUS_753 => "US:753"
  | .byUS_2002 => "US:2002"
  | .byUS_2203 => "US:2203"
  | .byUS_878 => "US:878"
  | .byUS_78 => "US:78"
  | .byUS_82 => "US:82"
  | .byUS_671 => "US:671"
  | .byUS_1461 => "US:1461"
  | .byUS_1462 => "US:1462"
  | .byCA_24632 => "24632"
  | .byCA_24633 => "24633"
  | .byCA_17131_13 => "17131.13"
  | .byCA_17131_14 => "17131.14"
  | .byCA_17131_18 => "17131.18"
  | .byCA_17131_9 => "17131.9"
  | .byCA_17132_1 => "17132.1"
  | .byCA_17132_7 => "17132.7"
  | .byCA_17141_1 => "17141.1"
  | .byCA_17153_5 => "17153.5"
  | .byCA_17155_5 => "17155.5"
  | .byCA_17156_5 => "17156.5"
  | .byCA_17157 => "17157"
  | .byCA_24315 => "24315"
  | .byCA_17134 => "17134"
  | .byCA_17005 => "17005"
  | .byCA_17007 => "17007"
  | .byCA_17009 => "17009"
  | .byCA_17011 => "17011"
  | .byCA_17017 => "17017"
  | .byCA_17018 => "17018"
  | .byCA_17019 => "17019"
  | .byCA_17020_5 => "17020.5"
  | .byCA_17026 => "17026"
  | .byCA_17030 => "17030"
  | .byCA_17031 => "17031"
  | .byCA_17033 => "17033"
  | .byCA_23032 => "23032"
  | .byCA_23034 => "23034"
  | .byCA_23049_1 => "23049.1"
  | .byCA_23049_2 => "23049.2"
  | .byCA_23054 => "23054"
  | .byCA_23055 => "23055"
  | .byCA_23057 => "23057"
  | .byCA_17133 => "17133"
  | .byCA_17273 => "17273"
  | .byCA_17299_8 => "17299.8"
  | .byCA_24447 => "24447"
  | .byCA_17851_5 => "17851.5"
  | .byCA_17853 => "17853"
  | .byCA_17854 => "17854"
  | .byCA_17131_6 => "17131.6"
  | .byCA_17146 => "17146"
  | .byCA_17154 => "17154"
  | .byCA_24870 => "24870"
  | .byCA_24874 => "24874"
  | .byCA_6006_3 => "6006.3"
  | .byCA_6023 => "6023"
  | .byCA_6024 => "6024"
  | .byCA_6094_1 => "6094.1"
  | .byCA_24301 => "24301"
  | .byCA_17087_6 => "17087.6"
  | .byCA_24272_2 => "24272.2"
  | .byCA_24276 => "24276"
  | .byCA_18155 => "18155"
  | .byCA_24323 => "24323"
  | .byCA_24442_5 => "24442.5"
  | .byCA_24302 => "24302"
  | .byCA_6352 => "6352"
  | .byCA_6354 => "6354"
  | .byCA_6356 => "6356"
  | .byCA_6357 => "6357"
  | .byCA_6358_2 => "6358.2"
  | .byCA_6358_4 => "6358.4"
  | .byCA_6359_1 => "6359.1"
  | .byCA_6359_3 => "6359.3"
  | .byCA_6359_7 => "6359.7"
  | .byCA_6360_1 => "6360.1"
  | .byCA_6360 => "6360"
  | .byCA_6361_5 => "6361.5"
  | .byCA_6362_3 => "6362.3"
  | .byCA_6363_2 => "6363.2"
  | .byCA_6363_7 => "6363.7"
  | .byCA_6363_8 => "6363.8"
  | .byCA_6366_5 => "6366.5"

def Code.words : Code → List String
  -- US:5854
  | .byUS_5854 =>
    ["A firearm may be exported without payment of the transfer tax imposed under section 5811 provided that proof of the exportation is furnished in such form and manner as the Secretary may by regulations prescribe."]
  -- CA:7238@RTC7238.1996104248
  | .byCA_7238 =>
    ["All money or fees deposited in the Motor Carriers Safety Improvement Fund shall be available for appropriation by the Legislature to cover the costs to the Department of the California Highway Patrol to deter commercial motor vehicle cargo thefts and provide security of highway carriers and cargoes throughout the state."]
  -- CA:7282@RTC7282.19855293
  | .byCA_7282 =>
    ["Notwithstanding any other provision of law, no city, county, or city and county may levy a tax on the privilege of occupying a campsite in a unit of the state park system."]
  -- CA:7284.2@RTC7284.2.20122132
  | .byCA_7284_2 =>
    ["The board of supervisors of any county may levy a utility user tax on the consumption of electricity, gas, water, sewer, telephone, telegraph, and cable television services in the unincorporated area of the county."]
  -- CA:7284.4@RTC7284.4.19911091146
  | .byCA_7284_4 =>
    ["Any tax levied pursuant to this chapter shall be subject to any applicable voter approval requirement imposed by any other provision of law. Revenues collected pursuant to any tax imposed pursuant to this chapter may be reserved for local purposes as determined by the board of supervisors of the county imposing the tax."]
  -- CA:7287.9@RTC7287.9.199014111
  | .byCA_7287_9 =>
    ["Except as provided in Section 7287.10, to the extent feasible or practicable, Chapter 5 (commencing with Section 6451), Chapter 6 (commencing with Section 6701), Chapter 7 (commencing with Section 6901), and Chapter 8 (commencing with Section 7051) of Part 1, shall govern determinations, collection of tax, overpayments and refunds, and administration under this chapter."]
  -- CA:7288.5@RTC7288.5.199110242
  | .byCA_7288_5 =>
    ["For purposes of this chapter, a “school district” includes a community college district."]
  -- CA:2203@RTC2203.1973358
  | .byCA_2203 =>
    ["“City” means any city whether general law or charter, except a city and county."]
  -- CA:2208.5@RTC2208.5.19771135
  | .byCA_2208_5 =>
    ["“School district” means any school district, community college district, or county superintendent of schools."]
  -- CA:2208@RTC2208.1973358
  | .byCA_2208 =>
    ["“County” means any chartered or general law county. “County” includes a city and county."]
  -- CA:7202.8@RTC7202.8.19819514
  | .byCA_7202_8 =>
    ["Any pledge of taxes pursuant to Section 33641 of the Health and Safety Code made with respect to taxes imposed under Section 7202.6 to the payment of principal and interest on bonds of a redevelopment agency shall constitute the obligation of a contract between the redevelopment agency and the holder of the bonds and shall be protected from impairment by the United States and California Constitutions. The provisions of Section 7202.6 which authorize the imposition of the taxes may not be repealed during the time that any of the bonds remain outstanding."]
  -- CA:75.13@RTC75.13.19849466
  | .byCA_75_13 =>
    ["Any supplemental assessment shall not be deemed to be an escaped assessment subject to Section 4837.5."]
  -- CA:75.14@RTC75.14.198311025
  | .byCA_75_14 =>
    ["A supplemental assessment pursuant to this chapter shall not be made for any property not subject to the assessment limitations of Article XIIIA of the California Constitution. All property subject to the assessment limitations of Article XIIIA of the California Constitution shall be subject to the provisions of this chapter, except as otherwise provided in this article."]
  -- CA:75.20@RTC75.20.198311026
  | .byCA_75_20 =>
    ["A supplemental assessment pursuant to this chapter shall not affect an exemption which had been granted the property for either the current roll or the roll being prepared."]
  -- CA:75.22@RTC75.22.19849467
  | .byCA_75_22 =>
    ["A property shall be eligible for exemption from the supplemental assessment if the person claiming the exemption meets the qualifications for the exemption established by this part no later than 90 days after the date of the change in ownership or the completion of new construction."]
  -- CA:75.32@RTC75.32.198494610
  | .byCA_75_32 =>
    ["The failure of the assessee to receive a notice required by Section 75. 31 shall not affect the validity of any assessment or the validity of any taxes levied pursuant to this chapter."]
  -- CA:75.71@RTC75.71.19844482
  | .byCA_75_71 =>
    ["Notwithstanding any other provision of law, the amounts allocated pursuant to this chapter to a special district, other than a special district governed by a county board of supervisors or whose governing board is the same as the county board of supervisors, shall not be reduced pursuant to Section 98.6 and shall be disbursed directly to the district by the county auditor."]
  -- CA:75.7@RTC75.7.1983498133
  | .byCA_75_7 =>
    ["“Supplemental roll” means the roll prepared or amended in accordance with the provisions of this chapter and containing properties which have changed ownership or had new construction completed."]
  -- US:442
  | .byUS_442 =>
    ["If a taxpayer changes his annual accounting period, the new accounting period shall become the taxpayer’s taxable year only if the change is approved by the Secretary. For purposes of this subtitle, if a taxpayer to whom section 441(g) applies adopts an annual accounting period (as defined in section 441(c)) other than a calendar year, the taxpayer shall be treated as having changed his annual accounting period."]
  -- US:64
  | .byUS_64 =>
    ["For purposes of this subtitle, the term “ordinary income” includes any gain from the sale or exchange of property which is neither a capital asset nor property described in section 1231(b). Any gain from the sale or exchange of property which is treated or considered, under other provisions of this subtitle, as “ordinary income” shall be treated as gain from the sale or exchange of property which is neither a capital asset nor property described in section 1231(b)."]
  -- US:65
  | .byUS_65 =>
    ["For purposes of this subtitle, the term “ordinary loss” includes any loss from the sale or exchange of property which is not a capital asset. Any loss from the sale or exchange of property which is treated or considered, under other provisions of this subtitle, as “ordinary loss” shall be treated as loss from the sale or exchange of property which is not a capital asset."]
  -- US:1501
  | .byUS_1501 =>
    ["An affiliated group of corporations shall, subject to the provisions of this chapter, have the privilege of making a consolidated return with respect to the income tax imposed by chapter 1 for the taxable year in lieu of separate returns. The making of a consolidated return shall be upon the condition that all corporations which at any time during the taxable year have been members of the affiliated group consent to all the consolidated return regulations prescribed under section 1502 prior to the last day prescribed by law for the filing of such return. The making of a consolidated return shall be considered as such consent. In the case of a corporation which is a member of the affiliated group for a fractional part of the year, the consolidated return shall include the income of such corporation for such part of the year as it is a member of the affiliated group."]
  -- US:612
  | .byUS_612 =>
    ["Except as otherwise provided in this subchapter, the basis on which depletion is to be allowed in respect of any property shall be the adjusted basis provided in section 1011 for the purpose of determining the gain upon the sale or other disposition of such property."]
  -- US:581
  | .byUS_581 =>
    ["For purposes of sections 582 and 584, the term “bank” means a bank or trust company incorporated and doing business under the laws of the United States (including laws relating to the District of Columbia) or of any State, a substantial part of the business of which consists of receiving deposits and making loans and discounts, or of exercising fiduciary powers similar to those permitted to national banks under authority of the Comptroller of the Currency, and which is subject by law to supervision and examination by State or Federal authority having supervision over banking institutions. Such term also means a domestic building and loan association."]
  -- US:722
  | .byUS_722 =>
    ["The basis of an interest in a partnership acquired by a contribution of property, including money, to the partnership shall be the amount of such money and the adjusted basis of such property to the contributing partner at the time of the contribution increased by the amount (if any) of gain recognized under section 721(b) to the contributing partner at such time."]
  -- US:723
  | .byUS_723 =>
    ["The basis of property contributed to a partnership by a partner shall be the adjusted basis of such property to the contributing partner at the time of the contribution increased by the amount (if any) of gain recognized under section 721(b) to the contributing partner at such time."]
  -- US:741
  | .byUS_741 =>
    ["In the case of a sale or exchange of an interest in a partnership, gain or loss shall be recognized to the transferor partner. Such gain or loss shall be considered as gain or loss from the sale or exchange of a capital asset, except as otherwise provided in section 751 (relating to unrealized receivables and inventory items)."]
  -- US:742
  | .byUS_742 =>
    ["The basis of an interest in a partnership acquired other than by contribution shall be determined under part II of subchapter O (sec. 1011 and following)."]
  -- US:753
  | .byUS_753 =>
    ["The amount includible in the gross income of a successor in interest of a deceased partner under section 736(a) shall be considered income in respect of a decedent under section 691."]
  -- US:2002
  | .byUS_2002 =>
    ["The tax imposed by this chapter shall be paid by the executor."]
  -- US:2203
  | .byUS_2203 =>
    ["The term “executor” wherever it is used in this title in connection with the estate tax imposed by this chapter means the executor or administrator of the decedent, or, if there is no executor or administrator appointed, qualified, and acting within the United States, then any person in actual or constructive possession of any property of the decedent."]
  -- US:878
  | .byUS_878 =>
    ["For special provisions relating to foreign educational, charitable, and other exempt organizations, see sections 512(a) and 4948."]
  -- US:78
  | .byUS_78 =>
    ["If a domestic corporation chooses to have the benefits of subpart A of part III of subchapter N (relating to foreign tax credit) for any taxable year, an amount equal to the taxes deemed to be paid by such corporation under subsections (a) and (d) of section 960 (determined without regard to the phrase “90 percent of” in subsection (d)(1) thereof) for such taxable year shall be treated for purposes of this title (other than sections 245 and 245A) as a dividend received by such domestic corporation from the foreign corporation."]
  -- US:82
  | .byUS_82 =>
    ["Except as provided in section 132(a)(6), there shall be included in gross income (as compensation for services) any amount received or accrued, directly or indirectly, by an individual as a payment for or reimbursement of expenses of moving from one residence to another residence which is attributable to employment or self-employment."]
  -- US:671
  | .byUS_671 =>
    ["Where it is specified in this subpart that the grantor or another person shall be treated as the owner of any portion of a trust, there shall then be included in computing the taxable income and credits of the grantor or the other person those items of income, deductions, and credits against tax of the trust which are attributable to that portion of the trust to the extent that such items would be taken into account under this chapter in computing taxable income or credits against the tax of an individual. Any remaining portion of the trust shall be subject to subparts A through D. No items of a trust shall be included in computing the taxable income and credits of the grantor or of any other person solely on the grounds of his dominion and control over the trust under section 61 (relating to definition of gross income) or any other provision of this title, except as specified in this subpart."]
  -- US:1461
  | .byUS_1461 =>
    ["Every person required to deduct and withhold any tax under this chapter is hereby made liable for such tax and is hereby indemnified against the claims and demands of any person for the amount of any payments made in accordance with the provisions of this chapter."]
  -- US:1462
  | .byUS_1462 =>
    ["Income on which any tax is required to be withheld at the source under this chapter shall be included in the return of the recipient of such income, but any amount of tax so withheld shall be credited against the amount of income tax as computed in such return."]
  -- CA:24632@RTC24632.2000862175
  | .byCA_24632 =>
    ["The taxable year of a taxpayer may not be different than the taxable year used for purposes of the Internal Revenue Code, unless initiated or approved by the Franchise Tax Board, or otherwise required under Section 24634."]
  -- CA:24633@RTC24633.2000862176
  | .byCA_24633 =>
    ["If a taxpayer changes its annual accounting period, the new accounting period shall become the taxpayer’s taxable year only if the change is approved by the Franchise Tax Board. For purposes of this part, if a taxpayer to whom Section 24631(g) applies adopts an annual accounting period (as defined in Section 24631(c)) other than a calendar year, the taxpayer shall be treated as having changed its annual accounting period."]
  -- CA:17131.13@RTC17131.13.20234021
  | .byCA_17131_13 =>
    ["Gross income does not include any payment received by an individual pursuant to Section 8257 of the Welfare and Institutions Code."]
  -- CA:17131.14@RTC17131.14.20241191
  | .byCA_17131_14 =>
    ["Gross income does not include any payment received from the California Victim Compensation Board pursuant to Sections 13955 and 13970 of the Government Code."]
  -- CA:17131.18@RTC17131.18.20242665
  | .byCA_17131_18 =>
    ["Gross income does not include any payment received by an individual pursuant to Section 15990 of the Government Code."]
  -- CA:17131.9@RTC17131.9.20107258
  | .byCA_17131_9 =>
    ["Gross income does not include any supplementary payment received by an individual pursuant to Section 12306.6 of the Welfare and Institutions Code."]
  -- CA:17132.1@RTC17132.1.2025731
  | .byCA_17132_1 =>
    ["For taxable years beginning on or after January 1, 2021, a nonresident alien’s gross income does not include any payment made by an agent pursuant to subdivision (c) of Section 18537."]
  -- CA:17132.7@RTC17132.7.20028074
  | .byCA_17132_7 =>
    ["A payment under Section 103(c)(10) of the Ricky Ray Hemophilia Relief Fund Act of 1998 (Public Law 105-369) to an individual shall be treated for purposes of this part, Part 10.2 (commencing with Section 18401) and Part 11 (commencing with Section 23001) as damages described in Section 104(a)(2) of the Internal Revenue Code."]
  -- CA:17141.1@RTC17141.1.20193836
  | .byCA_17141_1 =>
    ["Gross income does not include any amounts received as a premium assistance subsidy under Title 25 (commencing with Section 100800) of the Government Code."]
  -- CA:17153.5@RTC17153.5.198612903
  | .byCA_17153_5 =>
    ["Gross income does not include any amount received for empty beverage containers by a consumer from a recycling center or recycling location as the recycling value, as defined in Chapter 2 (commencing with Section 14502) of Division 12.1 of the Public Resources Code."]
  -- CA:17155.5@RTC17155.5.20006851
  | .byCA_17155_5 =>
    ["Gross income does not include any amount received as reparation payments paid by the German Foundation known as Remembrance, Responsibility, and the Future, or any other source of humanitarian reparations made for purposes of redressing the injustice done to persons who were required to perform slave or forced labor during World War II."]
  -- CA:17156.5@RTC17156.5.19994712
  | .byCA_17156_5 =>
    ["Gross income does not include any amount received as reparation payments paid by the Canadian government for the purpose of redressing the injustice done to persons of Japanese ancestry who were interned in Canada during World War II."]
  -- CA:17157@RTC17157.20006302
  | .byCA_17157 =>
    ["Gross income shall not include any amount received in any taxable year by a claimant pursuant to Section 4904 of the Penal Code."]
  -- CA:24315@RTC24315.198612905
  | .byCA_24315 =>
    ["Gross income does not include any amount received for empty beverage containers by a consumer from a recycling center or recycling location as the recycling value, as defined in Chapter 2 (commencing with Section 14502) of Division 12.1 of the Public Resources Code."]
  -- CA:17134@RTC17134.19972281
  | .byCA_17134 =>
    ["Any loan made pursuant to the Forgivable Loan Program of the California State University shall be deemed to be a student loan within the meaning of Section 108(f)(2) of the Internal Revenue Code, and Section 108(f)(1) shall apply to any discharge of the loan that is made in connection with the borrower’s performance of services for the California State University."]
  -- CA:17005@RTC17005.1955939
  | .byCA_17005 =>
    ["“Individual” means a natural person."]
  -- CA:17007@RTC17007.1994120051
  | .byCA_17007 =>
    ["“Person” includes individuals, fiduciaries, partnerships, limited liability companies, and corporations."]
  -- CA:17009@RTC17009.19976081
  | .byCA_17009 =>
    ["“Corporation” includes joint stock companies or associations (including nonprofit associations that perform services, borrow money or own property, and business trusts or other business entities taxable as a corporation under regulations of the Franchise Tax Board) and insurance companies. “Corporation” also includes a trust organized and operated exclusively for purposes contained in Section 23701d."]
  -- CA:17011@RTC17011.1955939
  | .byCA_17011 =>
    ["“Fiscal year” means an accounting period of 12 months ending on the last day of any month other than December."]
  -- CA:17017@RTC17017.1961537
  | .byCA_17017 =>
    ["“United States,” when used in a geographical sense, includes the states, the District of Columbia, and the possessions of the United States."]
  -- CA:17018@RTC17018.1961537
  | .byCA_17018 =>
    ["“State” includes the District of Columbia, and the possessions of the United States."]
  -- CA:17019@RTC17019.1955939
  | .byCA_17019 =>
    ["“Foreign country” means any jurisdiction other than one embraced within the United States."]
  -- CA:17020.5@RTC17020.5.20031855
  | .byCA_17020_5 =>
    ["For purposes of this part, in determining the amount of gain or loss (or deemed gain or loss) with respect to any property, Section 7701(g) of the Internal Revenue Code, relating to nonrecourse indebtedness, applies, except as otherwise provided."]
  -- CA:17026@RTC17026.2019497258
  | .byCA_17026 =>
    ["This part applies to the taxable income of taxpayers received or accrued on or after January 1, 1935."]
  -- CA:17030@RTC17030.1955939
  | .byCA_17030 =>
    ["For the purpose of applying the Personal Income Tax Law of 1954 or the Personal Income Tax Law as herein enacted to any period, any reference in either such law to another provision of the Personal Income Tax Law of 1954 or the Personal Income Tax Law as herein enacted which is not then applicable to such period shall be deemed a reference to the corresponding provision of the other law which is then applicable to such period."]
  -- CA:17031@RTC17031.1955939
  | .byCA_17031 =>
    ["Any provision of this part which refers to the application of any portion of this part to a prior period (or which depends upon the application to a prior period of any portion of this part) shall, when appropriate and consistent with the purpose of such provision, be deemed to refer to (or depend upon the application of) the corresponding provision of Part 10 of Division 2 of the Revenue and Taxation Code or of such other Personal Income Tax Laws as were applicable to the prior period."]
  -- CA:17033@RTC17033.1955939
  | .byCA_17033 =>
    ["If any chapter, article, section, subsection, clause, sentence or phrase of this part which is reasonably separable from the remaining portions of this part, or the application thereof to any person, taxpayer or circumstance, is for any reason determined unconstitutional, such determination shall not affect the remainder of this part, nor, will the application of any such provision to other persons, taxpayers or circumstances, be affected thereby."]
  -- CA:23032@RTC23032.1949557
  | .byCA_23032 =>
    ["“Fiscal year” means an accounting period of twelve months or less ending on the last day of any month other than December."]
  -- CA:23034@RTC23034.1961485
  | .byCA_23034 =>
    ["“State” includes the District of Columbia, and the possessions of the United States."]
  -- CA:23049.1@RTC23049.1.199111743
  | .byCA_23049_1 =>
    ["Section 64 of the Internal Revenue Code, relating to the definition of ordinary income, shall apply."]
  -- CA:23049.2@RTC23049.2.199111744
  | .byCA_23049_2 =>
    ["Section 65 of the Internal Revenue Code, relating to the definition of ordinary loss, shall apply."]
  -- CA:23054@RTC23054.1955938
  | .byCA_23054 =>
    ["For the purpose of applying the Bank and Corporation Tax Law of 1954 or the Bank and Corporation Tax Law as herein enacted to any period, any reference in either such law to another provision of the Bank and Corporation Tax Law of 1954 or the Bank and Corporation Tax Law as herein enacted which is not then applicable to such period shall be deemed a reference to the corresponding provision of the other law which is then applicable to such period."]
  -- CA:23055@RTC23055.200154325
  | .byCA_23055 =>
    ["Any provision of this part which refers to the application of any portion of this part to a prior period (or which depends upon the application to a prior period of any portion of this part) shall, when appropriate and consistent with the purpose of such provision, be deemed to refer to (or depend upon the application of) the corresponding provision of Part 11 of Division 2 of the Revenue and Taxation Code or of any other corporation tax laws as were applicable to the prior period."]
  -- CA:23057@RTC23057.1955938
  | .byCA_23057 =>
    ["If any chapter, article, section, subsection, clause, sentence or phrase of this part which is reasonably separable from the remaining portions of this part, or the application thereof to any person, taxpayer or circumstance, is for any reason determined unconstitutional, such determination shall not affect the remainder of this part, nor, will the application of any such provision to other persons, taxpayers or circumstances, be affected thereby."]
  -- CA:17133@RTC17133.1989135226
  | .byCA_17133 =>
    ["Income which this state is prohibited from taxing includes interest on bonds issued by this state or a local government in this state, and the determination of whether a bond is issued by this state or a local government in this state shall be made without regard to (a) the source of payment of that bond or the security for that bond, public or private, and (b) whether or not public improvements are financed. If there is at any time following the original issuance of such a bond a separation in ownership between the bond and any right to receive interest on the bond (whether or not evidenced by a coupon), payments or accruals on that stripped bond and stripped coupon shall be treated in a manner consistent with Section 1286(d) of the Internal Revenue Code."]
  -- CA:17273@RTC17273.199914623.5
  | .byCA_17273 =>
    ["For each taxable year beginning on or after January 1, 1999, Section 162(l)(1) of the Internal Revenue Code, relating to applicable percentage, is modified to provide that Section 2002 of the Tax and Trade Relief Extension Act of 1998 (P.L. 105-277), relating to phase in of a 100-percent deduction for health insurance, shall apply."]
  -- CA:17299.8@RTC17299.8.20071561
  | .byCA_17299_8 =>
    ["The Franchise Tax Board may disallow a deduction under this part to an individual or entity for amounts paid as remuneration for personal services if that individual or entity fails to report the payments required under Section 13050 of the Unemployment Insurance Code or Section 18631 on the date prescribed therefor (determined with regard to any extension of time for filing)."]
  -- CA:24447@RTC24447.20071563
  | .byCA_24447 =>
    ["The Franchise Tax Board may disallow a deduction under this part to an individual or entity for amounts paid as remuneration for personal services if that individual or entity fails to report the payments required under Section 13050 of the Unemployment Insurance Code or Section 18631 on the date prescribed therefor (determined with regard to any extension of time for filing)."]
  -- CA:17851.5@RTC17851.5.2017561234
  | .byCA_17851_5 =>
    ["Notwithstanding the provisions of Section 701 of the Internal Revenue Code, relating to partners, not partnerships, subject to tax, a partnership, as an entity shall be subject to Chapter 10.5 (commencing with Section 17935), relating to tax on limited partnerships, Chapter 10.6 (commencing with Section 17941), relating to tax on limited liability companies, and Chapter 10.7 (commencing with Section 17948), relating to tax on limited liability partnerships."]
  -- CA:17853@RTC17853.199998749
  | .byCA_17853 =>
    ["Section 703(a)(2) of the Internal Revenue Code is modified to additionally provide that the deduction for taxes provided in Section 164(a) of the Internal Revenue Code with respect to taxes, described in Section 18006, paid to another state shall not be allowed to the partnership."]
  -- CA:17854@RTC17854.200192018
  | .byCA_17854 =>
    ["For purposes of computing “taxable income of a nonresident or part-year resident” under paragraph (1) of subdivision (i) of Section 17041, in the case of a nonresident partner, guaranteed payments, as defined by Section 707(c) of the Internal Revenue Code, shall be included in that computation as gross income from sources within this state in the same manner as if those payments were a distributive share of that partnership."]
  -- CA:17131.6@RTC17131.6.20056918
  | .byCA_17131_6 =>
    ["Section 107 of the Internal Revenue Code is modified by substituting in paragraph (2) the phrase “the rental allowance paid to him or her as part of his or her compensation, to the extent used by him or her to rent or provide a home” in lieu of the phrase “the rental allowance paid to him as part of his compensation, to the extent used by him to rent or provide a home and to the extent such allowance does not exceed the fair rental value of the home, including furnishings and appurtenances such as a garage, plus the cost of utilities” contained therein."]
  -- CA:17146@RTC17146.198348826
  | .byCA_17146 =>
    ["The compensation of employees of a foreign country shall be determined in accordance with Section 893 of the Internal Revenue Code."]
  -- CA:17154@RTC17154.199761120
  | .byCA_17154 =>
    ["Section 132(j)(8) of the Internal Revenue Code, relating to application of section to otherwise taxable educational or training benefits, is modified by substituting “which are not excludable under Section 17151” in lieu of “which are not excludable under Section 127”."]
  -- CA:24870@RTC24870.201535937
  | .byCA_24870 =>
    ["Subchapter M of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to regulated investment companies and real estate investment trusts, shall apply, except as otherwise provided in this part."]
  -- CA:24874@RTC24874.199269826
  | .byCA_24874 =>
    ["A real estate mortgage investment conduit (REMIC) shall be subject to the minimum franchise tax imposed under Section 23153."]
  -- CA:6006.3@RTC6006.3.19868251
  | .byCA_6006_3 =>
    ["“Lease” includes rental, hire and license. “Lease” does not include a use of tangible personal property for a period of less than one day for a charge of less than twenty dollars ($20) when the privilege to use the property is restricted to use thereof on the premises or at a business location of the grantor of the privilege. Where a contract designated as a lease binds the lessee for a fixed term and the lessee is to obtain title at the end of the term upon the completion of the required payment or has the option at that time to purchase the property for a nominal amount, the contract shall be regarded as a sale under a security agreement from its inception and not as a lease. In the case of a contract designated as a lease with any state or local governmental body, or any agency or instrumentality thereof, the lessee shall be treated as bound for a fixed term notwithstanding any right of the lessee to terminate the contract in the event that sufficient funds are not appropriated to pay amounts due under the contract."]
  -- CA:6023@RTC6023.19711777
  | .byCA_6023 =>
    ["“Mobile transportation equipment” includes equipment such as railroad cars and locomotives, buses, trucks (except “one-way rental trucks”), truck tractors, truck trailers, dollies, bogies, chassis, reusable cargo shipping containers, aircraft and ships, and tangible personal property which is or becomes a component part of such equipment. “Mobile transportation equipment” does not include passenger vehicles as defined in Section 465 of the Vehicle Code, trailers and baggage containers designed for hauling by passenger vehicles, or “one-way rental trucks” as defined and identified pursuant to Section 6024."]
  -- CA:6024@RTC6024.19711777
  | .byCA_6024 =>
    ["“One-way rental trucks” are motortrucks of a kind required to be registered under the Vehicle Code, not exceeding the manufacturer’s gross vehicle weight rating of 24,000 pounds, which are principally employed by a person in the rental business in being leased out for short-term periods of not more than 31 days to individual customers for one-way or local hauling of personal property of the customers, and which upon acquisition or being employed in this state by the person are identified to the board, in such manner as the board may prescribe, for employment in such one-way or local hauling. Upon the leasing of such a truck to a customer, the person shall make known to the customer the fact that the vehicle is designated as a one-way rental truck and any taxes imposed by this part which are payable measured by the rentals."]
  -- CA:6094.1@RTC6094.1.19667
  | .byCA_6094_1 =>
    ["If a purchaser acquires property in a transaction described in subdivision (a) of Section 6006.5 and leases such property, the purchaser may elect at the time the property is first leased by him, after the effective date of this section, to pay use tax measured by the purchase price of the property. Purchaser shall include a transferee who acquires property in a transaction which qualifies under the provisions of subdivision (b) of Section 6006.5 and, for purposes hereof, the purchase price of the transferee shall be the same as that paid by the original purchaser."]
  -- CA:24301@RTC24301.1955938
  | .byCA_24301 =>
    ["In computing the tax imposed under this part, “gross income” does not include any of the items specified in this article."]
  -- CA:17087.6@RTC17087.6.1994120052
  | .byCA_17087_6 =>
    ["If a limited liability company is classified as a partnership for California tax purposes, a person with a membership or economic interest shall take into account amounts required to be recognized under Chapter 10 (commencing with Section 17851)."]
  -- CA:24272.2@RTC24272.2.1987113958
  | .byCA_24272_2 =>
    ["The provisions of Section 72(u) of the Internal Revenue Code, relating to the treatment of annuity contracts not held by natural persons, shall be applicable."]
  -- CA:24276@RTC24276.2000862116
  | .byCA_24276 =>
    ["Section 90 of the Internal Revenue Code, relating to illegal federal irrigation subsidies, shall apply to water delivered to the taxpayer on or after January 1, 1988, in taxable years beginning on or after January 1, 1989, except as otherwise provided."]
  -- CA:18155@RTC18155.201535918
  | .byCA_18155 =>
    ["A deduction shall not be allowed for capital loss carrybacks provided by Section 1212 of the Internal Revenue Code, relating to capital loss carrybacks and carryovers."]
  -- CA:24323@RTC24323.19908092
  | .byCA_24323 =>
    ["Any amount received as a rebate from a local water agency or supplier for any expenses the taxpayer paid or incurred for the purchase or installation of each water conservation water closet that meets the performance standards of the American National Standards Institute Standard A112.19.2 and uses no more than 1.6 gallons per flush, shall be treated as a refund or price adjustment of amounts payable to that water agency or supplier."]
  -- CA:24442.5@RTC24442.5.2000862170
  | .byCA_24442_5 =>
    ["Section 280H of the Internal Revenue Code, relating to limitation on certain amounts paid to employee-owners by personal service corporations electing alternative taxable years, shall apply to taxable years beginning on or after January 1, 1989, except as otherwise provided."]
  -- CA:24302@RTC24302.19631028
  | .byCA_24302 =>
    ["Amounts received other than amounts paid by reason of the death of the insured under life insurance, endowment or annuity contracts, either during the term or at maturity or upon surrender of the contract, equal to the total amount of premiums paid thereon. In the case of a transfer for a valuable consideration by assignment or otherwise, of a life insurance, endowment or annuity contract or any interest therein, only the actual value of such consideration and the amount of the premiums and other sums subsequently paid by the transferee shall be excluded from gross income under Section 24305 or this section. The preceding sentence shall not apply in the case of such a transfer if such contract or interest therein has a basis for determining gain or loss in the hands of a transferee determined in whole or in part by reference to such basis of such contract or interest therein in the hands of the transferor or to a corporation in which the insured is a shareholder or officer."]
  -- CA:6352@RTC6352.194136
  | .byCA_6352 =>
    ["There are exempted from the taxes imposed by this part the gross receipts from the sale of and the storage, use, or other consumption in this State of tangible personal property the gross receipts from the sale of which, or the storage, use, or other consumption of which, this State is prohibited from taxing under the Constitution or laws of the United States or under the Constitution of this State."]
  -- CA:6354@RTC6354.198710951
  | .byCA_6354 =>
    ["There are exempted from the taxes imposed by this part, the gross receipts from the sales of commemorative “California Gold” medallions produced and sold in accordance with Chapter 25 (commencing with Section 7551) of Division 7 of Title 1 of the Government Code, and the storage, use, or other consumption in this state of commemorative “California Gold” medallions so produced and sold."]
  -- CA:6356@RTC6356.19855914
  | .byCA_6356 =>
    ["There are exempted from the sales tax the gross receipts from sales of vessels of more than 1,000 tons burden by the builders thereof."]
  -- CA:6357@RTC6357.19721408
  | .byCA_6357 =>
    ["There are exempted from the taxes imposed by this part the gross receipts from the sale of and the storage, use, or other consumption in this state of motor vehicle fuel used in propelling aircraft, except aircraft jet fuel, the distributions of which in this state are subject to the tax imposed by Part 2 (commencing with Section 7301) of this division and not subject to refund."]
  -- CA:6358.2@RTC6358.2.1994146199
  | .byCA_6358_2 =>
    ["There are exempted from the taxes imposed by this part the gross receipts from the sale of and the storage, use, or other consumption in this state of wood shavings, sawdust, rice hulls, or other products that are used as litter in poultry and egg production and that are ultimately resold as, or incorporated into, fertilizer products."]
  -- CA:6358.4@RTC6358.4.19956201
  | .byCA_6358_4 =>
    ["There are exempted from the taxes imposed by this part, the gross receipts from the sale in this state of, and the storage, use, or other consumption in this state of, drugs or medicines administered to animal life as an additive to feed or drinking water, the primary purpose of which is the prevention and control of disease of food animals, or of nonfood animals which are to be sold in the regular course of business."]
  -- CA:6359.1@RTC6359.1.1974156
  | .byCA_6359_1 =>
    ["There are exempted from the taxes imposed by this part, the gross receipts from the sale of, and storage, use, or other consumption in this state, of hot prepared food products sold by caterers, or other vendors, to air carriers engaged in interstate or foreign commerce for consumption by passengers on such air carriers, and the gross receipts from the sale of and the storage, use or other consumption of hot prepared food products sold or served to passengers by air carriers engaged in interstate or foreign commerce for consumption by passengers on such air carriers."]
  -- CA:6359.3@RTC6359.3.19711741
  | .byCA_6359_3 =>
    ["Any nonprofit veterans’ organization is a consumer of, and shall not be considered a retailer within the provisions of this part with respect to flags of the United States of America which it sells, where the profits are used solely and exclusively in furtherance of the purposes of the nonprofit organization."]
  -- CA:6359.7@RTC6359.7.198510451
  | .byCA_6359_7 =>
    ["As incidental to the exemption provided for in Section 6359, there are exempted from the taxes imposed by this part the gross receipts from the sale of and the storage, use, or other consumption in this state of ice or dry ice used or employed in packing and shipping or transporting food products for human consumption when the food products are shipped or transported in intrastate, interstate, or foreign commerce by common carriers, contract carriers, or proprietary carriers."]
  -- CA:6360.1@RTC6360.1.20063641.4
  | .byCA_6360_1 =>
    ["There are exempted from the taxes imposed by this part, the gross receipts from the sale in this state of, and the storage, use, or other consumption in this state of, a “Buddy Poppy” or any other symbolic, impermanent lapel pin that memorializes United States military veterans killed in foreign wars of the United States, by any corporation established by the Congress of the United States pursuant to Chapter 2301 (commencing with Section 23101) of Title 36 of the United States Code, or any of that corporation’s subordinate state or territorial subdivisions, local chapters, posts, or auxiliaries."]
  -- CA:6360@RTC6360.19721176
  | .byCA_6360 =>
    ["Any organization formed and operated for charitable purposes and qualifying for the welfare exemption from property taxation under Section 214 is a consumer of, and shall not be considered a retailer within the provisions of this part with respect to bracelets designed to commemorate American prisoners of war, which it distributes, whether or not a contribution is made to such organization, where the profits are used solely and exclusively in furtherance of the purposes of such organization."]
  -- CA:6361.5@RTC6361.5.19882051
  | .byCA_6361_5 =>
    ["Any public or private school, school district, county office of education, or student organization is a consumer of, and shall not be considered a retailer within the provisions of this part with respect to yearbooks and catalogs prepared for or by it and distributed to students."]
  -- CA:6362.3@RTC6362.3.19912363.3
  | .byCA_6362_3 =>
    ["There are exempted from the taxes imposed by this part the gross receipts from the sale of, and the storage, use, or other consumption in this state of newspapers or periodicals, during the term of a prepaid subscription, if the subscription was entered into and paid for prior to July 15, 1991."]
  -- CA:6363.2@RTC6363.2.19948551
  | .byCA_6363_2 =>
    ["There are exempted from the taxes imposed by this part, the gross receipts from the sale in this state of, and the storage, use, or other consumption in this state of, tangible personal property that is sold to a successful bidder at an auction that is conducted by, or affiliated with, a nonprofit organization, if the purpose of that auction is to obtain revenue for the funding of a shelter for homeless individuals and families and those revenues obtained are actually expended for that purpose. For purposes of this section, “nonprofit organization” means an organization that is exempt from taxation under Section 23701d. This section shall not apply to any sale at an auction that is conducted more than once during any 12-month period."]
  -- CA:6363.7@RTC6363.7.19952401
  | .byCA_6363_7 =>
    ["There are exempted from the taxes imposed by this part, the gross receipts from the sale in this state of, and the storage, use, or other consumption in this state of, meals that are delivered to homebound elderly or disabled persons by a nonprofit volunteer home delivery meal provider."]
  -- CA:6363.8@RTC6363.8.20037211
  | .byCA_6363_8 =>
    ["There are exempted from the taxes imposed by this part the gross receipts from the sale of, and the storage, use or other consumption in this state of, meals and food products for human consumption that are furnished or served by any nonprofit veteran’s organization at a social or other gathering conducted by it or under its auspices, if the purpose in furnishing or serving the meals and food products is to obtain revenue for the functions and activities of the organization and the revenue obtained from furnishing or serving the meals and food products is actually used in carrying on those functions and activities."]
  -- CA:6366.5@RTC6366.5.19947713
  | .byCA_6366_5 =>
    ["There are exempted from the taxes imposed by this part the gross receipts from the sale of, and the storage, use, or other consumption in this state of, endangered or threatened animal or plant species, as defined in subdivision (b) of Section 6010.50 if both the seller and the purchaser are nonprofit zoological societies as defined in subdivision (c) of Section 6010.50."]
end TaxLaw.SingleDecisionsSpecificLevyLaw
