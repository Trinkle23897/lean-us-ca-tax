import California.Snapshot
import California.Reading

namespace California.Statute
open Code
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def clause800 : Clause snapshot :=
  ⟨(46, 7), "RTC17681.20243424", 2, "(c) For ",
   .period ⟨true, true, .since, ⟨2024, 1, 1⟩, none⟩, ", Section 613(b)(4) of the Internal Revenue Code, relating to 10 percent, in the case of coal, shall not apply.", by rfl⟩
def clause801 : Clause snapshot :=
  ⟨(46, 7), "RTC17681.20243424", 3, "(d) For ",
   .period ⟨true, true, .since, ⟨2024, 1, 1⟩, none⟩, ", Section 613A of the Internal Revenue Code, relating to limitations on percentage depletion in the case of oil and gas wells, shall not apply.", by rfl⟩
def clause802 : Clause snapshot :=
  ⟨(46, 11), "RTC17732.199998746", 0, "",
   .irc "642(b)" "deduction for personal exemption" .shallNot, "", by rfl⟩
def clause803 : Clause snapshot :=
  ⟨(46, 12), "RTC17733.200569137.5", 4, "(C) This paragraph applies to ",
   .period ⟨true, true, .since, ⟨2004, 1, 1⟩, none⟩, ".", by rfl⟩
def clause804 : Clause snapshot :=
  ⟨(46, 14), "RTC17734.6.200569137.6", 0, "",
   .irc "646" "tax treatment of electing Alaska Native Settlement Trusts" .shallNot, "", by rfl⟩
def clause805 : Clause snapshot :=
  ⟨(46, 20), "RTC17745.1.198348859", 0, "The amendments of Sections 17742 and 17745 made at the 1963 Regular Session of the Legislature shall be applicable only with respect to ",
   .period ⟨true, true, .after, ⟨1962, 12, 31⟩, none⟩, ". Whether or not the income of a trust which is or was accumulated or is or was accumulated and distributed or accumulated and distributable is taxable by California for the years prior to 1963 shall be determined as if Sections 17742 and 17745 had not been amended at the 1963 Regular Session of the Legislature and without inferences drawn from the fact that such amendments were not made applicable with respect to taxable years beginning before\n\t\t\t\t\t January 1, 1963.", by rfl⟩
def clause806 : Clause snapshot :=
  ⟨(47, 0), "RTC17755.20144784", 0, "For ",
   .period ⟨true, true, .since, ⟨2014, 1, 1⟩, none⟩, ", Section 664(c)(2) of the Internal Revenue Code, relating to excise tax, shall not apply and, in lieu thereof, the unrelated business taxable income, as defined in Section 23732, of every charitable remainder annuity trust or charitable remainder unitrust shall be subject to tax under Section 17651.", by rfl⟩
def clause807 : Clause snapshot :=
  ⟨(47, 1), "RTC17760.200569138", 0, "",
   .irc "684" "recognition of gain on certain transfers to certain foreign trusts and estates" .shallNot, "", by rfl⟩
def clause808 : Clause snapshot :=
  ⟨(47, 2), "RTC17760.5.199832235", 9, "(e) ",
   .window "This section" .yearsEndingAfter ⟨1997, 8, 5⟩, "", by rfl⟩
def clause809 : Clause snapshot :=
  ⟨(47, 2), "RTC17760.5.199832235", 10, "(f) ",
   .window "The amendments made to this section by the act adding this subdivision" .yearsFrom ⟨1998, 1, 1⟩, "", by rfl⟩
def clause810 : Clause snapshot :=
  ⟨(47, 9), "RTC17856.200318514", 0, "",
   .irc "751(d)(3)" "appreciated inventory items subject to tax as a gain on foreign investment company stock" .doesNot, "", by rfl⟩
def clause811 : Clause snapshot :=
  ⟨(47, 10), "RTC17857.199998750", 0, "",
   .irc "751(e)" "the limitation on tax attributable to deemed sales of Section 1248 stock" .shallNot, "", by rfl⟩
def clause812 : Clause snapshot :=
  ⟨(47, 12), "RTC17859.20193916", 3, "(d) (1) A partnership may elect to have subdivision (a) apply to partnership ",
   .period ⟨true, true, .after, ⟨2017, 12, 31⟩, (some (", and ", ⟨2019, 1, 1⟩))⟩, ", in which case subdivisions (b) and (c) shall also apply to the election.", by rfl⟩
def clause813 : Clause snapshot :=
  ⟨(47, 13), "RTC17935.20262325", 0, "(a) Except as provided in subdivision (f), for each ",
   .period ⟨false, true, .since, ⟨1997, 1, 1⟩, none⟩, ", every limited partnership doing business in this state (as defined by Section 23101) and required to file a return under Section 18633 shall pay annually to this state a tax for the privilege of doing business in this state in an amount equal to the applicable amount specified in Section 23153.", by rfl⟩
def clause814 : Clause snapshot :=
  ⟨(47, 13), "RTC17935.20262325", 1, "(b) (1) In addition to any limited partnership that is doing business in this state and therefore is subject to the tax imposed by subdivision (a), for each ",
   .period ⟨false, true, .since, ⟨1997, 1, 1⟩, none⟩, ", every limited partnership that has executed, acknowledged, and filed a certificate of limited partnership with the Secretary of State\n\t\t\t\t\t\tpursuant to Section 15621 or 15902.01 of the Corporations Code, and every foreign limited partnership that has registered with the Secretary of State pursuant to Section 15692 or 15909.01 of the Corporations Code, shall pay annually the tax prescribed in subdivision (a). The tax shall be paid for each taxable year, or part thereof, until a certificate of cancellation is filed on behalf of the limited partnership with the office of the Secretary of State pursuant to Section 15623, 15696, 15902.03, or 15909.07 of the Corporations Code.", by rfl⟩
def clause815 : Clause snapshot :=
  ⟨(47, 13), "RTC17935.20262325", 5, "(e) Notwithstanding subdivision (b), any limited partnership that ceased doing business prior to January 1, 1997, filed a final return with the Franchise Tax Board for a ",
   .period ⟨false, false, .before, ⟨1997, 1, 1⟩, none⟩, ", and filed a certificate of dissolution with the Secretary of State pursuant to Section 15623 of the Corporations Code prior to January 1, 1997, shall not be subject to the tax imposed by this chapter for any period following the date the certificate of dissolution was filed with the Secretary of State,\n\t\t\t\t\t\tbut only if the limited partnership files a certificate of cancellation with the Secretary of State pursuant to Section 15623 of the Corporations Code. In the case where a notice of proposed deficiency assessment of tax or a notice of tax due (whichever is applicable) is mailed after January 1, 2001, the first sentence of this subdivision shall not apply unless the certificate of cancellation is filed with the Secretary of State not later than 60 days after the date of the mailing of the notice.", by rfl⟩
def clause816 : Clause snapshot :=
  ⟨(47, 13), "RTC17935.20262325", 8, "(2) For ",
   .period ⟨true, true, .since, ⟨2027, 1, 1⟩, (some (", and ", ⟨2030, 1, 1⟩))⟩, ", every limited partnership required to file a return under Section 18633 shall, instead of the amount specified in Section 23153, pay the annual tax to this state in the amount of four hundred dollars ($400) for its first taxable year.", by rfl⟩
def clause817 : Clause snapshot :=
  ⟨(47, 16), "RTC17941.2026857", 0, "(a) Except as provided in subdivision (g), for each ",
   .period ⟨false, true, .since, ⟨1997, 1, 1⟩, none⟩, ", a limited liability company doing business in this state (as defined in Section 23101) shall pay annually to this state a tax for the privilege of doing business in this state in an amount equal to the applicable amount specified in subdivision (d) of Section 23153 for the taxable year.", by rfl⟩
def clause818 : Clause snapshot :=
  ⟨(47, 16), "RTC17941.2026857", 1, "(b) (1) In addition to any limited liability company that is doing business in this state and is therefore subject to the tax imposed by subdivision (a), for each ",
   .period ⟨false, true, .since, ⟨1997, 1, 1⟩, none⟩, ", a limited liability company shall pay annually the tax prescribed in subdivision (a) if articles of organization have been accepted, or a\n\t\t\t\t\t\tcertificate of registration has been issued, by the office of the Secretary of State. The tax shall be paid for each taxable year, or part thereof, until a certificate of cancellation of registration or of articles of organization is filed on behalf of the limited liability company with the office of the Secretary of State.", by rfl⟩
def clause819 : Clause snapshot :=
  ⟨(47, 16), "RTC17941.2026857", 6, "(f) (1) Notwithstanding any provision of this section to the contrary, for ",
   .period ⟨true, true, .since, ⟨2020, 1, 1⟩, none⟩, ", a limited liability company that is a small business solely owned by a deployed member of the United States Armed Forces shall not be subject to the tax imposed under this section for any taxable year the owner is deployed and the limited liability company operates at a loss or ceases operation.", by rfl⟩
def clause820 : Clause snapshot :=
  ⟨(47, 16), "RTC17941.2026857", 12, "(B) ",
   .meaning "Operates at a loss" .means "a limited liability company’s expenses exceed its receipts", "", by rfl⟩
def clause821 : Clause snapshot :=
  ⟨(47, 16), "RTC17941.2026857", 13, "(C) ",
   .meaning "Small business" .means "a limited liability company with total income from all sources derived from, or\n\t\t\t\t\t\tattributable to, the state of two hundred fifty thousand dollars ($250,000) or less", "", by rfl⟩
def clause822 : Clause snapshot :=
  ⟨(47, 16), "RTC17941.2026857", 14, "(4) This subdivision shall become inoperative for ",
   .period ⟨true, true, .since, ⟨2030, 1, 1⟩, none⟩, ".", by rfl⟩
def clause823 : Clause snapshot :=
  ⟨(47, 16), "RTC17941.2026857", 17, "(2) For ",
   .period ⟨true, true, .since, ⟨2027, 1, 1⟩, (some (", and ", ⟨2030, 1, 1⟩))⟩, ", every limited liability company required to file a return under Section 18633.5 shall, instead of the amount specified in Section 23153, pay the annual tax to this state in the amount of four hundred dollars ($400) for its first taxable year.", by rfl⟩
def clause824 : Clause snapshot :=
  ⟨(47, 23), "RTC17948.20262327", 0, "(a) Except as provided in subdivision (e), for each ",
   .period ⟨false, true, .since, ⟨1997, 1, 1⟩, none⟩, ", every limited liability partnership doing business in this state (as defined in Section 23101) and required to file a return under Section 18633 shall pay annually to the Franchise Tax Board a tax for the privilege of doing business in this state in an amount equal to the applicable amount specified in paragraph (1) of subdivision (d) of Section 23153 for the taxable year.", by rfl⟩
def clause825 : Clause snapshot :=
  ⟨(47, 23), "RTC17948.20262327", 1, "(b) In addition to any limited liability partnership that is doing business in this state and therefore is subject to the tax imposed by subdivision (a), for each ",
   .period ⟨false, true, .since, ⟨1997, 1, 1⟩, none⟩, ", every registered limited liability partnership that has registered with the\n\t\t\t\t\t\tSecretary of State pursuant to Section 16953 of the Corporations Code and every foreign limited liability partnership that has registered with the Secretary of State pursuant to Section 16959 of the Corporations Code shall pay annually the tax prescribed in subdivision (a). The tax shall be paid for each taxable year, or part thereof, until any of the following occurs:", by rfl⟩
def clause826 : Clause snapshot :=
  ⟨(47, 23), "RTC17948.20262327", 9, "(2) For ",
   .period ⟨true, true, .since, ⟨2027, 1, 1⟩, (some (", and ", ⟨2030, 1, 1⟩))⟩, ", every limited liability partnership required to file a return under Section 18633 shall, instead of the amount specified in Section 23153, pay the annual tax to this state in the amount of four hundred dollars ($400) for its first taxable year.", by rfl⟩
def clause827 : Clause snapshot :=
  ⟨(48, 6), "RTC17955.200192024", 23, "(B) ",
   .meaning "Qualifying investment securities" .excludes "an interest in a partnership unless that partnership is itself an investment partnership", "", by rfl⟩
def clause828 : Clause snapshot :=
  ⟨(48, 19), "RTC18031.5.202523158", 3, "(2) This subdivision shall not apply for ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ".", by rfl⟩
def clause829 : Clause snapshot :=
  ⟨(48, 20), "RTC18032.2013264", 3, "(d) This section shall apply to exchanges of property that occur in ",
   .period ⟨true, true, .since, ⟨2014, 1, 1⟩, none⟩, ".", by rfl⟩
def clause830 : Clause snapshot :=
  ⟨(49, 1), "RTC18038.200318520", 0, "",
   .irc "1040" "transfer of certain real property" .doesNot, "", by rfl⟩
def clause831 : Clause snapshot :=
  ⟨(49, 2), "RTC18038.4.199832240", 0, "",
   .irc "1045" "rollover of gain from qualified small business stock to another qualified small business stock" .shallNot, "", by rfl⟩
def clause832 : Clause snapshot :=
  ⟨(49, 3), "RTC18039.200318521", 1, "(a) ",
   .irc "1052(c)" "" .doesNot, "", by rfl⟩
def clause833 : Clause snapshot :=
  ⟨(49, 4), "RTC18041.5.199014363", 7, "(3) ",
   .meaning "Nonprofit organization" .means "a not-for-profit corporation organized pursuant to Division 2 (commencing with Section 5000) of Title 1 of the Corporations Code, which has as its principal purpose the ownership, development, or management of housing or community development projects for persons and families of lower income and very low income, and which has a broadly representative board, a majority of whose members are community-based and has a proven track record of community service", "", by rfl⟩
def clause834 : Clause snapshot :=
  ⟨(49, 4), "RTC18041.5.199014363", 8, "(4) ",
   .meaning "Public agency" .means "a housing authority, redevelopment agency, or any other agency of a city, county, or city and county, whether general law or chartered, which is authorized to own, develop, or manage housing or community development projects for persons and families of lower income and very low income", "", by rfl⟩
def clause835 : Clause snapshot :=
  ⟨(49, 4), "RTC18041.5.199014363", 9, "(5) ",
   .meaning "Regional or national organization" .means "a not-for-profit, charitable corporation organized on a multicounty, state, or multistate basis which has as its principal purpose the ownership, development, or management of housing or community development projects for persons and families of lower income and very low income", "", by rfl⟩
def clause836 : Clause snapshot :=
  ⟨(49, 4), "RTC18041.5.199014363", 10, "(6) ",
   .meaning "Regional or national agency" .means "a multicounty, state, or multistate agency which is authorized to own, develop, or manage housing or community development projects for persons and families of lower income and very low income", "", by rfl⟩
def clause837 : Clause snapshot :=
  ⟨(49, 4), "RTC18041.5.199014363", 11, "(7) ",
   .meaning "Profit-motivated organization or individual" .means "an individual or two or more persons organized pursuant to Division 1 (commencing with Section 100) of Title 1 of, Division 3 (commencing with Section 1200) of Title 1 of, or Division 1 (commencing with Section 15001) of Title 2 of, the Corporations Code, which\n\t\t\t\t\t carries on as a business for profit", "", by rfl⟩
def clause838 : Clause snapshot :=
  ⟨(49, 4), "RTC18041.5.199014363", 13, "(9) ",
   .meaning "Very low income" .means "those residents having an income as defined by Section 50105 of the Health and Safety Code", "", by rfl⟩
def clause839 : Clause snapshot :=
  ⟨(49, 4), "RTC18041.5.199014363", 14, "(10) ",
   .meaning "Resident" .means "a tenant or other person who lawfully occupies a unit located in a qualified low-income housing project as defined under Section 17058, and whose income qualifies as lower income or very low income", "", by rfl⟩
def clause840 : Clause snapshot :=
  ⟨(49, 4), "RTC18041.5.199014363", 15, "(11) ",
   .meaning "Condominium" .means "the interest in real property defined in Section 783 of the Civil Code", "", by rfl⟩
def clause841 : Clause snapshot :=
  ⟨(49, 5), "RTC18042.202523160", 0, "(a) Section 1042 of the Internal Revenue Code, relating to sales of stock to employee stock ownership plans or certain cooperatives, shall apply to ",
   .period ⟨true, true, .since, ⟨1995, 1, 1⟩, none⟩, ".", by rfl⟩
def clause842 : Clause snapshot :=
  ⟨(49, 5), "RTC18042.202523160", 1, "(b) For ",
   .period ⟨true, true, .since, ⟨1998, 1, 1⟩, (some (", and ", ⟨2028, 1, 1⟩))⟩, ", Section 1042 of the Internal Revenue Code, relating to sales of stock to employee stock ownership plans or certain cooperatives, is modified to provide that the term “domestic corporation” shall instead mean “domestic C corporation.”", by rfl⟩
def clause843 : Clause snapshot :=
  ⟨(49, 5), "RTC18042.202523160", 2, "(c) For ",
   .period ⟨true, true, .since, ⟨2028, 1, 1⟩, none⟩, ", Section 1042(h) of the Internal Revenue Code, relating to application of section to sale of stock in S corporation, shall apply.", by rfl⟩
def clause844 : Clause snapshot :=
  ⟨(49, 5), "RTC18042.202523160", 3, "(d) ",
   .irc "1042(g)" "application of section to sales of stock in agricultural refiners and processors to eligible farm cooperatives" .shallNot, "", by rfl⟩
def clause845 : Clause snapshot :=
  ⟨(49, 6), "RTC18045.202523161", 0, "",
   .irc "1061" "partnership interests held in connection with performance of services" .shallNot, "", by rfl⟩
def clause846 : Clause snapshot :=
  ⟨(49, 7), "RTC181.200277511", 4, "(b) ",
   .meaning "Eligible property" .means "real property and any manufactured home which has received the homeowners’ exemption or is eligible for the homeowners’ exemption as of March 1, 1986, and which is located in an eligible county", "", by rfl⟩
def clause847 : Clause snapshot :=
  ⟨(49, 7), "RTC181.200277511", 5, "(c) ",
   .meaning "Property tax deferral claim" .means "a claim filed by the owner of eligible property in conjunction with or in addition to the filing of an application for reassessment of that property pursuant to Section 170, which enables the owner to defer payment of the April 10, 1986, installment of taxes on property on the regular secured roll for the 1985–86 fiscal year, as provided in Section 185", "", by rfl⟩
def clause848 : Clause snapshot :=
  ⟨(49, 12), "RTC18152.201892197", 0, "",
   .irc "1202" "50-percent exclusion for gain from certain small business stock" .doesNot, "", by rfl⟩
def clause849 : Clause snapshot :=
  ⟨(49, 16), "RTC18155.6.20101439", 0, "For ",
   .period ⟨true, true, .since, ⟨2010, 1, 1⟩, none⟩, ", specific reference to Sections 1223(4) to (16), inclusive, of the Internal Revenue Code in this part shall instead be treated as a reference to Sections 1223(3) to (15), inclusive, of the Internal Revenue Code, respectively.", by rfl⟩
def clause850 : Clause snapshot :=
  ⟨(49, 20), "RTC18171.200318525", 2, "(1) For ",
   .period ⟨true, true, .since, ⟨1983, 1, 1⟩, none⟩, ", amortization under Section 17251 or under Section 188 of the Internal Revenue Code.", by rfl⟩
def clause851 : Clause snapshot :=
  ⟨(49, 20), "RTC18171.200318525", 5, "(1) For ",
   .period ⟨true, true, .since, ⟨1983, 1, 1⟩, none⟩, ", amortization under Section 167(k) of the Internal Revenue Code.", by rfl⟩
def clause852 : Clause snapshot :=
  ⟨(49, 20), "RTC18171.200318525", 6, "(2) For ",
   .period ⟨true, true, .before, ⟨1983, 1, 1⟩, none⟩, ", amortization under former Section 17211.7, relating to low-income rental housing, or former Section 17228.5, relating to certified historic structures.", by rfl⟩
def clause853 : Clause snapshot :=
  ⟨(49, 23), "RTC18178.199832242", 1, "(a) For ",
   .period ⟨true, true, .since, ⟨1987, 1, 1⟩, none⟩, ", and before the taxable year in which the debt obligation matures or is sold, exchanged, or otherwise disposed, the amount included in gross income under this part shall be the same as the amount included in gross income on the federal tax return.", by rfl⟩
def clause854 : Clause snapshot :=
  ⟨(49, 23), "RTC18178.199832242", 2, "(b) The difference between the amount included in gross\n\t\t\t\t\t income on the federal return and the amount included in gross income under this part, with respect to obligations issued after December 31, 1984, for ",
   .period ⟨true, true, .before, ⟨1987, 1, 1⟩, none⟩, ", shall be included in gross income in the taxable year in which the debt obligation matures or is sold, exchanged, or otherwise disposed.", by rfl⟩
def clause855 : Clause snapshot :=
  ⟨(49, 23), "RTC18178.199832242", 3, "(c) Section 1004(b) of the Taxpayer Relief Act of 1997 (P.L. 105-34), relating to the effective date for determination of original issue discount where pooled debt obligations are subject to acceleration, is modified to provide that the changes to Section 1272(a)(6) of the Internal Revenue Code made by the act adding this subdivision shall apply to ",
   .period ⟨true, true, .since, ⟨1998, 1, 1⟩, none⟩, ", and the amount taken into account under Section 481 of the Internal Revenue Code shall be taken into account ratably over the four-taxable-year period beginning with the first taxable year beginning on or after January\n\t\t\t\t\t 1, 1998.", by rfl⟩
def clause856 : Clause snapshot :=
  ⟨(50, 0), "RTC18180.20101441", 0, "(a) ",
   .irc "7872" "treatment of loans with below market interest rates" .exceptOtherwise, "", by rfl⟩
def clause857 : Clause snapshot :=
  ⟨(50, 11), "RTC18405.2004193185", 4, "(1) ",
   .meaning "New statutory provision" .means "a complete, newly established tax program, tax credit, exemption, deduction, exclusion, penalty, or reporting or payment requirement and does not mean amendments made to existing tax provisions that make minor modifications or technical changes", "", by rfl⟩
def clause858 : Clause snapshot :=
  ⟨(50, 11), "RTC18405.2004193185", 5, "(2) ",
   .meaning "Perfecting elections" .includes "correcting omissions or errors only when substantial evidence is present with the filed return that the taxpayer intended to make the election and does not include making an election where one was not previously attempted to be made", "", by rfl⟩
def clause859 : Clause snapshot :=
  ⟨(50, 13), "RTC18407.2004183327", 11, "(d) ",
   .irc "6011(d)" "authority to require information concerning Section 912 allowances" .doesNot, "", by rfl⟩
def clause860 : Clause snapshot :=
  ⟨(51, 3), "RTC18501.201650102", 11, "(d) For each ",
   .period ⟨false, true, .since, ⟨1996, 1, 1⟩, none⟩, ", the Franchise Tax Board shall recompute the income amounts prescribed in paragraphs (1) to (3), inclusive, of subdivision (a) and in subdivision (b), as follows:", by rfl⟩
def clause861 : Clause snapshot :=
  ⟨(51, 3), "RTC18501.201650102", 16, "(e) The changes to subdivision (c) made by the act adding this subdivision shall apply to each ",
   .period ⟨false, true, .since, ⟨1999, 1, 1⟩, none⟩, ".", by rfl⟩
def clause862 : Clause snapshot :=
  ⟨(51, 10), "RTC18510.20175631", 8, "(2) This subdivision shall apply to returns filed for ",
   .period ⟨true, true, .since, ⟨2015, 1, 1⟩, none⟩, ".", by rfl⟩
def clause863 : Clause snapshot :=
  ⟨(51, 23), "RTC18533.20103181", 61, "(m) (1) ",
   .window "This section" .startsOn ⟨2009, 1, 1⟩, "", by rfl⟩
def clause864 : Clause snapshot :=
  ⟨(52, 3), "RTC18537.2025732", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2021, 1, 1⟩, none⟩, ", in lieu of nonresident aliens filing a return pursuant to Section 18501, the Franchise Tax Board shall provide for the filing of a group return by a taxpayer, or an entity authorized by the taxpayer to file on its behalf, for one or more electing nonresident aliens who receive taxable income as computed under paragraph (1) of subdivision (i) of Section 17041 from that taxpayer for services that take place in this state.", by rfl⟩
def clause865 : Clause snapshot :=
  ⟨(52, 5), "RTC18543.20221702", 0, "For ",
   .period ⟨true, true, .since, ⟨2023, 1, 1⟩, none⟩, ", the Franchise Tax Board shall include a checkbox for a taxpayer to indicate on their individual income tax return that they are interested in no-cost or low-cost health care coverage and authorize the Franchise Tax Board to share information from their tax return with the California Health Benefit Exchange for purposes of providing notification\n\t\t\t\t\t\tunder subdivision (b) of Section 100720 of the Government Code.", by rfl⟩
def clause866 : Clause snapshot :=
  ⟨(52, 6), "RTC18544.20235731", 0, "(a) For each ",
   .period ⟨false, true, .since, ⟨2025, 1, 1⟩, none⟩, ", the Franchise Tax Board shall include checkboxes on resident income tax returns\n\t\t\t\t\t\tto allow individuals, including spouses filing a joint return, heads of households, or surviving spouses, to provide written consent for Donate Life California to enroll the individual in the Donate Life California Organ and Tissue Donor Registry and for the Franchise Tax Board to share the individual’s information, as described in Section 19572.5, with Donate Life California for purposes of administering that registry. The\n\t\t\t\t\t\tindividual’s written consent to have their information shared with Donate Life California shall be valid for one year from the date the return is signed.", by rfl⟩
def clause867 : Clause snapshot :=
  ⟨(52, 9), "RTC18567.20172113", 5, "(d) The amendments made to this section by the act adding this subdivision shall apply to returns required to be filed for ",
   .period ⟨true, true, .since, ⟨2017, 1, 1⟩, none⟩, ".", by rfl⟩
def clause868 : Clause snapshot :=
  ⟨(52, 12), "RTC18572.20243428", 0, "(a) ",
   .irc "7508A" "postponement of certain tax-related deadlines" .exceptOtherwise, "", by rfl⟩
def clause869 : Clause snapshot :=
  ⟨(52, 12), "RTC18572.20243428", 5, "(A) ",
   .meaning "Additional relief period" .means "the period beginning on the date the state postponement period expires, if any, and ending on the date the federal postponement period expires", "", by rfl⟩
def clause870 : Clause snapshot :=
  ⟨(52, 12), "RTC18572.20243428", 10, "(D) ",
   .meaning "State postponement period" .means "the postponement period determined by the Director of Finance pursuant to subdivision (c)", "", by rfl⟩
def clause871 : Clause snapshot :=
  ⟨(52, 13), "RTC18601.20163481", 4, "(2) For ",
   .period ⟨true, true, .since, ⟨1997, 1, 1⟩, none⟩, ", each “S corporation” required to file a return under subdivision (a) for any taxable year shall, on or before the day on which the return for the taxable year was filed, furnish each person who is a shareholder at any time during the taxable year a copy of the information shown on the return.", by rfl⟩
def clause872 : Clause snapshot :=
  ⟨(52, 13), "RTC18601.20163481", 5, "(e) For ",
   .period ⟨true, true, .since, ⟨1997, 1, 1⟩, none⟩, ":", by rfl⟩
def clause873 : Clause snapshot :=
  ⟨(52, 17), "RTC18621.10.20144785", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2014, 1, 1⟩, none⟩, ", if an acceptable return of a business entity was prepared using a tax preparation software, that return shall be filed using electronic technology in a form and manner prescribed by the Franchise Tax Board.", by rfl⟩
def clause874 : Clause snapshot :=
  ⟨(52, 17), "RTC18621.10.20144785", 4, "(3) ",
   .meaning "Tax preparation software" .means "any computer software program used to prepare an acceptable return or for use in tax compliance", "", by rfl⟩
def clause875 : Clause snapshot :=
  ⟨(52, 17), "RTC18621.10.20144785", 6, "(5) ",
   .meaning "Technology constraints" .means "an inability of the tax preparation software used by a business entity to electronically file the acceptable return as required by this section as a result of the complex nature of the return or inadequacy of the software", "", by rfl⟩
def clause876 : Clause snapshot :=
  ⟨(52, 19), "RTC18621.5.199760510", 4, "(e) ",
   .meaning "Traditional medium" .means "any return, declaration, statement, or other document required to be made pursuant to this article other than those made using electronic imaging technology", "", by rfl⟩
def clause877 : Clause snapshot :=
  ⟨(52, 21), "RTC18621.9.20034551", 7, "(4) ",
   .meaning "Tax preparation software" .means "any computer software program intended for accounting, tax return preparation, or tax compliance", "", by rfl⟩
def clause878 : Clause snapshot :=
  ⟨(52, 23), "RTC18622.5.202623629", 2, "(1) ",
   .meaning "Administrative adjustment request" .means "an administrative adjustment request filed by a partnership under Section 6227 of the Internal Revenue Code", "", by rfl⟩
def clause879 : Clause snapshot :=
  ⟨(52, 23), "RTC18622.5.202623629", 3, "(2) ",
   .meaning "California share of the adjustments" .means "the adjustments described in subdivision (a), subject to the provisions of Chapter 11 (commencing with Section 17951) of Part 10 and the provisions of Chapter 17 (commencing with Section 25101) of Part 11", "", by rfl⟩
def clause880 : Clause snapshot :=
  ⟨(52, 23), "RTC18622.5.202623629", 4, "(3) ",
   .meaning "Date of each final federal determination" .means "the date on which each adjustment or resolution resulting from an Internal Revenue Service examination is assessed pursuant to Section 6203 of the Internal Revenue Code", "", by rfl⟩
def clause881 : Clause snapshot :=
  ⟨(52, 23), "RTC18622.5.202623629", 5, "(4) ",
   .meaning "Direct partner" .means "a partner that holds an interest directly in a partnership or pass-through entity", "", by rfl⟩
def clause882 : Clause snapshot :=
  ⟨(52, 23), "RTC18622.5.202623629", 8, "(7) ",
   .meaning "Indirect partner" .means "a partner in a partnership or pass-through entity that itself holds an interest directly, or through another indirect partner, in a partnership or pass-through entity", "", by rfl⟩
def clause883 : Clause snapshot :=
  ⟨(52, 23), "RTC18622.5.202623629", 9, "(8) ",
   .meaning "Partnership level audit" .means "an examination by the Internal Revenue Service at the partnership level pursuant to Subchapter C of Chapter 63 of Subtitle F of Title 26 of the Internal Revenue Code, which results in a federal adjustment", "", by rfl⟩
def clause884 : Clause snapshot :=
  ⟨(52, 23), "RTC18622.5.202623629", 15, "(12) ",
   .meaning "Tiered partner" .means "any partner that is a partnership or pass-through entity", "", by rfl⟩
def clause885 : Clause snapshot :=
  ⟨(53, 1), "RTC18624.202623630", 0, "(a) ",
   .irc "6109" "identifying numbers" .exceptOtherwise, "", by rfl⟩
def clause886 : Clause snapshot :=
  ⟨(53, 1), "RTC18624.202623630", 2, "(c) ",
   .irc "6109(h)" "identifying information required with respect to certain seller-provided financing" .shallNot, "", by rfl⟩
def clause887 : Clause snapshot :=
  ⟨(53, 1), "RTC18624.202623630", 3, "(d) (1) For ",
   .period ⟨true, true, .since, ⟨2021, 1, 1⟩, none⟩, ", the Franchise Tax Board shall not require a\n\t\t\t\t\t\tnonresident alien who is not eligible for or has not been issued a federal social security number (SSN) or a federal individual taxpayer identification number (ITIN) to provide a SSN or ITIN in order to file a state tax return, statement, or other document required under this part. If a nonresident alien subsequently becomes eligible for and is issued a SSN or ITIN, the Franchise Tax Board may require the nonresident alien to provide a letter or other form documenting the nonresident alien’s SSN or ITIN.", by rfl⟩
def clause888 : Clause snapshot :=
  ⟨(53, 6), "RTC18631.7.202523165", 6, "(2) ",
   .meaning "Checks" .includes "warrants, drafts, money orders, and other commercial paper serving the same purposes, including payroll checks, government checks, and one-party checks", "", by rfl⟩
def clause889 : Clause snapshot :=
  ⟨(53, 6), "RTC18631.7.202523165", 9, "(5) ",
   .meaning "One-party check" .means "a check drawn upon the maker’s account and presented by the maker", "", by rfl⟩
def clause890 : Clause snapshot :=
  ⟨(53, 8), "RTC18633.20163482", 8, "(f) The amendments made to this section by the act adding this subdivision shall apply to returns for ",
   .period ⟨true, true, .since, ⟨2016, 1, 1⟩, none⟩, ".", by rfl⟩
def clause891 : Clause snapshot :=
  ⟨(53, 9), "RTC18633.5.20163483", 19, "(j) The amendments made by Chapter 264 of the Statutes of 2005 apply to ",
   .period ⟨true, true, .since, ⟨2005, 1, 1⟩, none⟩, ".", by rfl⟩
def clause892 : Clause snapshot :=
  ⟨(53, 9), "RTC18633.5.20163483", 20, "(k) The amendments made to this section by the act adding this subdivision shall apply to returns for\n\t\t\t\t\t\t",
   .period ⟨true, true, .since, ⟨2016, 1, 1⟩, none⟩, ".", by rfl⟩
def clause893 : Clause snapshot :=
  ⟨(53, 11), "RTC18635.5.200086315", 0, "(a) ",
   .irc "6034A" "information to beneficiaries of estates and trusts" .exceptOtherwise, "", by rfl⟩
def clause894 : Clause snapshot :=
  ⟨(53, 18), "RTC18648.5.199761156", 0, "(a) ",
   .irc "6115" "disclosure related to quid pro quo contributions" .exceptOtherwise, "", by rfl⟩
def clause895 : Clause snapshot :=
  ⟨(53, 23), "RTC18664.2009163", 0, "(a) (1) ",
   .irc "3406" "the backup withholding" .exceptOtherwise, "", by rfl⟩
def clause896 : Clause snapshot :=
  ⟨(54, 1), "RTC18666.202623631", 3, "(3) ",
   .irc "1446(f)" "special rules for withholding on dispositions of partnership interests" .shallNot, "", by rfl⟩
def clause897 : Clause snapshot :=
  ⟨(55, 21), "RTC18766.20241121", 0, "(a) Except as otherwise provided in subdivision (b), this article shall remain in effect only for ",
   .period ⟨true, true, .before, ⟨2032, 1, 1⟩, none⟩, ", and as of December 1 of that year is repealed.", by rfl⟩
def clause898 : Clause snapshot :=
  ⟨(56, 21), "RTC18855.20266573", 0, "(a) Except as otherwise provided in subdivision (b), this article shall remain in effect for ",
   .period ⟨true, true, .before, ⟨2033, 1, 1⟩, none⟩, ", and as of December 1 of that year is repealed, unless a later enacted statute deletes or extends that date.", by rfl⟩
def clause899 : Clause snapshot :=
  ⟨(57, 11), "RTC18882.20232651", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2024, 1, 1⟩, (some (", and ", ⟨2031, 1, 1⟩))⟩, ", an individual may designate on the tax return that a contribution in excess of the personal income tax liability, if any, be made to the California ALS Research Network Voluntary Tax Contribution Fund established in Section 18883. That designation is to be used as a voluntary contribution on the tax return.", by rfl⟩
def clause900 : Clause snapshot :=
  ⟨(57, 20), "RTC18900.1.20125334", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2012, 1, 1⟩, none⟩, ", the Franchise Tax Board shall revise the individual taxpayer return form to allow an individual to designate a contribution in excess of tax liability, if any, be made to the State Parks Protection Fund established by Section 18900.2.", by rfl⟩
def clause901 : Clause snapshot :=
  ⟨(58, 15), "RTC19011.20008629", 1, "(1) With respect to any corporation, any installment payment of estimated tax made pursuant to Section 19025 or the payment made pursuant to Section 18604 with regard to an\n\t\t\t\t\t\textension of time to file exceeds fifty thousand dollars ($50,000) in any ",
   .period ⟨false, true, .since, ⟨1991, 1, 1⟩, none⟩, ", or exceeds twenty thousand dollars ($20,000) in any taxable year beginning on or after January 1, 1995.", by rfl⟩
def clause902 : Clause snapshot :=
  ⟨(58, 15), "RTC19011.20008629", 1, "(1) With respect to any corporation, any installment payment of estimated tax made pursuant to Section 19025 or the payment made pursuant to Section 18604 with regard to an\n\t\t\t\t\t\textension of time to file exceeds fifty thousand dollars ($50,000) in any taxable year beginning on or after January 1, 1991, or exceeds twenty thousand dollars ($20,000) in any ",
   .period ⟨false, true, .since, ⟨1995, 1, 1⟩, none⟩, ".", by rfl⟩
def clause903 : Clause snapshot :=
  ⟨(58, 15), "RTC19011.20008629", 2, "(2) With respect to any corporation, the total tax liability exceeds two hundred thousand dollars ($200,000) in any ",
   .period ⟨false, true, .since, ⟨1991, 1, 1⟩, none⟩, ", or exceeds eighty thousand dollars ($80,000) in any taxable year beginning on or after January 1, 1995. For purposes of this section, total tax liability shall be the total tax liability as shown on the original return, after any adjustment made pursuant to Section 19051.", by rfl⟩
def clause904 : Clause snapshot :=
  ⟨(58, 15), "RTC19011.20008629", 2, "(2) With respect to any corporation, the total tax liability exceeds two hundred thousand dollars ($200,000) in any taxable year beginning on or after January 1, 1991, or exceeds eighty thousand dollars ($80,000) in any ",
   .period ⟨false, true, .since, ⟨1995, 1, 1⟩, none⟩, ". For purposes of this section, total tax liability shall be the total tax liability as shown on the original return, after any adjustment made pursuant to Section 19051.", by rfl⟩
def clause905 : Clause snapshot :=
  ⟨(58, 15), "RTC19011.20008629", 10, "(2) ",
   .meaning "Automated clearinghouse" .means "any federal reserve bank, or an organization established by agreement with the National Automated Clearing House Association, that operates as a clearinghouse for transmitting or receiving entries\n\t\t\t\t\t\tbetween banks or bank accounts and that authorizes an electronic transfer of funds between those banks or bank accounts", "", by rfl⟩
def clause906 : Clause snapshot :=
  ⟨(58, 15), "RTC19011.20008629", 14, "(6) ",
   .meaning "International funds transfer" .means "any transaction originated by the taxpayer and utilizing the international electronic payment system to transfer funds, pursuant to which the taxpayer debits its own bank account and credits the state’s bank account", "", by rfl⟩
def clause907 : Clause snapshot :=
  ⟨(58, 16), "RTC19011.5.200875167", 1, "(1) Any installment payment of estimated tax made pursuant to this part in excess of twenty thousand dollars ($20,000), or any payment\n\t\t\t\t\t\tmade pursuant to Section 18567 with regard to an extension of time to file that exceeds twenty thousand dollars ($20,000), for any ",
   .period ⟨false, true, .since, ⟨2009, 1, 1⟩, none⟩, ".", by rfl⟩
def clause908 : Clause snapshot :=
  ⟨(58, 16), "RTC19011.5.200875167", 2, "(2) The total tax liability exceeds eighty thousand dollars ($80,000) in any ",
   .period ⟨false, true, .since, ⟨2009, 1, 1⟩, none⟩, ". For purposes of this section, total tax liability shall be the total tax liability as shown on the original return, after any adjustment made pursuant to Section 19051.", by rfl⟩
def clause909 : Clause snapshot :=
  ⟨(58, 16), "RTC19011.5.200875167", 8, "(1) ",
   .meaning "Electronically remit" .means "to send payment through use of any of the electronic payment applications provided by the Franchise Tax Board, including, but not limited to, a pay by phone option, when made available by the Franchise Tax Board", "", by rfl⟩
def clause910 : Clause snapshot :=
  ⟨(58, 16), "RTC19011.5.200875167", 9, "(2) ",
   .meaning "Pay by phone" .means "a method that allows a taxpayer to authorize a transfer of funds from a financial institution using telephonic\n\t\t\t\t\t\ttechnology", "", by rfl⟩
def clause911 : Clause snapshot :=
  ⟨(58, 19), "RTC19025.2009152", 4, "(d) The amendments made to this section by Section 1 of Chapter 1 of the First Extraordinary Session of the Statutes of 2008 shall apply to installments due for each ",
   .period ⟨false, true, .since, ⟨2009, 1, 1⟩, (some (", and ", ⟨2010, 1, 1⟩))⟩, ".", by rfl⟩
def clause912 : Clause snapshot :=
  ⟨(59, 7), "RTC19043.20011912", 7, "(2) ",
   .meaning "Rebate" .means "so much of an abatement, credit, refund, or other repayment, as was made on the ground that the tax imposed by Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) was less than the excess of the\n\t\t\t\t\t\tamount specified in paragraph (1) of subdivision (a) over the rebates previously made", "", by rfl⟩
def clause913 : Clause snapshot :=
  ⟨(60, 22), "RTC19093.19933126", 9, "(1) ",
   .meaning "Cash" .includes "any cash equivalent", "", by rfl⟩
def clause914 : Clause snapshot :=
  ⟨(61, 1), "RTC19104.20034552", 3, "(3) Any interest accruing from a deficiency based on a final federal determination of tax, for the same period that interest was abated on the related federal deficiency amount under Section 6404(e) of the Internal Revenue Code, and the error or delay occurred on or before the issuance of the final federal determination. This subparagraph shall apply to any ministerial act for which the interest accrued after September 25, 1987, or for any managerial act applicable to a ",
   .period ⟨false, true, .since, ⟨1998, 1, 1⟩, none⟩, ", for which the Franchise Tax Board may propose an assessment or allow a claim for refund.", by rfl⟩
def clause915 : Clause snapshot :=
  ⟨(61, 1), "RTC19104.20034552", 15, "(e) Except as provided in subparagraph (C) of paragraph (2) of subdivision (b), the amendments made by Chapter 600 of the Statutes of 1997 are operative with respect to\n\t\t\t\t\t\t",
   .period ⟨true, true, .since, ⟨1998, 1, 1⟩, none⟩, ".", by rfl⟩
def clause916 : Clause snapshot :=
  ⟨(61, 10), "RTC19116.2011144", 5, "(2) ",
   .meaning "Suspension period" .means "the period beginning on the day after the close of the notification period and ending on the\n\t\t\t\t\t\tdate which is 15 days after the date on which notice described in subdivision (a) is provided by the Franchise Tax Board", "", by rfl⟩
def clause917 : Clause snapshot :=
  ⟨(61, 10), "RTC19116.2011144", 23, "(g) ",
   .window "This section" .yearsEndingAfter ⟨1999, 10, 10⟩, "", by rfl⟩
def clause918 : Clause snapshot :=
  ⟨(61, 14), "RTC19131.5.20193919", 0, "(a) ",
   .irc "6164" "extension of time for payment of taxes by corporations expecting carrybacks" .exceptOtherwise, "", by rfl⟩
def clause919 : Clause snapshot :=
  ⟨(61, 14), "RTC19131.5.20193919", 4, "(4) ",
   .irc "6164(d)(2)" "" .shallNot, "", by rfl⟩
def clause920 : Clause snapshot :=
  ⟨(61, 14), "RTC19131.5.20193919", 9, "(c) This section shall not apply to a carryback of a net operating loss attributable to ",
   .period ⟨true, true, .since, ⟨2019, 1, 1⟩, none⟩, ".", by rfl⟩
def clause921 : Clause snapshot :=
  ⟨(61, 16), "RTC19132.5.20225510", 11, "(f) This section shall apply to requests for abatement made for ",
   .period ⟨true, true, .since, ⟨2022, 1, 1⟩, none⟩, ".", by rfl⟩
def clause922 : Clause snapshot :=
  ⟨(61, 18), "RTC19134.20101445", 2, "(c) For payments received prior to January 1, 1993, this section shall be applied only to payments pertaining to ",
   .period ⟨true, true, .since, ⟨1990, 1, 1⟩, none⟩, ".", by rfl⟩
def clause923 : Clause snapshot :=
  ⟨(61, 20), "RTC19136.1.2009154", 1, "(1) For each ",
   .period ⟨false, true, .since, ⟨2009, 1, 1⟩, (some (", and ", ⟨2010, 1, 1⟩))⟩, ", the amount of required installments shall be:", by rfl⟩
def clause924 : Clause snapshot :=
  ⟨(61, 20), "RTC19136.1.2009154", 4, "(2) For each ",
   .period ⟨false, true, .since, ⟨2010, 1, 1⟩, none⟩, ", the amount of required installments shall be:", by rfl⟩
def clause925 : Clause snapshot :=
  ⟨(61, 20), "RTC19136.1.2009154", 10, "(1) For each ",
   .period ⟨false, true, .since, ⟨2009, 1, 1⟩, (some (", and ", ⟨2010, 1, 1⟩))⟩, ", by substituting “27” for “22.5,” “54” for “45,” and “72” for “67.5.”", by rfl⟩
def clause926 : Clause snapshot :=
  ⟨(61, 20), "RTC19136.1.2009154", 11, "(2) For each ",
   .period ⟨false, true, .since, ⟨2010, 1, 1⟩, none⟩, ", by substituting “27” for “22.5,” “63” for “45,” and “63” for “67.5.”", by rfl⟩
def clause927 : Clause snapshot :=
  ⟨(61, 23), "RTC19136.2.199761156.5", 0, "For ",
   .period ⟨true, true, .since, ⟨1998, 1, 1⟩, (some (", and ", ⟨1999, 1, 1⟩))⟩, ", Section 6654(d)(1)(C)(i) of the Internal Revenue Code, relating to limitation on use of preceding year’s tax, shall not apply.", by rfl⟩
def clause928 : Clause snapshot :=
  ⟨(62, 0), "RTC19136.2025737", 2, "(c) (1) ",
   .irc "6654(e)(1)" "exceptions where the tax is a small amount" .doesNot, "", by rfl⟩
def clause929 : Clause snapshot :=
  ⟨(62, 0), "RTC19136.2025737", 14, "(h) The amendments made to this section by Section 5 of Chapter 305 of the Statutes of 2008 apply to ",
   .period ⟨true, true, .since, ⟨2009, 1, 1⟩, none⟩, ".", by rfl⟩
def clause930 : Clause snapshot :=
  ⟨(62, 0), "RTC19136.2025737", 16, "(j) Notwithstanding subdivision (f), this section shall not apply to a nonresident individual electing to file in a group return pursuant to Section 18537, for ",
   .period ⟨true, true, .since, ⟨2026, 1, 1⟩, none⟩, ".", by rfl⟩
def clause931 : Clause snapshot :=
  ⟨(62, 1), "RTC19136.3.200813", 1, "(b) ",
   .window "This section" .yearsFrom ⟨2009, 1, 1⟩, "", by rfl⟩
def clause932 : Clause snapshot :=
  ⟨(62, 4), "RTC19138.201535920", 5, "(2) For any ",
   .period ⟨false, true, .before, ⟨2008, 1, 1⟩, none⟩, ", the amount of tax paid on or before May 31, 2009, and shown on an amended return filed on or before May 31, 2009, shall be treated as the amount of tax shown on an original return for purposes of this section.", by rfl⟩
def clause933 : Clause snapshot :=
  ⟨(62, 4), "RTC19138.201535920", 19, "(h) (1) This section shall apply to each ",
   .period ⟨false, true, .since, ⟨2003, 1, 1⟩, none⟩, ", for which the statute of limitations on assessment has not expired.", by rfl⟩
def clause934 : Clause snapshot :=
  ⟨(62, 4), "RTC19138.201535920", 20, "(2) The amendments made to this section by Chapter 721 of the Statutes of 2010 shall apply to each ",
   .period ⟨false, true, .since, ⟨2010, 1, 1⟩, none⟩, ".", by rfl⟩
def clause935 : Clause snapshot :=
  ⟨(62, 4), "RTC19138.201535920", 21, "(3) (A) Except as otherwise provided, the amendments made to this\n\t\t\t\t\t\tsection by the act adding this paragraph shall apply to each ",
   .period ⟨false, true, .since, ⟨2015, 1, 1⟩, none⟩, ".", by rfl⟩
def clause936 : Clause snapshot :=
  ⟨(62, 5), "RTC19141.2.200086221", 0, "(a) ",
   .irc "6038" "information with respect to certain foreign corporations" .exceptOtherwise, "", by rfl⟩
def clause937 : Clause snapshot :=
  ⟨(62, 5), "RTC19141.2.200086221", 11, "(4) The penalty imposed under this subdivision shall not apply to returns required to be filed for ",
   .period ⟨true, true, .before, ⟨1998, 1, 1⟩, none⟩, ".", by rfl⟩
def clause938 : Clause snapshot :=
  ⟨(62, 5), "RTC19141.2.200086221", 12, "(d) This section shall apply to returns required to be filed for ",
   .period ⟨true, true, .since, ⟨1997, 1, 1⟩, none⟩, ".", by rfl⟩
def clause939 : Clause snapshot :=
  ⟨(62, 7), "RTC19141.5.202523168", 0, "(a) (1) ",
   .irc "6038A" "information with respect to certain foreign-owned corporations" .shall, "", by rfl⟩
def clause940 : Clause snapshot :=
  ⟨(62, 7), "RTC19141.5.202523168", 8, "(1) ",
   .irc "6038B" "notice of certain transfers to foreign persons" .exceptOtherwise, "", by rfl⟩
def clause941 : Clause snapshot :=
  ⟨(62, 7), "RTC19141.5.202523168", 12, "(c) (1) ",
   .irc "6038C" "information with respect to foreign corporations engaged in United States business" .shall, "", by rfl⟩
def clause942 : Clause snapshot :=
  ⟨(62, 7), "RTC19141.5.202523168", 17, "(d) (1) ",
   .irc "6038D" "information with respect to foreign financial assets" .shall, "", by rfl⟩
def clause943 : Clause snapshot :=
  ⟨(62, 7), "RTC19141.5.202523168", 24, "(g) ",
   .window "The amendments made to this section by the act adding this subdivision" .yearsFrom ⟨2016, 1, 1⟩, "", by rfl⟩
def clause944 : Clause snapshot :=
  ⟨(62, 8), "RTC19141.6.200086222", 0, "(a) Each taxpayer determining its income subject to tax pursuant to Section 25101 or electing to file pursuant to Section 25110 shall, for ",
   .period ⟨true, true, .since, ⟨1994, 1, 1⟩, none⟩, ", maintain (in the location, in the manner, and to the extent prescribed in regulations promulgated by the Franchise Tax Board on or before December 31, 1995) and make available upon request all of the following:", by rfl⟩
def clause945 : Clause snapshot :=
  ⟨(62, 8), "RTC19141.6.200086222", 7, "(2) ",
   .meaning "Related party" .means "corporations that\n\t\t\t\t\t\tare related because one owns or controls, directly or indirectly, more than 50 percent of the stock of the other or because more than 50 percent of the voting stock of each is owned or controlled, directly or indirectly, by the same interests", "", by rfl⟩
def clause946 : Clause snapshot :=
  ⟨(62, 8), "RTC19141.6.200086222", 8, "(3) ",
   .meaning "Records" .includes "any books, papers, or other data", "", by rfl⟩
def clause947 : Clause snapshot :=
  ⟨(62, 8), "RTC19141.6.200086222", 10, "(2) If any failure described in paragraph (1) continues for more than 90 days after the day on which the Franchise Tax Board mails notice of the failure to the corporation, that corporation shall pay a penalty (in addition to\n\t\t\t\t\t\tthe amount required under paragraph (1)) of ten thousand dollars ($10,000) for each 30-day period (or fraction thereof) during which the failure continues after the expiration of the 90-day period. The additional penalty imposed by this subdivision shall not exceed a maximum of fifty thousand dollars ($50,000) if the failure to maintain or the failure to cause another to maintain is not willful. This maximum shall apply with respect to ",
   .period ⟨true, true, .since, ⟨1994, 1, 1⟩, none⟩, ", and before the earlier of the first day of the month following the month in which regulations are adopted pursuant to this section or December 31, 1995.", by rfl⟩
def clause948 : Clause snapshot :=
  ⟨(62, 10), "RTC19144.202523169", 5, "(1) For ",
   .period ⟨true, true, .before, ⟨1998, 1, 1⟩, none⟩, ", 95 percent.", by rfl⟩
def clause949 : Clause snapshot :=
  ⟨(62, 10), "RTC19144.202523169", 6, "(2) For ",
   .period ⟨true, true, .since, ⟨1998, 1, 1⟩, none⟩, ", 100 percent.", by rfl⟩
def clause950 : Clause snapshot :=
  ⟨(62, 13), "RTC19148.200086227", 8, "(2) ",
   .meaning "Filing month" .means "the month in which the installment is required to be paid", "", by rfl⟩
def clause951 : Clause snapshot :=
  ⟨(62, 18), "RTC19164.1.20014101", 1, "(b) This section applies only to tax credits claimed under Section 17052.2 for ",
   .period ⟨true, true, .since, ⟨2000, 1, 1⟩, (some (", and ", ⟨2001, 1, 1⟩))⟩, ".", by rfl⟩
def clause952 : Clause snapshot :=
  ⟨(62, 19), "RTC19164.20243429", 4, "(A) All ",
   .period ⟨true, true, .since, ⟨1990, 1, 1⟩, none⟩, ".", by rfl⟩
def clause953 : Clause snapshot :=
  ⟨(62, 19), "RTC19164.20243429", 15, "(e) (1) ",
   .irc "6664" "definitions and special rules" .exceptOtherwise, "", by rfl⟩
def clause954 : Clause snapshot :=
  ⟨(62, 19), "RTC19164.20243429", 20, "(h) ",
   .irc "6665" "applicable rules" .exceptOtherwise, "", by rfl⟩
def clause955 : Clause snapshot :=
  ⟨(62, 22), "RTC19167.202523170", 13, "(b) ",
   .irc "6695(h)" "adjustment for inflation" .shallNot, "", by rfl⟩
def clause956 : Clause snapshot :=
  ⟨(63, 2), "RTC19171.20144786", 2, "(c) This section shall apply to returns filed for ",
   .period ⟨true, true, .since, ⟨2017, 1, 1⟩, none⟩, ".", by rfl⟩
def clause957 : Clause snapshot :=
  ⟨(63, 16), "RTC19184.200569148", 2, "(2) Section 220(h) of the Internal Revenue Code, relating to\n\t\t\t\t\t\tmedical savings accounts for ",
   .period ⟨true, true, .since, ⟨1997, 1, 1⟩, none⟩, ".", by rfl⟩
def clause958 : Clause snapshot :=
  ⟨(63, 17), "RTC19185.20101451", 0, "(a) ",
   .irc "6695A" "substantial and gross valuation misstatements attributable to incorrect appraisals" .exceptOtherwise, "", by rfl⟩
def clause959 : Clause snapshot :=
  ⟨(63, 18), "RTC19186.20101452", 0, "(a) ",
   .irc "6720B" "the fraudulent identification of exempt use property" .exceptOtherwise, "", by rfl⟩
def clause960 : Clause snapshot :=
  ⟨(63, 20), "RTC19191.20172881", 45, "(f) ",
   .window "The amendments to this section made by Chapter 954 of the Statutes of 1996" .yearsFrom ⟨1997, 1, 1⟩, "", by rfl⟩
def clause961 : Clause snapshot :=
  ⟨(63, 21), "RTC19192.20172882", 32, "(12) ",
   .meaning "Qualified partnership" .means "a partnership, as defined in Section 17008, a limited partnership, as defined in subdivision (d) of Section 17935, or a limited liability partnership, within the meaning of Section 17948", "", by rfl⟩
def clause962 : Clause snapshot :=
  ⟨(63, 21), "RTC19192.20172882", 34, "(c) ",
   .window "The amendments to this section made by Chapter 954 of the Statutes of 1996" .yearsFrom ⟨1997, 1, 1⟩, "", by rfl⟩
def clause963 : Clause snapshot :=
  ⟨(65, 2), "RTC19255.201686286", 3, "(1) ",
   .meaning "Tax liability" .means "a liability imposed under Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part, and includes any additions to tax, interest, penalties, fees and any other amounts relating to the imposed liability", "", by rfl⟩
def clause964 : Clause snapshot :=
  ⟨(65, 7), "RTC19265.5.2022513", 1, "(b)  ",
   .window "This section" .ends ⟨2027, 1, 1⟩, "", by rfl⟩
def clause965 : Clause snapshot :=
  ⟨(65, 8), "RTC19266.20132001", 20, "(1) ",
   .meaning "Account" .means "a demand deposit account, share or share draft account, checking or negotiable withdrawal order account, savings account, time deposit account, or money market mutual fund account, regardless of whether the account bears interest", "", by rfl⟩
def clause966 : Clause snapshot :=
  ⟨(65, 21), "RTC19294.202125617", 2, "(2) ",
   .meaning "Recaptured grant amount" .means "the amount identified in any recommendation for recapture of a grant approved, in whole or in part, by CalOSBA", "", by rfl⟩
def clause967 : Clause snapshot :=
  ⟨(65, 22), "RTC19295.1.20227365", 3, "(3) ",
   .meaning "Recaptured grant amount" .means "the amount identified in any recommendation for recapture of a grant approved, in whole or in part, by GO-Biz", "", by rfl⟩
def clause968 : Clause snapshot :=
  ⟨(65, 23), "RTC19295.2.20227365", 0, "",
   .window "This article" .ends ⟨2030, 12, 1⟩, "", by rfl⟩
def clause969 : Clause snapshot :=
  ⟨(66, 0), "RTC19295.202173", 0, "",
   .window "This article" .ends ⟨2030, 12, 1⟩, "", by rfl⟩
def clause970 : Clause snapshot :=
  ⟨(66, 1), "RTC19296.202125619", 3, "(c) ",
   .meaning "GO-Biz" .means "the Governor’s Office of Business and Economic Development", "", by rfl⟩
def clause971 : Clause snapshot :=
  ⟨(69, 0), "RTC194.20034719", 7, "",
   .meaning "Eligible property" .excludes "any real property or any manufactured home, whether or not it otherwise qualifies as eligible property, if that real property or manufactured home was purchased or otherwise acquired by a claimant for relief under this chapter after the last date on which the disaster occurred", "", by rfl⟩
def clause972 : Clause snapshot :=
  ⟨(69, 0), "RTC194.20034719", 9, "(d) ",
   .meaning "Next property tax installment payment date" .means "December 10 or April 10, whichever date occurs first after the last date on which the eligible property was damaged", "", by rfl⟩
def clause973 : Clause snapshot :=
  ⟨(73, 7), "RTC19504.5.199993127", 35, "(1) ",
   .meaning "Software" .includes "computer software source code and computer software executable code", "", by rfl⟩
def clause974 : Clause snapshot :=
  ⟨(73, 7), "RTC19504.5.199993127", 45, "(6) ",
   .meaning "Tax-related computer software source code" .means "the computer source code for any computer software program intended for accounting, tax return preparation or compliance, or tax planning", "", by rfl⟩
def clause975 : Clause snapshot :=
  ⟨(73, 21), "RTC19521.20193839", 17, "(d) ",
   .irc "6621(d)" "the elimination of interest on overlapping periods of tax overpayments and underpayments" .shallNot, "", by rfl⟩
def clause976 : Clause snapshot :=
  ⟨(74, 17), "RTC19547.5.20105564", 0, "(a) (1) Notwithstanding any provision of law, the Franchise Tax Board shall make available to the Attorney General a list of retail sellers and manufacturers required to disclose efforts to eradicate slavery and human trafficking pursuant to Section 1714.43 of the Civil Code. The list shall be based on tax returns filed for ",
   .period ⟨true, true, .since, ⟨2011, 1, 1⟩, none⟩, ".", by rfl⟩
def clause977 : Clause snapshot :=
  ⟨(75, 1), "RTC19549.19933126", 1, "(a) ",
   .meaning "Return" .means "any tax or information return, or claim for refund required by, or provided for or permitted under, the provisions of Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part which is filed with the Franchise Tax Board by, on behalf of, or with respect to any person, estate, or trust, and any amendment or supplement thereto, including supporting schedules, attachments, or lists which\n\t\t\t\t\t\tare supplemental to, or part of, the return so filed", "", by rfl⟩
def clause978 : Clause snapshot :=
  ⟨(75, 1), "RTC19549.19933126", 2, "(b) ",
   .meaning "Return information" .means "a taxpayer’s identity, the nature, source, or amount of his, her, or its income, payments, receipts, deductions, exemptions, credits, assets, liabilities, net worth, tax liability, tax withheld, deficiencies, overassessments, or tax payments, whether the taxpayer’s return was, is being, or will be examined or subject to other investigation or processing, or any other data, received by, recorded by, prepared by, furnished to, or collected by the Franchise Tax Board with respect to a return or with respect to the determination of the existence, or possible existence, of liability, or the amount thereof, of any person under Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part for any tax, addition to tax, penalty, interest, fine, forfeiture, or other imposition, or offense", "", by rfl⟩
def clause979 : Clause snapshot :=
  ⟨(75, 1), "RTC19549.19933126", 3, "(c) ",
   .meaning "Taxpayer return information" .means "return information as defined in subdivision (b) which is filed with, or furnished to, the Franchise Tax Board by or on behalf of the taxpayer to whom the return information relates", "", by rfl⟩
def clause980 : Clause snapshot :=
  ⟨(75, 5), "RTC19551.2018526", 3, "(d) ",
   .window "This section" .startsOn ⟨2019, 1, 1⟩, "", by rfl⟩
def clause981 : Clause snapshot :=
  ⟨(75, 6), "RTC19551.3.2023557", 1, "(b) Notwithstanding Section 19542 or any other law, for ",
   .period ⟨true, true, .since, ⟨2020, 1, 1⟩, (some (", and ", ⟨2026, 1, 1⟩))⟩, ", the Franchise Tax Board may, upon request, disclose the return information described in paragraph (1) to the State Department of Social Services and the State Department of Health Care Services.", by rfl⟩
def clause982 : Clause snapshot :=
  ⟨(75, 6), "RTC19551.3.2023557", 13, "(1) ",
   .meaning "Voluntary Income Tax Assistance (VITA)" .means "the free basic income tax\n\t\t\t\t  return preparation program, for federal and state personal income tax returns, managed by the Internal Revenue Service and operated by Internal Revenue Service partners and trained volunteers", "", by rfl⟩
def clause983 : Clause snapshot :=
  ⟨(75, 6), "RTC19551.3.2023557", 14, "(2) ",
   .meaning "CalFile" .means "the Franchise Tax Board’s free, direct, online program for taxpayers to complete and e-file their state personal income tax returns", "", by rfl⟩
def clause984 : Clause snapshot :=
  ⟨(75, 6), "RTC19551.3.2023557", 15, "(3) ",
   .meaning "Program participant" .means "any individual who receives benefits from a social services program administered by the State Department of Social Services or the State Department of Health Care Services", "", by rfl⟩
def clause985 : Clause snapshot :=
  ⟨(75, 12), "RTC19554.1.2022514", 3, "(c) ",
   .window "This section" .ends ⟨2027, 1, 1⟩, "", by rfl⟩
def clause986 : Clause snapshot :=
  ⟨(75, 13), "RTC19554.2.2022515", 4, "(c) ",
   .window "This section" .ends ⟨2027, 1, 1⟩, "", by rfl⟩
def clause987 : Clause snapshot :=
  ⟨(75, 14), "RTC19554.2021921", 14, "(1) ",
   .meaning "Income" .means "net income as reported on Forms 100, 100S, and 100W, ordinary income as reported on Form 565, total income as reported on Form 568, or total gross receipts as reported on Form 199", "", by rfl⟩
def clause988 : Clause snapshot :=
  ⟨(75, 14), "RTC19554.2021921", 17, "(4) ",
   .meaning "Unclaimed property report" .means "the report and remittance required to be filed pursuant to Sections 1530 and 1532 of the Code of Civil Procedure", "", by rfl⟩
def clause989 : Clause snapshot :=
  ⟨(76, 9), "RTC19582.19933126", 0, "For ",
   .period ⟨true, true, .since, ⟨1987, 1, 1⟩, none⟩, ", the Franchise Tax Board shall make available to taxpayers tax forms that are as simple as possible for taxpayers to prepare. These forms shall be designed to provide for taxpayers to copy figures from, or attach a copy of, their federal return or portions thereof, or both, and to make any necessary adjustments.", by rfl⟩
def clause990 : Clause snapshot :=
  ⟨(76, 14), "RTC19586.2023131210", 5, "(1) ",
   .meaning "CalEITC" .means "the California Earned Income Tax Credit allowed under Section 17052", "", by rfl⟩
def clause991 : Clause snapshot :=
  ⟨(76, 14), "RTC19586.2023131210", 6, "(2) ",
   .meaning "Potential eligible individual" .means "a taxpayer that was an eligible individual for purposes of the CalEITC in any of the three previous taxable years based on the information available to the Franchise Tax Board", "", by rfl⟩
def clause992 : Clause snapshot :=
  ⟨(76, 14), "RTC19586.2023131210", 7, "(d) On or before\n\t\t\t\t  January 1, 2026, the Franchise Tax Board shall submit, pursuant to Section 9795 of the Government Code, a report to the Legislature that contains all of the following information organized by taxable year for ",
   .period ⟨true, true, .since, ⟨2023, 1, 1⟩, (some (", and ", ⟨2025, 1, 1⟩))⟩, ":", by rfl⟩
def clause993 : Clause snapshot :=
  ⟨(76, 14), "RTC19586.2023131210", 13, "(e) ",
   .window "This section" .ends ⟨2027, 1, 1⟩, "", by rfl⟩
def clause994 : Clause snapshot :=
  ⟨(78, 6), "RTC197.200277513", 7, "",
   .meaning "Eligible property" .excludes "any real property or any manufactured home, whether or not it otherwise qualifies as eligible property, if that real property or manufactured home was purchased or otherwise acquired by a claimant for relief under this chapter after October 17, 1989", "", by rfl⟩
def clause995 : Clause snapshot :=
  ⟨(79, 12), "RTC19731.200422611", 0, "The tax amnesty program shall be conducted during a two-month period beginning February 1, 2005, and ending March 31, 2005, inclusive, or during a timeframe ending no later than June 30, 2005, pursuant to Section 19733. The program shall apply to tax liabilities for ",
   .period ⟨true, true, .before, ⟨2003, 1, 1⟩, none⟩, ".", by rfl⟩
def clause996 : Clause snapshot :=
  ⟨(79, 19), "RTC19751.20111411", 1, "(b) The voluntary compliance initiative shall be conducted during the period from January 1, 2004, to April 15, 2004, inclusive, pursuant to Section 19754. This\n\t\t\t\t\t\tinitiative shall apply to tax liabilities attributable to the use of abusive tax avoidance transactions for ",
   .period ⟨true, true, .before, ⟨2003, 1, 1⟩, none⟩, ".", by rfl⟩
def clause997 : Clause snapshot :=
  ⟨(80, 0), "RTC19761.20111421", 1, "(b) The voluntary compliance initiative shall be conducted during the period from August 1, 2011, to October 31, 2011, inclusive, pursuant to Section 19764. This\n\t\t\t\t\t\tinitiative shall apply to tax liabilities attributable to the use of abusive tax avoidance transactions and to unreported income from the use of offshore financial arrangements for ",
   .period ⟨true, true, .before, ⟨2011, 1, 1⟩, none⟩, ".", by rfl⟩
def clause998 : Clause snapshot :=
  ⟨(80, 4), "RTC19772.201686288", 0, "(a) ",
   .irc "6707A" "penalty for failure to include reportable transaction information with a return" .exceptOtherwise, "", by rfl⟩
def clause999 : Clause snapshot :=
  ⟨(80, 4), "RTC19772.201686288", 8, "(e) ",
   .irc "6707A(e)" "a penalty reported to the Securities and Exchange Commission" .doesNot, "", by rfl⟩
def g800 := [clause800, clause801, clause802, clause803, clause804, clause805, clause806, clause807, clause808, clause809, clause810, clause811, clause812, clause813, clause814, clause815, clause816, clause817, clause818, clause819, clause820, clause821, clause822, clause823, clause824, clause825, clause826, clause827, clause828, clause829, clause830, clause831, clause832, clause833, clause834, clause835, clause836, clause837, clause838, clause839, clause840, clause841, clause842, clause843, clause844, clause845, clause846, clause847, clause848, clause849, clause850, clause851, clause852, clause853, clause854, clause855, clause856, clause857, clause858, clause859, clause860, clause861, clause862, clause863, clause864, clause865, clause866, clause867, clause868, clause869, clause870, clause871, clause872, clause873, clause874, clause875, clause876, clause877, clause878, clause879, clause880, clause881, clause882, clause883, clause884, clause885, clause886, clause887, clause888, clause889, clause890, clause891, clause892, clause893, clause894, clause895, clause896, clause897, clause898, clause899, clause900, clause901, clause902, clause903, clause904, clause905, clause906, clause907, clause908, clause909, clause910, clause911, clause912, clause913, clause914, clause915, clause916, clause917, clause918, clause919, clause920, clause921, clause922, clause923, clause924, clause925, clause926, clause927, clause928, clause929, clause930, clause931, clause932, clause933, clause934, clause935, clause936, clause937, clause938, clause939, clause940, clause941, clause942, clause943, clause944, clause945, clause946, clause947, clause948, clause949, clause950, clause951, clause952, clause953, clause954, clause955, clause956, clause957, clause958, clause959, clause960, clause961, clause962, clause963, clause964, clause965, clause966, clause967, clause968, clause969, clause970, clause971, clause972, clause973, clause974, clause975, clause976, clause977, clause978, clause979, clause980, clause981, clause982, clause983, clause984, clause985, clause986, clause987, clause988, clause989, clause990, clause991, clause992, clause993, clause994, clause995, clause996, clause997, clause998, clause999]
end California.Statute
