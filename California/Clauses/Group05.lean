import California.Snapshot
import California.Reading

namespace California.Statute
open Code
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def clause1000 : Clause snapshot :=
  ⟨(80, 5), "RTC19774.20111423", 2, "(2) For ",
   .period ⟨true, true, .before, ⟨2003, 1, 1⟩, none⟩, ", “adequately disclosed” includes the disclosure of the tax shelter identification number on the taxpayer’s return as required by subdivision (c) of Section 18628, as applicable for the year in which the transaction was entered into.", by rfl⟩
def clause1001 : Clause snapshot :=
  ⟨(80, 8), "RTC19778.200365613", 0, "For any amended return filed after April 15, 2004, and before the taxpayer is contacted by the Internal Revenue Service or the Franchise Tax Board regarding a potentially abusive tax shelter, then, for ",
   .period ⟨true, true, .after, ⟨1998, 12, 31⟩, none⟩, ", with respect to any understatement of tax related to using reportable transactions as defined in Section 18407, as added by the act adding this section, the taxpayer is subject to interest as provided under Section 19101 but at a rate of 150 percent of the adjusted annual rate established under Section\n\t\t\t\t\t\t19521.", by rfl⟩
def clause1002 : Clause snapshot :=
  ⟨(80, 15), "RTC19852.202523172", 1, "(a) ",
   .meaning "Employer" .means "any California employer who is subject to, and is required to provide, unemployment insurance to their employees, under the Unemployment Insurance Code", "", by rfl⟩
def clause1003 : Clause snapshot :=
  ⟨(80, 15), "RTC19852.202523172", 2, "(b) ",
   .meaning "Employee" .means "any person who is covered by unemployment insurance by their employer, pursuant to the Unemployment Insurance Code", "", by rfl⟩
def clause1004 : Clause snapshot :=
  ⟨(80, 15), "RTC19852.202523172", 3, "(c) ",
   .meaning "Federal EITC" .means "the federal earned income tax credit, as defined in Section 32 of the Internal Revenue Code", "", by rfl⟩
def clause1005 : Clause snapshot :=
  ⟨(80, 15), "RTC19852.202523172", 4, "(d) ",
   .meaning "California\n\t\t\t\t\t\tEITC" .means "the California earned income tax credit, as defined in Section 17052", "", by rfl⟩
def clause1006 : Clause snapshot :=
  ⟨(80, 15), "RTC19852.202523172", 10, "(f) ",
   .meaning "State and federal antipoverty tax credits" .means "state and federal tax credits that are designed to alleviate poverty and tax burdens for low-income households", "", by rfl⟩
def clause1007 : Clause snapshot :=
  ⟨(80, 15), "RTC19852.202523172", 12, "(h) ",
   .meaning "CalFile" .means "the Franchise Tax Board’s free, direct, online\n\t\t\t\t\t\tprogram for taxpayers to complete and e-file their state personal income tax returns", "", by rfl⟩
def clause1008 : Clause snapshot :=
  ⟨(80, 16), "RTC19853.20232771", 14, "(i) ",
   .window "This section" .ends ⟨2029, 1, 1⟩, "", by rfl⟩
def clause1009 : Clause snapshot :=
  ⟨(80, 17), "RTC19853.20232772", 11, "(g) ",
   .window "This section" .startsOn ⟨2029, 1, 1⟩, "", by rfl⟩
def clause1010 : Clause snapshot :=
  ⟨(80, 19), "RTC19900.202523173", 0, "(a) (1) For ",
   .period ⟨true, true, .since, ⟨2021, 1, 1⟩, (some (", and ", ⟨2026, 1, 1⟩))⟩, ", a qualified entity doing business in this state, as defined in Section 23101, and that is required to file a return under Section 18633, 18633.5, or subdivision (a) of Section 18601, may elect to annually pay an elective tax according to or measured by its qualified net income, defined in paragraph (2), computed at the rate of 9.3 percent for the taxable year for which the election is made.", by rfl⟩
def clause1011 : Clause snapshot :=
  ⟨(80, 19), "RTC19900.202523173", 8, "(e) The amendments made to this section by Section 14 of Chapter 3 of the Statutes of 2022 shall apply for ",
   .period ⟨true, true, .since, ⟨2021, 1, 1⟩, (some (", and ", ⟨2026, 1, 1⟩))⟩, ".", by rfl⟩
def clause1012 : Clause snapshot :=
  ⟨(80, 20), "RTC19902.2022315", 6, "(c) The amendments made to this section by the act adding this subdivision shall apply for ",
   .period ⟨true, true, .since, ⟨2021, 1, 1⟩, (some (", and ", ⟨2026, 1, 1⟩))⟩, ".", by rfl⟩
def clause1013 : Clause snapshot :=
  ⟨(80, 21), "RTC19904.20227052", 1, "(1) For ",
   .period ⟨true, true, .since, ⟨2021, 1, 1⟩, (some (", and ", ⟨2022, 1, 1⟩))⟩, ", on or before the due date of the original return that the qualified entity is required to file pursuant to Part 10.2 (commencing with Section 18401) without regard to any extension of time for filing the return, for the taxable year of the election made pursuant to Section 19900.", by rfl⟩
def clause1014 : Clause snapshot :=
  ⟨(80, 21), "RTC19904.20227052", 2, "(2) For each ",
   .period ⟨false, true, .since, ⟨2022, 1, 1⟩, (some (", and ", ⟨2026, 1, 1⟩))⟩, ", as follows:", by rfl⟩
def clause1015 : Clause snapshot :=
  ⟨(81, 0), "RTC19910.20251717", 0, "(a) (1) For ",
   .period ⟨true, true, .since, ⟨2026, 1, 1⟩, (some (", and ", ⟨2031, 1, 1⟩))⟩, ", a qualified entity doing business in this state, as defined in Section 23101, and that is required to file a return under Section 18633, 18633.5, or subdivision (a) of Section 18601, may elect to annually pay an elective tax according to or measured by its qualified net income, defined in paragraph (2), computed at the rate of 9.3 percent for the taxable year for which the election is made.", by rfl⟩
def clause1016 : Clause snapshot :=
  ⟨(81, 5), "RTC20.20171615", 3, "(d) ",
   .window "This section" .startsOn ⟨2017, 7, 1⟩, "", by rfl⟩
def clause1017 : Clause snapshot :=
  ⟨(82, 2), "RTC205.5.1.20267271", 18, "(1) ",
   .meaning "Blind in both eyes" .means "having a visual acuity of 5/200 or less, or concentric contraction of the visual field to 5 degrees or less", "", by rfl⟩
def clause1018 : Clause snapshot :=
  ⟨(82, 2), "RTC205.5.1.20267271", 19, "(2) ",
   .meaning "Loss of the use\n\t\t\t\t  of a limb" .means "that the limb has been amputated or its use has been lost by reason of ankylosis, progressive muscular dystrophies, or paralysis", "", by rfl⟩
def clause1019 : Clause snapshot :=
  ⟨(82, 2), "RTC205.5.1.20267271", 20, "(3) ",
   .meaning "Totally disabled" .means "the United States Department of Veterans Affairs or the military service from which the veteran was discharged has rated the disability at 100 percent or has rated the disability compensation at 100 percent by reason of being unable to secure or follow a substantially gainful occupation", "", by rfl⟩
def clause1020 : Clause snapshot :=
  ⟨(82, 2), "RTC205.5.1.20267271", 32, "(f) ",
   .window "This section" .ends ⟨2032, 1, 1⟩, "", by rfl⟩
def clause1021 : Clause snapshot :=
  ⟨(83, 13), "RTC20584.201470329", 0, "(a) ",
   .meaning "Property taxes" .means "all ad valorem property taxes, special assessments, and other charges or user fees which are attributable to the residential dwelling on the county tax bill and the ad valorem property taxes, special assessments, or other charges or user fees appearing on the tax bill of any chartered city which levies and collects its own property taxes", "", by rfl⟩
def clause1022 : Clause snapshot :=
  ⟨(83, 13), "RTC20584.201470329", 2, "(c) ",
   .meaning "Property taxes" .means "property taxes for current fiscal years for which the claim is made and excludes delinquent taxes for prior fiscal years", "", by rfl⟩
def clause1023 : Clause snapshot :=
  ⟨(83, 16), "RTC206.1.199611693", 2, "(1) ",
   .meaning "Real property" .means "land and improvements or a possessory interest in land and improvements", "", by rfl⟩
def clause1024 : Clause snapshot :=
  ⟨(84, 18), "RTC20639.13.201889615", 0, "",
   .window "This chapter" .startsOn ⟨2019, 7, 1⟩, "", by rfl⟩
def clause1025 : Clause snapshot :=
  ⟨(85, 8), "RTC20640.2.201889617", 3, "(c) ",
   .meaning "Property taxes" .means "the amount of property tax for which the claimant is personally liable as assessee or is obligated to pay directly to the tax collector pursuant to the terms of the agreement establishing the possessory interest, including all ad valorem property taxes, special assessments, capitalization of leasehold interest, and other charges or user fees which are attributable to the residential dwelling on the county tax bill and the ad valorem property taxes,\n\t\t\t\t\t special assessments, capitalization of leasehold interest, or other charges or user fees appearing on the tax bill of any chartered city which levies and collects its own property taxes", "", by rfl⟩
def clause1026 : Clause snapshot :=
  ⟨(86, 11), "RTC20803.20113693", 0, "(a) ",
   .meaning "Household income" .means "all income, as defined in subdivision (b), received by any member of a household while that member is or was a member of that household", "", by rfl⟩
def clause1027 : Clause snapshot :=
  ⟨(86, 13), "RTC20805.20113693", 0, "",
   .meaning "Participating county" .means "a county that makes an election described in Section 20810", "", by rfl⟩
def clause1028 : Clause snapshot :=
  ⟨(86, 14), "RTC20806.20113693", 0, "",
   .meaning "Program" .means "the County Deferred Property Tax Program for Senior Citizens and Disabled Citizens", "", by rfl⟩
def clause1029 : Clause snapshot :=
  ⟨(86, 15), "RTC20807.20113693", 0, "",
   .meaning "Property taxes" .means "ad valorem property taxes or special assessments imposed upon a residential dwelling within the year in which deferment is sought", "", by rfl⟩
def clause1030 : Clause snapshot :=
  ⟨(87, 9), "RTC21.1939154", 0, "",
   .meaning "Controller" .means "the State Controller", "", by rfl⟩
def clause1031 : Clause snapshot :=
  ⟨(87, 15), "RTC21004.20155411", 18, "(f) (1) ",
   .window "The amendments made by Section 1 of Chapter 349 of the Statutes of 2012" .startsOn ⟨2013, 1, 1⟩, "", by rfl⟩
def clause1032 : Clause snapshot :=
  ⟨(87, 15), "RTC21004.20155411", 19, "(2) ",
   .window "The amendments made by the act adding this paragraph" .startsOn ⟨2016, 1, 1⟩, "", by rfl⟩
def clause1033 : Clause snapshot :=
  ⟨(87, 23), "RTC21012.198815732", 16, "(d) ",
   .procedure .reliance "Only the person making the written request shall be entitled to rely on the board’s written advice to that person.", "", by rfl⟩
def clause1034 : Clause snapshot :=
  ⟨(88, 1), "RTC21014.198815732", 5, "(1) ",
   .meaning "Investigation" .means "any oral or written inquiry directed to any person, organization, or governmental agency", "", by rfl⟩
def clause1035 : Clause snapshot :=
  ⟨(88, 1), "RTC21014.198815732", 6, "(2) ",
   .meaning "Surveillance" .means "the monitoring of persons, places, or events by means of electronic interception, overt or covert observations, or photography, and the use of informants", "", by rfl⟩
def clause1036 : Clause snapshot :=
  ⟨(88, 7), "RTC21018.20053495", 4, "(b) Claims pursuant to this section shall be filed within 90 days from the date of the erroneous levy, erroneous processing action, or erroneous collection action. ",
   .procedure .response "Within 30 days from the date the claim is received, the board shall respond to the claim.", " If the board denies a claim, the claimant shall be notified in writing of the reason or reasons for the denial of the claim. The board may extend the period for filing a claim under this section.", by rfl⟩
def clause1037 : Clause snapshot :=
  ⟨(88, 15), "RTC21026.2017561238", 0, "(a) Except as otherwise provided in subdivision (b), for ",
   .period ⟨true, true, .since, ⟨1998, 1, 1⟩, none⟩, ", the board shall, not less than annually, mail a written notice to each taxpayer who has a tax delinquent account of the amount of the tax delinquency as of the date of the notice.", by rfl⟩
def clause1038 : Clause snapshot :=
  ⟨(88, 17), "RTC21028.20094112", 3, "(A) ",
   .meaning "Federally authorized tax practitioner" .means "any individual who is authorized under federal law to practice before the Internal Revenue Service if the practice is subject to federal regulation under Section 330 of Title 31 of the United States Code, as provided by federal law as of January 1, 2000", "", by rfl⟩
def clause1039 : Clause snapshot :=
  ⟨(88, 17), "RTC21028.20094112", 5, "(C) ",
   .meaning "Tax shelter" .means "a partnership or other entity, any investment plan or arrangement, or any other plan or arrangement if a significant purpose of that partnership, entity, plan, or arrangement is the avoidance or evasion of federal income tax or the avoidance or evasion of the tax imposed under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001)", "", by rfl⟩
def clause1040 : Clause snapshot :=
  ⟨(89, 6), "RTC214.03.20265841", 15, "(e) ",
   .window "This section" .ends ⟨2033, 1, 1⟩, "", by rfl⟩
def clause1041 : Clause snapshot :=
  ⟨(89, 12), "RTC214.09.20146714", 1, "(a) ",
   .meaning "Local government" .means "any city, county, city and county, housing authority, housing successor to a redevelopment agency, or a joint powers agency that has approved land use entitlements or building permits, provided land or financing, or approved the issuance of tax-exempt bonds pursuant to the federal Tax Equity and Fiscal Responsibility Act for the low-income housing project", "", by rfl⟩
def clause1042 : Clause snapshot :=
  ⟨(89, 12), "RTC214.09.20146714", 2, "(b) ",
   .meaning "Low-income housing project" .means "a low-income housing project that is eligible for the exemption provided by subdivision (g) of Section 214", "", by rfl⟩
def clause1043 : Clause snapshot :=
  ⟨(89, 12), "RTC214.09.20146714", 3, "(c) ",
   .meaning "Payment in lieu of taxes agreement" .means "any agreement entered into between a local government and a property owner of a low-income housing project that requires the owner of the low-income housing project to pay the local government a charge to compensate the local government for lost property tax revenues resulting from the low-income housing project receiving an exemption pursuant to subdivision (g) of Section 214", "", by rfl⟩
def clause1044 : Clause snapshot :=
  ⟨(89, 18), "RTC214.15.1.2023131203", 16, "(2) ",
   .meaning "Affordable housing cost" .means "a cost, with respect to low-income families, that does not exceed 30 percent of gross income", "", by rfl⟩
def clause1045 : Clause snapshot :=
  ⟨(89, 18), "RTC214.15.1.2023131203", 26, "(2) ",
   .window "This section" .ends ⟨2034, 1, 1⟩, "", by rfl⟩
def clause1046 : Clause snapshot :=
  ⟨(89, 21), "RTC214.17.20168362", 1, "(1) ",
   .meaning "Total exemption amount limitation" .means "the exemption amount limitation with respect to a single property or multiple properties that is specified in subparagraph (C) of paragraph (1) of subdivision (g) of Section 214, as that section read before January 1, 2017", "", by rfl⟩
def clause1047 : Clause snapshot :=
  ⟨(89, 21), "RTC214.17.20168362", 2, "(2) (A) ",
   .meaning "Qualified property" .means "property used exclusively for rental housing and related facilities where 90 percent or more of the occupants of the property are lower income households whose rent does not exceed the rent prescribed by Section 50053 of the Health and Safety Code and\n\t\t\t\t\t\tthat qualifies for exemption under Section 214 on the sole basis of this criteria as specified in subparagraph (C) of paragraph (1) of subdivision (g) of Section 214", "", by rfl⟩
def clause1048 : Clause snapshot :=
  ⟨(89, 21), "RTC214.17.20168362", 3, "(B) ",
   .meaning "Qualified property" .excludes "property owned by a limited partnership in which the managing general partner is an eligible nonprofit organization, as described in subparagraph (C) of paragraph (1) of subdivision (g) of Section 214", "", by rfl⟩
def clause1049 : Clause snapshot :=
  ⟨(89, 21), "RTC214.17.20168362", 4, "(3) ",
   .meaning "Qualified taxpayer" .means "a taxpayer subject to the total exemption amount limitation", "", by rfl⟩
def clause1050 : Clause snapshot :=
  ⟨(89, 21), "RTC214.17.20168362", 5, "(4) ",
   .meaning "Qualified claim" .means "a claim for exemption that was filed for a qualified property with the assessor on and after January 1, 2013, and before January 1, 2017, for which the assessor granted a partial exemption", "", by rfl⟩
def clause1051 : Clause snapshot :=
  ⟨(89, 21), "RTC214.17.20168362", 6, "(5) ",
   .meaning "Qualified ad valorem tax in excess of the total exemption amount limitation, and related interest or penalty" .means "that portion of ad valorem tax levied to a qualified taxpayer on qualified property with respect to a single property or multiple properties that does not exceed one hundred thousand dollars ($100,000) of tax, and any interest or penalty imposed with regard to that portion of tax", "", by rfl⟩
def clause1052 : Clause snapshot :=
  ⟨(89, 22), "RTC214.18.20268681", 10, "(ii) ",
   .meaning "A contract or contracts serving as an enforceable restriction on the affordability of rental units" .means "an enforceable and verifiable agreement with a public agency, a recorded deed restriction, or other legal document described in subparagraph (A) of paragraph (2) of subdivision (g) of Section 214", "", by rfl⟩
def clause1053 : Clause snapshot :=
  ⟨(89, 22), "RTC214.18.20268681", 23, "(7) ",
   .meaning "Rental housing development" .means "a rental housing development in which all of the residential units in the development, other than units provided to\n\t\t\t\t\t\tproperty managers, are required to be rented to, and occupied by, persons and families of low or moderate income, at rents that do not exceed an affordable rent as described in Section 50053 of the Health and Safety Code", "", by rfl⟩
def clause1054 : Clause snapshot :=
  ⟨(89, 22), "RTC214.18.20268681", 43, "(g) ",
   .window "This section" .ends ⟨2032, 1, 1⟩, "", by rfl⟩
def clause1055 : Clause snapshot :=
  ⟨(89, 23), "RTC214.19.20186942", 1, "(1) ",
   .meaning "Total exemption amount limitation" .means "the assessed value exemption amount limitation with respect to a single property or multiple properties that is specified in subparagraph (C) of paragraph (1) of subdivision (g) of Section 214, as that section read before January 1, 2019", "", by rfl⟩
def clause1056 : Clause snapshot :=
  ⟨(89, 23), "RTC214.19.20186942", 2, "(2) (A) ",
   .meaning "Qualified\n\t\t\t\t\t\tproperty" .means "property used exclusively for rental housing and related facilities where 90 percent or more of the occupants of the property are lower income households whose rent does not exceed the rent prescribed by Section 50053 of the Health and Safety Code and that qualifies for exemption under Section 214 on the sole basis of this criteria as specified in subparagraph (C) of paragraph (1) of subdivision (g) of Section 214", "", by rfl⟩
def clause1057 : Clause snapshot :=
  ⟨(89, 23), "RTC214.19.20186942", 3, "(B) ",
   .meaning "Qualified property" .excludes "property owned by a limited partnership in which the managing general partner is an eligible nonprofit organization, as described in subparagraph (C) of paragraph (1) of subdivision (g) of Section 214", "", by rfl⟩
def clause1058 : Clause snapshot :=
  ⟨(89, 23), "RTC214.19.20186942", 4, "(3) ",
   .meaning "Qualified taxpayer" .means "a taxpayer subject to the total exemption amount limitation", "", by rfl⟩
def clause1059 : Clause snapshot :=
  ⟨(89, 23), "RTC214.19.20186942", 5, "(4) ",
   .meaning "Qualified claim" .means "a claim for exemption that was filed for a qualified property with the assessor on and after January 1, 2017, and before January 1, 2019, for which the assessor granted a partial exemption", "", by rfl⟩
def clause1060 : Clause snapshot :=
  ⟨(89, 23), "RTC214.19.20186942", 6, "(5) ",
   .meaning "Qualified ad valorem tax in excess of the total exemption amount limitation, and related interest or penalty" .means "that ad valorem tax levied to a qualified taxpayer on qualified property with respect to a single property or multiple\n\t\t\t\t\t\tproperties that does not exceed twenty million dollars ($20,000,000) in assessed value and any interest or penalty imposed with regard to that portion of\n\t\t\t\t\t\tassessed value that was in excess of the assessed value exemption amount limitation", "", by rfl⟩
def clause1061 : Clause snapshot :=
  ⟨(90, 1), "RTC214.20267781", 8, "(i) ",
   .meaning "Occasional use" .means "use of the property on an irregular or intermittent basis by the qualifying owner or any other qualifying organization described in clause (ii) of subparagraph (A) that is incidental to the primary activities of the owner or the other organization", "", by rfl⟩
def clause1062 : Clause snapshot :=
  ⟨(90, 1), "RTC214.20267781", 9, "(ii) ",
   .meaning "Fundraising activities" .means "both activities involving the direct solicitation of money or other\n\t\t\t\t\t\tproperty and the anticipated exchange of goods or services for money between the soliciting organization and the organization or person solicited", "", by rfl⟩
def clause1063 : Clause snapshot :=
  ⟨(90, 1), "RTC214.20267781", 47, "(C) ",
   .meaning "Related facilities" .means "any manager’s units and any and all common area spaces that are included within the physical boundaries of the rental housing development, including, but not limited to, common area space, walkways, balconies, patios, clubhouse space, meeting rooms, laundry facilities, and parking areas,\n\t\t\t\t\t\texcept any portions of the overall development that are nonexempt commercial space", "", by rfl⟩
def clause1064 : Clause snapshot :=
  ⟨(90, 1), "RTC214.20267781", 68, "(B) ",
   .meaning "Related facilities" .means "any manager’s units and all common area spaces that are included within the physical boundaries of the rental housing development, including, but not limited to, common area space, walkways, balconies, patios, clubhouse space, meeting rooms, laundry facilities, and parking areas, except any portions of the overall development that are nonexempt commercial spaces", "", by rfl⟩
def clause1065 : Clause snapshot :=
  ⟨(90, 2), "RTC214.20267781.5", 8, "(i) ",
   .meaning "Occasional use" .means "use of the property on an irregular or intermittent basis by the qualifying owner or any other qualifying organization described in clause (ii) of subparagraph (A) that is incidental to the primary activities of the owner or the other organization", "", by rfl⟩
def clause1066 : Clause snapshot :=
  ⟨(90, 2), "RTC214.20267781.5", 9, "(ii) ",
   .meaning "Fundraising activities" .means "both activities involving the direct solicitation of money or other property and the anticipated exchange of goods or services for money between the soliciting organization and the organization or person solicited", "", by rfl⟩
def clause1067 : Clause snapshot :=
  ⟨(90, 2), "RTC214.20267781.5", 47, "(C) ",
   .meaning "Related facilities" .means "any manager’s units and any and all common area spaces that are included within the physical boundaries of the rental housing development, including, but not limited to, common area space, walkways,\n\t\t\t\t\t\tbalconies, patios, clubhouse space, meeting rooms, laundry facilities, and parking areas, except any portions of the overall development that are nonexempt commercial space", "", by rfl⟩
def clause1068 : Clause snapshot :=
  ⟨(90, 2), "RTC214.20267781.5", 68, "(B) ",
   .meaning "Related facilities" .means "any manager’s units and all common area spaces that are included within the physical boundaries of the rental housing development, including, but not limited to, common area space, walkways, balconies, patios, clubhouse space, meeting rooms, laundry facilities, and parking areas, except any portions of the overall development that are nonexempt commercial spaces", "", by rfl⟩
def clause1069 : Clause snapshot :=
  ⟨(90, 20), "RTC218.2.20104494", 1, "(1) ",
   .meaning "Owner" .includes "a person purchasing the dwelling under a contract of sale or who holds shares or membership in a cooperative housing corporation, which holding is a requisite to the exclusive right of occupancy of a dwelling", "", by rfl⟩
def clause1070 : Clause snapshot :=
  ⟨(90, 21), "RTC218.20237811", 9, "(1) ",
   .meaning "Owner" .includes "a person purchasing the dwelling under a contract of sale or who holds shares or membership in a cooperative housing corporation, which holding is a requisite to the exclusive right of occupancy of a dwelling", "", by rfl⟩
def clause1071 : Clause snapshot :=
  ⟨(90, 22), "RTC218.3.20104615", 1, "(1) ",
   .meaning "Owner" .includes "a person purchasing the dwelling under a contract of sale or who holds shares or membership in a cooperative housing corporation, which holding is a requisite to the exclusive right of occupancy of a dwelling", "", by rfl⟩
def clause1072 : Clause snapshot :=
  ⟨(90, 23), "RTC218.4.20104474", 1, "(1) ",
   .meaning "Owner" .includes "a person purchasing the dwelling under a contract of sale or who holds shares or membership in a cooperative housing corporation, which holding is a requisite to the exclusive right of occupancy of a dwelling", "", by rfl⟩
def clause1073 : Clause snapshot :=
  ⟨(91, 1), "RTC218.6.201024", 1, "(1) ",
   .meaning "Owner" .includes "a person purchasing the dwelling under a contract of sale or who holds shares or membership in a cooperative housing corporation, which holding is a requisite to the exclusive right of occupancy of a dwelling", "", by rfl⟩
def clause1074 : Clause snapshot :=
  ⟨(92, 18), "RTC22000.20262329", 0, "(a) Notwithstanding any other law, for ",
   .period ⟨true, true, .since, ⟨2026, 1, 1⟩, (some (", and ", ⟨2030, 1, 1⟩))⟩, ", there shall be imposed on a taxpayer, a tax equal to 100 percent of any settlement fund payment received by the taxpayer during the taxable year.", by rfl⟩
def clause1075 : Clause snapshot :=
  ⟨(92, 20), "RTC2202.1973358", 0, "",
   .meaning "Ad valorem property taxation" .means "any source of revenue derived from applying a property tax rate to the assessed value of property", "", by rfl⟩
def clause1076 : Clause snapshot :=
  ⟨(92, 21), "RTC2203.1973358", 0, "",
   .meaning "City" .means "any city whether general law or charter, except a city and county", "", by rfl⟩
def clause1077 : Clause snapshot :=
  ⟨(92, 22), "RTC2204.1973358", 0, "",
   .meaning "Classification of property" .means "any enumeration or grouping of property by a statute which results in it being treated differently from other property for purposes of taxation", "", by rfl⟩
def clause1078 : Clause snapshot :=
  ⟨(93, 3), "RTC2208.5.19771135", 0, "",
   .meaning "School district" .means "any school district, community college district, or county superintendent of schools", "", by rfl⟩
def clause1079 : Clause snapshot :=
  ⟨(93, 4), "RTC2209.1975486", 5, "",
   .meaning "Major" .means "either a new treatment facility or an addition to an existing facility, the cost of which is in excess of 20 percent of the cost of replacing the facility", "", by rfl⟩
def clause1080 : Clause snapshot :=
  ⟨(93, 6), "RTC2210.1975486", 0, "",
   .meaning "Law enacted after January 1, 1973," .means "any statute enacted by the Legislature after January 1, 1973", "", by rfl⟩
def clause1081 : Clause snapshot :=
  ⟨(93, 7), "RTC2211.19812428", 0, "",
   .meaning "Local agency" .means "any city, county, special district, authority or other political subdivision of the state", "", by rfl⟩
def clause1082 : Clause snapshot :=
  ⟨(93, 8), "RTC2212.1973358", 0, "",
   .meaning "Percentage change in the cost of living" .means "the percentage change from April 1 of the prior year to April 1 of the current year in the California Consumer Price Index for all items, as determined by the California Department of Industrial Relations", "", by rfl⟩
def clause1083 : Clause snapshot :=
  ⟨(94, 13), "RTC226.198815591", 2, "(1) ",
   .meaning "Qualified computer equipment" .means "all computer equipment of the San Diego Supercomputer Center located on the campus of the University of California, San Diego", "", by rfl⟩
def clause1084 : Clause snapshot :=
  ⟨(95, 1), "RTC2264.1973358", 4, "(1) ",
   .meaning "Receivable property tax revenue" .means "the amount of revenue from ad valorem property taxation which a district would have received in any fiscal year if the district’s ad valorem property taxes for such year had been collected for all taxable property within the district, without regard to delinquencies, penalties or other modifications or adjustments", "", by rfl⟩
def clause1085 : Clause snapshot :=
  ⟨(96, 15), "RTC23.1939154", 0, "",
   .meaning "Assessee" .means "the person to whom property or a tax is assessed", "", by rfl⟩
def clause1086 : Clause snapshot :=
  ⟨(96, 16), "RTC230.20006012", 7, "(1) ",
   .meaning "Wooden vessel of historical significance" .means "any wooden vessel that is a refurbished original, wooden inland waters vessel of 47 feet or larger, built in California during or prior to 1910, that continuously thereafter has remained in California waters, and that has been designated a California State Historical Landmark", "", by rfl⟩
def clause1087 : Clause snapshot :=
  ⟨(96, 16), "RTC230.20006012", 8, "(2) ",
   .meaning "Regularly open to the public" .means "that the museum was open to the public not less than 20 hours per week for not less than 35 weeks of the 12-month period immediately preceding the lien date for the year for which the exemption is claimed", "", by rfl⟩
def clause1088 : Clause snapshot :=
  ⟨(96, 22), "RTC23031.1984193116", 0, "",
   .meaning "Franchise Tax Board" .means "the Franchise Tax Board described in Part 10 (commencing with Section 15700) of Division 3 of Title 2 of the Government Code", "", by rfl⟩
def clause1089 : Clause snapshot :=
  ⟨(96, 22), "RTC23031.1984193116", 1, "",
   .meaning "Board" .means "the State Board of Equalization", "", by rfl⟩
def clause1090 : Clause snapshot :=
  ⟨(96, 23), "RTC23032.1949557", 0, "",
   .meaning "Fiscal year" .means "an accounting period of twelve months or less ending on the last day of any month other than December", "", by rfl⟩
def clause1091 : Clause snapshot :=
  ⟨(97, 1), "RTC23034.1961485", 0, "",
   .meaning "State" .includes "the District of Columbia, and the possessions of the United States", "", by rfl⟩
def clause1092 : Clause snapshot :=
  ⟨(97, 2), "RTC23035.195171", 0, "",
   .meaning "Counsel for the Franchise Tax Board" .means "attorney or attorneys appointed or employed by the Franchise Tax Board and acting subject to the approval and under the supervision of the Attorney General", "", by rfl⟩
def clause1093 : Clause snapshot :=
  ⟨(97, 4), "RTC23036.2.2009176", 0, "(a) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, for each ",
   .period ⟨false, true, .since, ⟨2008, 1, 1⟩, (some (", and ", ⟨2010, 1, 1⟩))⟩, ", the total of all credits otherwise allowable under any provision of Chapter 3.5 (commencing with Section 23604) including the carryover of any credit under a former provision of that chapter, for the taxable year shall not reduce the “tax” (as defined in Section 23036) below the applicable amount.", by rfl⟩
def clause1094 : Clause snapshot :=
  ⟨(97, 5), "RTC23036.202511965", 16, "(5) For ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", the credit allowed by Section 23698.1.", by rfl⟩
def clause1095 : Clause snapshot :=
  ⟨(97, 5), "RTC23036.202511965", 17, "(6) For ",
   .period ⟨true, true, .since, ⟨2027, 1, 1⟩, none⟩, ", the credit allowed by Section 23036.5.", by rfl⟩
def clause1096 : Clause snapshot :=
  ⟨(97, 5), "RTC23036.202511965", 38, "(R) For ",
   .period ⟨true, true, .since, ⟨2011, 1, 1⟩, none⟩, ", the credit allowed by Section 23685 (relating to qualified motion\n\t\t\t\t  pictures).", by rfl⟩
def clause1097 : Clause snapshot :=
  ⟨(97, 5), "RTC23036.202511965", 39, "(S) For ",
   .period ⟨true, true, .since, ⟨2014, 1, 1⟩, none⟩, ", the credit allowed by Section 23689 (relating to GO-Biz California Competes Credit).", by rfl⟩
def clause1098 : Clause snapshot :=
  ⟨(97, 5), "RTC23036.202511965", 40, "(T) For ",
   .period ⟨true, true, .since, ⟨2016, 1, 1⟩, none⟩, ", the credit allowed by Section 23695 (relating to qualified motion pictures).", by rfl⟩
def clause1099 : Clause snapshot :=
  ⟨(97, 5), "RTC23036.202511965", 41, "(U) For ",
   .period ⟨true, true, .since, ⟨2014, 1, 1⟩, none⟩, ", the credit allowed by Section 23686 (relating to the College Access Tax Credit Fund).", by rfl⟩
def clause1100 : Clause snapshot :=
  ⟨(97, 5), "RTC23036.202511965", 42, "(V) For ",
   .period ⟨true, true, .since, ⟨2017, 1, 1⟩, none⟩, ", the credit allowed by Section 23687 (relating to the College Access Tax Credit Fund).", by rfl⟩
def clause1101 : Clause snapshot :=
  ⟨(97, 5), "RTC23036.202511965", 43, "(W) For ",
   .period ⟨true, true, .since, ⟨2020, 1, 1⟩, (some (", and ", ⟨2031, 1, 1⟩))⟩, ", the credit allowed\n\t\t\t\t  by Section 23636 (relating to the new advanced strategic aircraft credit).", by rfl⟩
def clause1102 : Clause snapshot :=
  ⟨(97, 5), "RTC23036.202511965", 44, "(X) For ",
   .period ⟨true, true, .since, ⟨2020, 1, 1⟩, none⟩, ", the credit allowed by Section 23698 (relating to the California Motion Picture and Television Production Credit).", by rfl⟩
def clause1103 : Clause snapshot :=
  ⟨(97, 5), "RTC23036.202511965", 45, "(Y) For ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", the credit allowed by Section 23698.1 (relating to the California Motion Picture and Television Production Credit).", by rfl⟩
def clause1104 : Clause snapshot :=
  ⟨(97, 5), "RTC23036.202511965", 46, "(Z) For ",
   .period ⟨true, true, .since, ⟨2027, 1, 1⟩, none⟩, ", the credit allowed by Section 23036.5.", by rfl⟩
def clause1105 : Clause snapshot :=
  ⟨(97, 5), "RTC23036.202511965", 47, "(AA) For ",
   .period ⟨true, true, .since, ⟨2026, 1, 1⟩, (some (", and ", ⟨2036, 1, 1⟩))⟩, ", the credit allowed by Section 23640 (relating to eligible\n\t\t\t\t  transmission projects).", by rfl⟩
def clause1106 : Clause snapshot :=
  ⟨(97, 5), "RTC23036.202511965", 60, "(1) ",
   .window "The amendments to subdivision (c)" .operativeYearsFrom ⟨2025, 1, 1⟩, "", by rfl⟩
def clause1107 : Clause snapshot :=
  ⟨(97, 5), "RTC23036.202511965", 61, "(2) ",
   .window "The amendments to subparagraph (X) of paragraph (1) of subdivision (d)" .operativeYearsFrom ⟨2020, 1, 1⟩, "", by rfl⟩
def clause1108 : Clause snapshot :=
  ⟨(97, 5), "RTC23036.202511965", 62, "(3) ",
   .window "The amendments to subparagraph (Y) of paragraph (1) of subdivision (d)" .operativeYearsFrom ⟨2025, 1, 1⟩, "", by rfl⟩
def clause1109 : Clause snapshot :=
  ⟨(97, 6), "RTC23036.3.2022316", 0, "(a) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, except as provided in subdivision (d), for taxpayers not required to be included in a combined report under Section 25101 or 25110, or taxpayers not authorized to be included in a combined report under Section 25101.15, for each ",
   .period ⟨false, true, .since, ⟨2020, 1, 1⟩, (some (", and ", ⟨2022, 1, 1⟩))⟩, ", the total of all credits otherwise allowable under any provision of Chapter 3.5 (commencing with Section 23604) including the carryover of any credit under a former provision of that chapter, for the taxable year shall not reduce the “tax,” as defined in Section 23036, by more than five million dollars ($5,000,000).", by rfl⟩
def clause1110 : Clause snapshot :=
  ⟨(97, 6), "RTC23036.3.2022316", 1, "(b) Notwithstanding any provision of\n\t\t\t\t  this part or Part 10.2 (commencing with Section 18401) to the contrary, except as provided in subdivision (d), for taxpayers required to be included in a combined report under Section 25101 or 25110, or taxpayers authorized to be included in a combined report under Section 25101.15, for each ",
   .period ⟨false, true, .since, ⟨2020, 1, 1⟩, (some (", and ", ⟨2022, 1, 1⟩))⟩, ", the total of all credits otherwise allowable under any provision of Chapter 3.5 (commencing with Section 23604), including the carryover of any credit under a former provision of that chapter, by all members of the combined report shall not reduce the aggregate amount of “tax,” as defined in Section 23036, of all members of the combined report by more than five-million-dollars ($5,000,000).", by rfl⟩
def clause1111 : Clause snapshot :=
  ⟨(97, 6), "RTC23036.3.2022316", 7, "(h) ",
   .window "The amendments made to this section by the act adding this subdivision" .operativeYearsFrom ⟨2022, 1, 1⟩, "", by rfl⟩
def clause1112 : Clause snapshot :=
  ⟨(97, 7), "RTC23036.4.20263446", 0, "(a) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, except as provided in subdivision (d), for taxpayers not required to be included in a combined report under Section 25101 or 25110, or taxpayers not authorized to be included in a combined report under Section 25101.15, for each ",
   .period ⟨false, true, .since, ⟨2024, 1, 1⟩, (some (", and ", ⟨2030, 1, 1⟩))⟩, ", the total of all credits otherwise allowable under any provision of Chapter 3.5 (commencing with Section 23604), including the carryover of any credit under a former provision of that chapter, for the taxable year shall not reduce the “tax,” as defined in Section 23036, by more than five million dollars ($5,000,000).", by rfl⟩
def clause1113 : Clause snapshot :=
  ⟨(97, 7), "RTC23036.4.20263446", 1, "(b) Notwithstanding any provision\n\t\t\t\t\t\tof this part or Part 10.2 (commencing with Section 18401) to the contrary, except as provided in subdivision (d), for taxpayers required to be included in a combined report under Section 25101 or 25110, or taxpayers authorized to be included in a combined report under Section 25101.15, for each ",
   .period ⟨false, true, .since, ⟨2024, 1, 1⟩, (some (", and ", ⟨2030, 1, 1⟩))⟩, ", the total of all credits otherwise allowable under any provision of Chapter 3.5 (commencing with Section 23604), including the carryover of any credit under a former provision of that chapter, by all members of the combined report shall not reduce the aggregate amount of “tax,” as defined in Section 23036, of all members of the combined report by more than five million dollars ($5,000,000).", by rfl⟩
def clause1114 : Clause snapshot :=
  ⟨(97, 7), "RTC23036.4.20263446", 5, "(f) Notwithstanding the operative date in subdivision (a), for ",
   .period ⟨true, true, .since, ⟨2027, 1, 1⟩, none⟩, ", if an election is made pursuant to subdivision (k) of Section 23698.1, both the credit allowed against the “tax” under clause (i) of subparagraph (A) of paragraph (3) of subdivision (k) of\n\t\t\t\t\t\tSection 23698.1 and the annual refundable amount calculated under subdivision (k) of Section 23698.1 shall not be included in the limitation set forth in subdivisions (a) and (b).", by rfl⟩
def clause1115 : Clause snapshot :=
  ⟨(97, 7), "RTC23036.4.20263446", 6, "(g) For ",
   .period ⟨true, true, .since, ⟨2027, 1, 1⟩, none⟩, ", any credit, or portion thereof, sold pursuant to paragraph (1) of subdivision (c) of Section 17053.95, 17053.98, or 17053.98.1, paragraph (3) of subdivision (c) of Section 23695 or 23698, or paragraph (2) of subdivision (c) of Section 23698.1, is not included in the limitation set forth in subdivision (a) or (b).", by rfl⟩
def clause1116 : Clause snapshot :=
  ⟨(97, 7), "RTC23036.4.20263446", 9, "(j) For taxpayers that make the election under subdivision (k) of Section 23698.1, any amount of refundable credits pursuant to that subdivision over the five-million-dollar ($5,000,000) limitation under this section shall be allowed in the first ",
   .period ⟨false, true, .since, ⟨2027, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1117 : Clause snapshot :=
  ⟨(97, 7), "RTC23036.4.20263446", 12, "(m) ",
   .window "The amendments made to this section by the act adding this subdivision" .operativeYearsFrom ⟨2027, 1, 1⟩, "", by rfl⟩
def clause1118 : Clause snapshot :=
  ⟨(97, 8), "RTC23036.5.20262331", 0, "(a) (1) For ",
   .period ⟨true, true, .since, ⟨2024, 1, 1⟩, (some (", and ", ⟨2030, 1, 1⟩))⟩, ", a taxpayer may make an election to receive an annual refundable credit amount of qualified credits for each taxable year to be allowed pursuant to paragraph (2).", by rfl⟩
def clause1119 : Clause snapshot :=
  ⟨(97, 8), "RTC23036.5.20262331", 3, "(1) ",
   .meaning "Annual refundable credit amount" .means "20 percent of the\n\t\t\t\t\t\tcredit amount for the taxable year", "", by rfl⟩
def clause1120 : Clause snapshot :=
  ⟨(97, 8), "RTC23036.5.20262331", 9, "(4) ",
   .meaning "Refundable period" .means "the first five consecutive taxable years beginning the third taxable year after the taxable year that the taxpayer makes an election under this section", "", by rfl⟩
def clause1121 : Clause snapshot :=
  ⟨(97, 8), "RTC23036.5.20262331", 12, "(1) The taxpayer may make an election for each ",
   .period ⟨false, true, .since, ⟨2024, 1, 1⟩, (some (", and ", ⟨2030, 1, 1⟩))⟩, ".", by rfl⟩
def clause1122 : Clause snapshot :=
  ⟨(97, 8), "RTC23036.5.20262331", 21, "(g) ",
   .window "This section" .ends ⟨2037, 12, 1⟩, "", by rfl⟩
def clause1123 : Clause snapshot :=
  ⟨(97, 9), "RTC23036.6.20263447", 0, "(a) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, except as provided in subdivision (d), for taxpayers not required to be included in a combined report under Section 25101 or 25110, or taxpayers not authorized to be included in a combined report under Section 25101.15, for each ",
   .period ⟨false, true, .since, ⟨2030, 1, 1⟩, none⟩, ", the total of all credits otherwise allowable under any provision of Chapter 3.5 (commencing with Section 23608), including the carryover of any credit under a former provision of that chapter, for the taxable year shall not reduce the “tax,” as defined in Section 23036, by more than 70 percent or five million dollars ($5,000,000), whichever is greater.", by rfl⟩
def clause1124 : Clause snapshot :=
  ⟨(97, 9), "RTC23036.6.20263447", 1, "(b) Notwithstanding any\n\t\t\t\t\t\tprovision of this part or Part 10.2 (commencing with Section 18401) to the contrary, except as provided in subdivision (d), for taxpayers required to be included in a combined report under Section 25101 or 25110, or taxpayers authorized to be included in a combined report under Section 25101.15, for each ",
   .period ⟨false, true, .since, ⟨2030, 1, 1⟩, none⟩, ", the total of all credits otherwise allowable under any provision of Chapter 3.5 (commencing with Section 23608), including the carryover of any credit under a former provision of that chapter, by all members of the combined report shall not reduce the aggregate amount of “tax,” as defined in Section 23036, of all members of the combined report by more than 70 percent or five million dollars ($5,000,000), whichever is greater.", by rfl⟩
def clause1125 : Clause snapshot :=
  ⟨(97, 11), "RTC23038.20143252", 0, "(a) ",
   .meaning "Corporation" .includes "every corporation except corporations expressly exempt from the tax by this part or the Constitution of this state", "", by rfl⟩
def clause1126 : Clause snapshot :=
  ⟨(97, 11), "RTC23038.20143252", 1, "(b) (1) For the purposes of the tax imposed under Chapter 3 (commencing with Section 23501), “corporation” also includes associations (including nonprofit associations that\n\t\t\t\t\t\tperform services, borrow money or own property), other than banking associations, and Massachusetts or business trusts. For the purposes of this part, a Massachusetts or business trust includes every business organization consisting essentially of an arrangement whereby property is conveyed to one, or more than one, trustee for purposes other than the mere conservation of assets, collecting and disbursing of fixed or periodic income, or the securing of an obligation. This paragraph shall apply for income or ",
   .period ⟨true, true, .before, ⟨1997, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1127 : Clause snapshot :=
  ⟨(97, 11), "RTC23038.20143252", 10, "",
   .meaning "Corporation" .includes "any professional corporation incorporated pursuant to Part 4 (commencing with Section 13400) of Division 3 of Title 1 of the Corporations Code", "", by rfl⟩
def clause1128 : Clause snapshot :=
  ⟨(97, 12), "RTC23038.5.20023534", 0, "(a) ",
   .irc "7704" "certain publicly traded partnerships treated as corporations" .exceptOtherwise, "", by rfl⟩
def clause1129 : Clause snapshot :=
  ⟨(97, 12), "RTC23038.5.20023534", 4, "(B) Section 7704(a) of the Internal Revenue Code has not applied (and without regard to Section 7704(c)(1) of the Internal Revenue Code would not have applied) to that partnership for all prior ",
   .period ⟨true, true, .after, ⟨1987, 12, 31⟩, (some (", and ", ⟨1998, 1, 1⟩))⟩, ".", by rfl⟩
def clause1130 : Clause snapshot :=
  ⟨(97, 12), "RTC23038.5.20023534", 9, "(3) (A) There is hereby imposed for each ",
   .period ⟨false, true, .since, ⟨1998, 1, 1⟩, none⟩, ", on the gross income of each electing 1987 partnership a tax equal to 1 percent of that partnership’s gross income from all sources reportable to this state, taking into account Section 25101 and any election under Section 25110, attributable to the active conduct of trades and businesses by the partnership.", by rfl⟩
def clause1131 : Clause snapshot :=
  ⟨(97, 12), "RTC23038.5.20023534", 14, "(c) ",
   .window "The amendment made to this section by the act adding this subdivision" .yearsFrom ⟨1998, 1, 1⟩, "", by rfl⟩
def clause1132 : Clause snapshot :=
  ⟨(97, 14), "RTC23040.1.200154323", 7, "(1) ",
   .meaning "Alien corporation" .means "a corporation organized under the laws of a country, or any political subdivision thereof, other than the United States", "", by rfl⟩
def clause1133 : Clause snapshot :=
  ⟨(97, 14), "RTC23040.1.200154323", 8, "(2) ",
   .meaning "Dealer in stocks or securities" .means "a dealer in stocks or securities for purposes of Section 864(b)(2)(A)(ii) of the Internal Revenue Code", "", by rfl⟩
def clause1134 : Clause snapshot :=
  ⟨(97, 14), "RTC23040.1.200154323", 22, "(B) ",
   .meaning "Qualifying investment securities" .excludes "an interest in a partnership unless that partnership is itself an investment\n\t\t\t\t\t\tpartnership", "", by rfl⟩
def clause1135 : Clause snapshot :=
  ⟨(97, 14), "RTC23040.1.200154323", 24, "(e) ",
   .window "The amendments made to this section by the act adding this subdivision" .yearsFrom ⟨1999, 1, 1⟩, "", by rfl⟩
def clause1136 : Clause snapshot :=
  ⟨(97, 17), "RTC23042.200086242", 0, "(a) For taxable years beginning prior to January 1, 2000, and the first ",
   .period ⟨false, true, .since, ⟨2000, 1, 1⟩, none⟩, ", “income year” means:", by rfl⟩
def clause1137 : Clause snapshot :=
  ⟨(97, 22), "RTC23045.20101455", 1, "(a) ",
   .irc "7702" "life insurance contract defined" .exceptOtherwise, "", by rfl⟩
def clause1138 : Clause snapshot :=
  ⟨(97, 22), "RTC23045.20101455", 3, "(c) (1) ",
   .irc "7702B" "treatment of qualified long-term care insurance" .exceptOtherwise, "", by rfl⟩
def clause1139 : Clause snapshot :=
  ⟨(98, 3), "RTC23046.199387734", 0, "",
   .irc "7701(a)(46)" "determination of whether there is a collective bargaining agreement" .exceptOtherwise, "", by rfl⟩
def clause1140 : Clause snapshot :=
  ⟨(98, 4), "RTC23046.5.20101456", 0, "(a) ",
   .irc "7701(n)" "convention or association of churches" .exceptOtherwise, "", by rfl⟩
def clause1141 : Clause snapshot :=
  ⟨(98, 7), "RTC23049.1.199111743", 0, "",
   .irc "64" "the definition of ordinary income" .shall, "", by rfl⟩
def clause1142 : Clause snapshot :=
  ⟨(98, 8), "RTC23049.199387736", 0, "",
   .irc "7701(h)" "motor vehicle operating leases" .exceptOtherwise, "", by rfl⟩
def clause1143 : Clause snapshot :=
  ⟨(98, 9), "RTC23049.2.199111744", 0, "",
   .irc "65" "the definition of ordinary loss" .shall, "", by rfl⟩
def clause1144 : Clause snapshot :=
  ⟨(98, 13), "RTC23051.5.202623633", 12, "(c) (1) The provisions contained in Sections 41 to 44, inclusive, and Section 172 of the Tax\n\t\t\t\t\t\tReform Act of 1984 (Public Law 98-369), relating to treatment of debt instruments, is not applicable for ",
   .period ⟨true, true, .before, ⟨1987, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1145 : Clause snapshot :=
  ⟨(98, 13), "RTC23051.5.202623633", 13, "(2) The provisions contained in Public Law 99-121, relating to the treatment of debt instruments, is not applicable for ",
   .period ⟨true, true, .before, ⟨1987, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1146 : Clause snapshot :=
  ⟨(98, 14), "RTC23051.7.200154324", 4, "(2) Any adjustments to basis for ",
   .period ⟨true, true, .since, ⟨1987, 1, 1⟩, none⟩, ", shall be computed under the applicable provisions of the act adding this section to the code.", by rfl⟩
def clause1147 : Clause snapshot :=
  ⟨(99, 4), "RTC231.200347112", 18, "",
   .meaning "Uniquely of a governmental character" .means "the property, except hospitals, water systems, waste water facilities, golf courses, and toll bridges, is not intended to produce income or revenue in the form of rents or admission, user or service fees, or charges", "", by rfl⟩
def clause1148 : Clause snapshot :=
  ⟨(99, 5), "RTC23101.20123", 0, "(a) ",
   .meaning "Doing business" .means "actively engaging in any transaction for the purpose of financial or pecuniary gain or profit", "", by rfl⟩
def clause1149 : Clause snapshot :=
  ⟨(99, 5), "RTC23101.20123", 1, "(b) For ",
   .period ⟨true, true, .since, ⟨2011, 1, 1⟩, none⟩, ", a taxpayer is doing business in this state for a taxable year if any of the following conditions has been satisfied:", by rfl⟩
def clause1150 : Clause snapshot :=
  ⟨(99, 6), "RTC23101.5.199387737.5", 11, "(g) ",
   .window "This section" .startsOn ⟨1994, 1, 1⟩, "", by rfl⟩
def clause1151 : Clause snapshot :=
  ⟨(99, 11), "RTC23151.1.200086248", 3, "(c) (1) With respect to ",
   .period ⟨true, true, .after, ⟨1972, 12, 31⟩, (some (", and ", ⟨2000, 1, 1⟩))⟩, ", other than the year of commencement described in subdivision (a) or (b) or the year of cessation described in subdivision (d), the tax for that taxable year shall be according to or measured by its net income for the next preceding taxable year, to be computed at the rate prescribed in\n\t\t\t\t\t\tSection 23151.", by rfl⟩
def clause1152 : Clause snapshot :=
  ⟨(99, 11), "RTC23151.1.200086248", 4, "(2) With respect to ",
   .period ⟨true, true, .since, ⟨2000, 1, 1⟩, none⟩, ", (other than the first taxable year beginning on or after that date), the tax for the taxable year (including the taxable year of commencement and the taxable year of cessation) shall be according to or measured by its net income for the taxable year to be computed at the rate prescribed in Section 23151.", by rfl⟩
def clause1153 : Clause snapshot :=
  ⟨(99, 11), "RTC23151.1.200086248", 5, "(d) With respect to corporations which cease doing business in a ",
   .period ⟨false, true, .after, ⟨1972, 12, 31⟩, (some (", and ", ⟨2000, 1, 1⟩))⟩, ", other than those described in subdivision (b), the tax for the taxable year of cessation shall be:", by rfl⟩
def clause1154 : Clause snapshot :=
  ⟨(99, 13), "RTC23151.2015303484", 5, "(f) (1) For the first ",
   .period ⟨false, true, .since, ⟨2000, 1, 1⟩, none⟩, ", the tax imposed under this section shall be the sum of both of the following:", by rfl⟩
def clause1155 : Clause snapshot :=
  ⟨(99, 13), "RTC23151.2015303484", 7, "(B) A tax according to or measured by net income, to be computed at the rate of 8.84 percent upon the basis of the net income for the first ",
   .period ⟨false, true, .since, ⟨2000, 1, 1⟩, none⟩, ", but not less than the minimum tax specified in Section 23153.", by rfl⟩
def clause1156 : Clause snapshot :=
  ⟨(99, 13), "RTC23151.2015303484", 8, "(2) Except as provided in paragraph (1), for ",
   .period ⟨true, true, .since, ⟨2000, 1, 1⟩, none⟩, ", the tax imposed under this section shall be a tax according to or measured by net income, to be computed at the rate of 8.84 percent upon the basis of the net income for that taxable year, but not less than the minimum tax specified in Section 23153.", by rfl⟩
def clause1157 : Clause snapshot :=
  ⟨(99, 14), "RTC23153.20194212", 13, "(e) Notwithstanding subdivision (a), for ",
   .period ⟨true, true, .since, ⟨1999, 1, 1⟩, (some (", and ", ⟨2000, 1, 1⟩))⟩, ", every “qualified new corporation” shall pay annually to the state a minimum franchise tax of five hundred dollars ($500) for the second taxable year. This subdivision shall apply to any corporation that is a qualified new corporation and is incorporated on or after January 1, 1999, and before January 1, 2000.", by rfl⟩
def clause1158 : Clause snapshot :=
  ⟨(99, 14), "RTC23153.20194212", 15, "(2) ",
   .meaning "Gross receipts, less returns and allowances reportable to this state," .means "the sum of the gross receipts from the\n\t\t\t\t\t\tproduction of business income, as defined in subdivision (a) of Section 25120, and the gross receipts from the production of nonbusiness income, as defined in subdivision (d) of Section 25120", "", by rfl⟩
def clause1159 : Clause snapshot :=
  ⟨(99, 14), "RTC23153.20194212", 18, "(5) For any ",
   .period ⟨false, true, .since, ⟨1999, 1, 1⟩, (some (", and ", ⟨2000, 1, 1⟩))⟩, ", if a corporation has qualified to pay five hundred dollars ($500) for the second\n\t\t\t\t\t\ttaxable year under this subdivision, but in its second taxable year, the corporation’s gross receipts, as determined under paragraphs (1) and (2), exceed one million dollars ($1,000,000), an additional tax in the amount equal to three hundred dollars ($300) for the second taxable year shall be due and payable by the corporation on the due date of its return, without regard to extension, for that year.", by rfl⟩
def clause1160 : Clause snapshot :=
  ⟨(99, 14), "RTC23153.20194212", 24, "(i) (1) Notwithstanding subdivision (a), for ",
   .period ⟨true, true, .since, ⟨2020, 1, 1⟩, none⟩, ", a corporation that is a small business solely owned by a deployed member of the United States Armed Forces shall not be subject to the minimum franchise tax for any taxable year the owner is deployed and the corporation operates at a loss or ceases operation.", by rfl⟩
def clause1161 : Clause snapshot :=
  ⟨(99, 14), "RTC23153.20194212", 30, "(B) ",
   .meaning "Operates at a loss" .means "negative net income as defined in Section 24341", "", by rfl⟩
def clause1162 : Clause snapshot :=
  ⟨(99, 14), "RTC23153.20194212", 31, "(C) ",
   .meaning "Small business" .means "a corporation with total\n\t\t\t\t\t\tincome from all sources derived from, or attributable to, the state of two hundred fifty thousand dollars ($250,000) or less", "", by rfl⟩
def clause1163 : Clause snapshot :=
  ⟨(99, 14), "RTC23153.20194212", 32, "(4) This subdivision shall become inoperative for ",
   .period ⟨true, true, .since, ⟨2030, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1164 : Clause snapshot :=
  ⟨(99, 18), "RTC23181.200086251", 7, "(f) (1) For the first ",
   .period ⟨false, true, .since, ⟨2000, 1, 1⟩, none⟩, ", the tax imposed under this section shall be the sum of both of the following:", by rfl⟩
def clause1165 : Clause snapshot :=
  ⟨(99, 18), "RTC23181.200086251", 9, "(B) A tax according to or measured by net income, to be computed at the rate provided under Section 23186 upon the basis of the net income for the first ",
   .period ⟨false, true, .since, ⟨2000, 1, 1⟩, none⟩, ", but not less than the minimum tax specified in Section 23153.", by rfl⟩
def clause1166 : Clause snapshot :=
  ⟨(99, 18), "RTC23181.200086251", 10, "(2) Except as provided in paragraph (1), for ",
   .period ⟨true, true, .since, ⟨2000, 1, 1⟩, none⟩, ", the tax imposed under this section shall be a tax according to or measured by net income, to be computed at the rate provided under Section 23186 upon the basis of the net income for that taxable year, but not less than the minimum tax specified in Section 23153.", by rfl⟩
def clause1167 : Clause snapshot :=
  ⟨(99, 20), "RTC23183.1.200086253", 2, "(b) (1) With respect to ",
   .period ⟨true, true, .before, ⟨2000, 1, 1⟩, none⟩, ", other than the year of commencement described in subdivision (a) or the year of cessation described in subdivision (c), a tax according to or measured by its net income, to be computed at the rate prescribed in Section 23186 upon the basis of its net income for the next preceding income year.", by rfl⟩
def clause1168 : Clause snapshot :=
  ⟨(99, 20), "RTC23183.1.200086253", 3, "(2) With respect to ",
   .period ⟨true, true, .since, ⟨2000, 1, 1⟩, none⟩, " (other than the first taxable year beginning on or after that date), the tax for the taxable year (including the taxable year of commencement and the taxable year of cessation) shall be a tax according to or measured by its net income, to be computed at the rate prescribed in Section 23186 upon the basis of its net income for the taxable year.", by rfl⟩
def clause1169 : Clause snapshot :=
  ⟨(99, 20), "RTC23183.1.200086253", 4, "(c) With respect to financial corporations, which cease doing business in a ",
   .period ⟨false, true, .before, ⟨2000, 1, 1⟩, none⟩, ", other than those described in subdivision (a), the tax for the taxable year of cessation shall be:", by rfl⟩
def clause1170 : Clause snapshot :=
  ⟨(99, 22), "RTC23183.200086252", 0, "(a) For ",
   .period ⟨true, true, .before, ⟨2000, 1, 1⟩, none⟩, ", an annual tax is hereby imposed upon every financial corporation doing business within the limits of this state and taxable under the provisions of Section 27 of Article XIII of the Constitution of this state, for the privilege of exercising its corporate franchises within this state, according to or measured by its net income, upon the basis of its net income for the next preceding income year at the rate provided under Section 23186.", by rfl⟩
def clause1171 : Clause snapshot :=
  ⟨(99, 22), "RTC23183.200086252", 2, "(c) (1) For the first ",
   .period ⟨false, true, .since, ⟨2000, 1, 1⟩, none⟩, ", the tax imposed under this section shall be the sum of both of the following:", by rfl⟩
def clause1172 : Clause snapshot :=
  ⟨(99, 22), "RTC23183.200086252", 4, "(B) A tax according to or measured by net income, to be computed at the rate provided\n\t\t\t\t\t\tunder Section 23186 upon the basis of the net income for the first ",
   .period ⟨false, true, .since, ⟨2000, 1, 1⟩, none⟩, ", but not less than the minimum tax specified in Section 23153.", by rfl⟩
def clause1173 : Clause snapshot :=
  ⟨(99, 22), "RTC23183.200086252", 5, "(2) Except as provided in paragraph (1), for ",
   .period ⟨true, true, .since, ⟨2000, 1, 1⟩, none⟩, ", the tax imposed under this section shall be a tax according to or measured by net income, to be computed at the rate provided under Section 23186 upon the basis of the net income for that taxable year, but not less than the minimum tax specified in Section 23153.", by rfl⟩
def clause1174 : Clause snapshot :=
  ⟨(99, 23), "RTC23186.200086255", 0, "For ",
   .period ⟨true, false, .since, ⟨1995, 12, 31⟩, none⟩, ", the rate of tax on banks and financial corporations shall be the rate of tax specified in Section 23151, plus 2 percent.", by rfl⟩
def clause1175 : Clause snapshot :=
  ⟨(100, 20), "RTC23281.20163484", 6, "(d) ",
   .window "The amendments made to this section by the act adding this subdivision" .yearsFrom ⟨2016, 1, 1⟩, "", by rfl⟩
def clause1176 : Clause snapshot :=
  ⟨(102, 4), "RTC23453.202523177", 3, "(d) ",
   .irc "53(e)" "the application to applicable corporations" .shallNot, "", by rfl⟩
def clause1177 : Clause snapshot :=
  ⟨(102, 5), "RTC23455.202523178", 19, "(d) The rate of 7 percent prescribed in subdivision (a) shall be 6.65 percent for any ",
   .period ⟨false, true, .since, ⟨1997, 1, 1⟩, none⟩, ". The change in rate provided in this subdivision shall be made without proration otherwise required by Section 24251.", by rfl⟩
def clause1178 : Clause snapshot :=
  ⟨(102, 6), "RTC23455.5.199832264", 0, "",
   .irc "55(e)" "exemption for small corporations" .shallNot, "", by rfl⟩
def clause1179 : Clause snapshot :=
  ⟨(102, 7), "RTC23456.202523179", 1, "(a) (1) Section 56(a)(2) of the Internal Revenue Code, relating to mining exploration and development costs, shall apply only to expenses incurred during ",
   .period ⟨true, true, .since, ⟨1988, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1180 : Clause snapshot :=
  ⟨(102, 7), "RTC23456.202523179", 11, "(A) Taking into account the adjusted basis of that property (as determined for purposes of computing alternative minimum taxable income) as of the close of the last ",
   .period ⟨false, true, .before, ⟨1990, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1181 : Clause snapshot :=
  ⟨(102, 7), "RTC23456.202523179", 13, "(3) ",
   .window "The amendments made to paragraph (2) by the act adding this paragraph" .yearsFrom ⟨1990, 1, 1⟩, "", by rfl⟩
def clause1182 : Clause snapshot :=
  ⟨(102, 7), "RTC23456.202523179", 14, "(4) The last sentence of Section 56(g)(4)(A)(i) of the Internal Revenue Code, shall not apply to ",
   .period ⟨true, true, .before, ⟨1998, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1183 : Clause snapshot :=
  ⟨(102, 7), "RTC23456.202523179", 17, "(ii) For each ",
   .period ⟨false, true, .since, ⟨1990, 1, 1⟩, none⟩, ", a deduction shall be allowed for amounts allowable as a deduction to a credit union for purposes of the regular tax under Section 24405.", by rfl⟩
def clause1184 : Clause snapshot :=
  ⟨(102, 7), "RTC23456.202523179", 21, "(2) Section 56(g)(4)(D)(ii) of the Internal Revenue Code is modified to specify that Sections 24364 and 24407 shall not apply to expenditures paid or incurred in ",
   .period ⟨true, true, .since, ⟨1990, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1185 : Clause snapshot :=
  ⟨(102, 8), "RTC23456.5.202523182", 0, "",
   .irc "56A" "adjusted financial statement income" .shallNot, "", by rfl⟩
def clause1186 : Clause snapshot :=
  ⟨(102, 18), "RTC23608.200086268", 0, "(a) In the case of a taxpayer who transports any agricultural product donated in accordance with Chapter 5 (commencing with Section 58501) of Part 1 of Division 21 of the Food and Agricultural Code, for ",
   .period ⟨true, true, .since, ⟨1996, 1, 1⟩, none⟩, ", there shall be allowed as a credit against the “tax” (as defined by Section 23036), an amount equal to 50 percent of the transportation costs paid or incurred by the taxpayer in connection with the transportation of that donated agricultural product.", by rfl⟩
def clause1187 : Clause snapshot :=
  ⟨(102, 19), "RTC23609.202623634", 0, "For each ",
   .period ⟨false, true, .since, ⟨1987, 1, 1⟩, none⟩, ", there shall be allowed as a credit against the “tax” (as defined by Section 23036) an amount determined in accordance with Section 41 of the Internal Revenue Code, relating to credit for increasing research activities, except as follows:", by rfl⟩
def clause1188 : Clause snapshot :=
  ⟨(102, 19), "RTC23609.202623634", 1, "(a) For each ",
   .period ⟨false, true, .before, ⟨1997, 1, 1⟩, none⟩, ", both of the following modifications shall apply:", by rfl⟩
def clause1189 : Clause snapshot :=
  ⟨(102, 19), "RTC23609.202623634", 4, "(b) (1) For each ",
   .period ⟨false, true, .since, ⟨1997, 1, 1⟩, (some (", and ", ⟨1999, 1, 1⟩))⟩, ", both of the following modifications shall apply:", by rfl⟩
def clause1190 : Clause snapshot :=
  ⟨(102, 19), "RTC23609.202623634", 7, "(2) For each ",
   .period ⟨false, true, .since, ⟨1999, 1, 1⟩, (some (", and ", ⟨2000, 1, 1⟩))⟩, ", both of the following shall apply:", by rfl⟩
def clause1191 : Clause snapshot :=
  ⟨(102, 19), "RTC23609.202623634", 10, "(3) For each ",
   .period ⟨false, true, .since, ⟨2000, 1, 1⟩, none⟩, ", both of the following shall apply:", by rfl⟩
def clause1192 : Clause snapshot :=
  ⟨(102, 19), "RTC23609.202623634", 25, "(B) ",
   .meaning "Other biotechnology research and development activities" .means "research and development activities consisting of the application of recombinant DNA technology to produce commercial products, as well as research and development activities regarding pharmaceutical delivery systems designed to provide a measure of control over the rate, duration, and site of pharmaceutical delivery", "", by rfl⟩
def clause1193 : Clause snapshot :=
  ⟨(102, 19), "RTC23609.202623634", 27, "(g) For each ",
   .period ⟨false, true, .since, ⟨1998, 1, 1⟩, none⟩, ", the reference to “Section 501(a)” in Section 41(b)(3)(C)(ii)(I) of the Internal Revenue Code, relating to qualified research consortium, is modified to read “this part or Part 10 (commencing with Section 17001).”", by rfl⟩
def clause1194 : Clause snapshot :=
  ⟨(102, 19), "RTC23609.202623634", 28, "(h) (1) (A) For each ",
   .period ⟨false, true, .since, ⟨2000, 1, 1⟩, (some (", and ", ⟨2025, 1, 1⟩))⟩, ", the election of alternative incremental credit under Section 41(c)(4) of the Internal\n\t\t\t\t\t\tRevenue Code, as applicable for state purposes, shall apply as that section was in effect on January 1, 2015, and as modified as follows:", by rfl⟩
def clause1195 : Clause snapshot :=
  ⟨(102, 19), "RTC23609.202623634", 32, "(B) Section 41(c)(4)(B) of the Internal Revenue Code shall\n\t\t\t\t\t\tnot apply and in lieu thereof an election under Section 41(c)(4)(A) of the Internal Revenue Code may be made for any taxable year of the taxpayer beginning on or after January 1, 1998, and before January 1, 2025. That election shall apply to the taxable year for which made and all succeeding ",
   .period ⟨true, true, .before, ⟨2025, 1, 1⟩, none⟩, ", unless revoked with the consent of the Franchise Tax Board.", by rfl⟩
def clause1196 : Clause snapshot :=
  ⟨(102, 19), "RTC23609.202623634", 33, "(2) (A) For ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", Section 41(c)(4) of the Internal Revenue Code, relating to election of the alternative simplified credit, shall apply, and is modified as follows:", by rfl⟩
def clause1197 : Clause snapshot :=
  ⟨(102, 19), "RTC23609.202623634", 38, "(j) ",
   .irc "41(h)" "treatment of credit for qualified small businesses" .shallNot, "", by rfl⟩
def clause1198 : Clause snapshot :=
  ⟨(102, 19), "RTC23609.202623634", 42, "(l) ",
   .irc "41(a)(3)" "" .shallNot, "", by rfl⟩
def clause1199 : Clause snapshot :=
  ⟨(102, 19), "RTC23609.202623634", 44, "(n) ",
   .irc "41(f)(6)" "energy research consortium" .shallNot, "", by rfl⟩
def g1000 := [clause1000, clause1001, clause1002, clause1003, clause1004, clause1005, clause1006, clause1007, clause1008, clause1009, clause1010, clause1011, clause1012, clause1013, clause1014, clause1015, clause1016, clause1017, clause1018, clause1019, clause1020, clause1021, clause1022, clause1023, clause1024, clause1025, clause1026, clause1027, clause1028, clause1029, clause1030, clause1031, clause1032, clause1033, clause1034, clause1035, clause1036, clause1037, clause1038, clause1039, clause1040, clause1041, clause1042, clause1043, clause1044, clause1045, clause1046, clause1047, clause1048, clause1049, clause1050, clause1051, clause1052, clause1053, clause1054, clause1055, clause1056, clause1057, clause1058, clause1059, clause1060, clause1061, clause1062, clause1063, clause1064, clause1065, clause1066, clause1067, clause1068, clause1069, clause1070, clause1071, clause1072, clause1073, clause1074, clause1075, clause1076, clause1077, clause1078, clause1079, clause1080, clause1081, clause1082, clause1083, clause1084, clause1085, clause1086, clause1087, clause1088, clause1089, clause1090, clause1091, clause1092, clause1093, clause1094, clause1095, clause1096, clause1097, clause1098, clause1099, clause1100, clause1101, clause1102, clause1103, clause1104, clause1105, clause1106, clause1107, clause1108, clause1109, clause1110, clause1111, clause1112, clause1113, clause1114, clause1115, clause1116, clause1117, clause1118, clause1119, clause1120, clause1121, clause1122, clause1123, clause1124, clause1125, clause1126, clause1127, clause1128, clause1129, clause1130, clause1131, clause1132, clause1133, clause1134, clause1135, clause1136, clause1137, clause1138, clause1139, clause1140, clause1141, clause1142, clause1143, clause1144, clause1145, clause1146, clause1147, clause1148, clause1149, clause1150, clause1151, clause1152, clause1153, clause1154, clause1155, clause1156, clause1157, clause1158, clause1159, clause1160, clause1161, clause1162, clause1163, clause1164, clause1165, clause1166, clause1167, clause1168, clause1169, clause1170, clause1171, clause1172, clause1173, clause1174, clause1175, clause1176, clause1177, clause1178, clause1179, clause1180, clause1181, clause1182, clause1183, clause1184, clause1185, clause1186, clause1187, clause1188, clause1189, clause1190, clause1191, clause1192, clause1193, clause1194, clause1195, clause1196, clause1197, clause1198, clause1199]
end California.Statute
