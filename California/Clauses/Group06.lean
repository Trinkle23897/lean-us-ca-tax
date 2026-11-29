import California.Snapshot
import California.Reading

namespace California.Statute
open Code
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def clause1200 : Clause snapshot :=
  ⟨(102, 21), "RTC23610.5.20269314", 23, "(vii) The changes made to this subparagraph by the act adding this clause shall apply for ",
   .period ⟨true, true, .since, ⟨2023, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1201 : Clause snapshot :=
  ⟨(102, 21), "RTC23610.5.20269314", 175, "(v) The amendments to this section made by Chapter 1222 of the Statutes of 1993 shall apply only to ",
   .period ⟨true, true, .since, ⟨1994, 1, 1⟩, none⟩, ", except that paragraph (1) of subdivision (q), as amended, shall apply to taxable years beginning on or after January 1, 1993.", by rfl⟩
def clause1202 : Clause snapshot :=
  ⟨(102, 21), "RTC23610.5.20269314", 175, "(v) The amendments to this section made by Chapter 1222 of the Statutes of 1993 shall apply only to taxable years beginning on or after January 1, 1994, except that paragraph (1) of subdivision (q), as amended, shall apply to ",
   .period ⟨true, true, .since, ⟨1993, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1203 : Clause snapshot :=
  ⟨(102, 22), "RTC23610.5.20269314.5", 23, "(vii) The changes made to this subparagraph by the act adding this clause shall apply for ",
   .period ⟨true, true, .since, ⟨2023, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1204 : Clause snapshot :=
  ⟨(102, 22), "RTC23610.5.20269314.5", 171, "(v) The amendments to this section made by Chapter 1222 of the Statutes of 1993 shall apply only to ",
   .period ⟨true, true, .since, ⟨1994, 1, 1⟩, none⟩, ", except that paragraph (1) of subdivision (q), as amended, shall apply to taxable years beginning on or after January 1, 1993.", by rfl⟩
def clause1205 : Clause snapshot :=
  ⟨(102, 22), "RTC23610.5.20269314.5", 171, "(v) The amendments to this section made by Chapter 1222 of the Statutes of 1993 shall apply only to taxable years beginning on or after January 1, 1994, except that paragraph (1) of subdivision (q), as amended, shall apply to ",
   .period ⟨true, true, .since, ⟨1993, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1206 : Clause snapshot :=
  ⟨(103, 1), "RTC23626.20235512", 0, "(a) (1) For each ",
   .period ⟨false, true, .since, ⟨2014, 1, 1⟩, (some (", and ", ⟨2026, 1, 1⟩))⟩, ", there shall be allowed to a qualified taxpayer that hires a qualified full-time employee and pays or incurs qualified wages attributable to work performed by the qualified full-time employee in a designated census tract or economic development area, and that receives a tentative credit reservation for that qualified full-time employee, a credit against the “tax,” as defined by Section 23036, in an amount calculated under this section.", by rfl⟩
def clause1207 : Clause snapshot :=
  ⟨(103, 1), "RTC23626.20235512", 1, "(2) For each ",
   .period ⟨false, true, .since, ⟨2023, 1, 1⟩, (some (", and ", ⟨2026, 1, 1⟩))⟩, ", the designated census tract or economic development area requirements shall not apply to a qualified taxpayer described in\n\t\t\t\t  clause (ii), (iii), (iv), or (v) of subparagraph (A) of paragraph (14) of subdivision (b).", by rfl⟩
def clause1208 : Clause snapshot :=
  ⟨(103, 1), "RTC23626.20235512", 11, "(4) ",
   .meaning "Base year" .means "the 2013 taxable year, or in the case of a qualified taxpayer who first hires a qualified full-time employee in a taxable year beginning on or after January 2015, the taxable year immediately preceding the taxable year in which the qualified full-time employee was hired", "", by rfl⟩
def clause1209 : Clause snapshot :=
  ⟨(103, 1), "RTC23626.20235512", 12, "(5) ",
   .meaning "Acquired" .includes "any gift, inheritance, transfer incident to divorce, or any other transfer, whether or not for consideration", "", by rfl⟩
def clause1210 : Clause snapshot :=
  ⟨(103, 1), "RTC23626.20235512", 20, "(9) ",
   .meaning "Electric airplane manufacturing" .means "manufacturing of electric airplanes that would be classified under Code 3364 of the North American Industry Classification System (NAICS) published by the United States Office of Management and Budget, 2022 edition", "", by rfl⟩
def clause1211 : Clause snapshot :=
  ⟨(103, 1), "RTC23626.20235512", 21, "(10) ",
   .meaning "Lithium production" .means "lithium mining and manufacturing described in Codes 212390 or 325180 of the North American Industry Classification System (NAICS) published by the United States Office of Management and Budget, 2022 edition", "", by rfl⟩
def clause1212 : Clause snapshot :=
  ⟨(103, 1), "RTC23626.20235512", 22, "(11) ",
   .meaning "Manufacturing of lithium batteries" .means "the manufacturing described in Code 335910 of the North American Industry Classification System (NAICS) published by the United States Office of Management and Budget, 2022 edition", "", by rfl⟩
def clause1213 : Clause snapshot :=
  ⟨(103, 1), "RTC23626.20235512", 23, "(12) ",
   .meaning "Minimum wage" .means "the wage established pursuant to Chapter 1 (commencing with Section 1171) of Part 4 of Division 2 of the Labor Code", "", by rfl⟩
def clause1214 : Clause snapshot :=
  ⟨(103, 1), "RTC23626.20235512", 55, "(ia) ",
   .meaning "Sexually oriented business" .means "a nightclub, bar, restaurant, or similar commercial enterprise that provides for an audience of two or more individuals live nude entertainment or live nude performances where the nudity is a function of everyday business operations and where nudity is a planned and intentional part of the entertainment or performance", "", by rfl⟩
def clause1215 : Clause snapshot :=
  ⟨(103, 1), "RTC23626.20235512", 56, "(ib) ",
   .meaning "Nude" .means "clothed in a manner that leaves uncovered or visible, through less than fully opaque clothing, any portion of the genitals or, in the case of a female, any portion of the breasts below the top of the areola of the breasts", "", by rfl⟩
def clause1216 : Clause snapshot :=
  ⟨(103, 1), "RTC23626.20235512", 62, "(ia) ",
   .meaning "Designated pilot area" .means "an area designated as a designated pilot area by the Governor’s Office of Business and Economic Development", "", by rfl⟩
def clause1217 : Clause snapshot :=
  ⟨(103, 1), "RTC23626.20235512", 70, "(16) ",
   .meaning "Seasonal employment" .means "employment by a qualified taxpayer that has regular and predictable substantial reductions in trade or business operations", "", by rfl⟩
def clause1218 : Clause snapshot :=
  ⟨(103, 1), "RTC23626.20235512", 71, "(17) ",
   .meaning "Semiconductor manufacturing or semiconductor research and development" .means "manufacturing described in\n\t\t\t\t  Code 3344 of the North American Industry Classification System (NAICS) published by the United States Office of Management and Budget, 2022 edition", "", by rfl⟩
def clause1219 : Clause snapshot :=
  ⟨(103, 1), "RTC23626.20235512", 72, "(18) (A) ",
   .meaning "Small business" .means "a trade or business that has aggregate gross receipts, less returns and allowances reportable to this state, of less than two million dollars ($2,000,000) during the previous taxable year", "", by rfl⟩
def clause1220 : Clause snapshot :=
  ⟨(103, 1), "RTC23626.20235512", 78, "(I) ",
   .meaning "Sexually oriented business" .means "a nightclub, bar, restaurant, or similar commercial enterprise\n\t\t\t\t  that provides for an audience of two or more individuals live nude entertainment or live nude performances where the nudity is a function of everyday business operations and where nudity is a planned and intentional part of the entertainment or performance", "", by rfl⟩
def clause1221 : Clause snapshot :=
  ⟨(103, 1), "RTC23626.20235512", 79, "(II) ",
   .meaning "Nude" .means "clothed in a manner that leaves uncovered or visible, through less than fully opaque clothing, any portion of the genitals or, in the case of a female, any portion of the breasts below the top of the areola of the breasts", "", by rfl⟩
def clause1222 : Clause snapshot :=
  ⟨(103, 1), "RTC23626.20235512", 93, "(B) For ",
   .period ⟨true, true, .since, ⟨2023, 1, 1⟩, (some (", and ", ⟨2024, 1, 1⟩))⟩, ", to be eligible for the credit allowed by this section, a qualified taxpayer described in clause (ii), (iii), (iv), or (v) of subparagraph (A) of paragraph\n\t\t\t\t  (14) of subdivision (b) shall, upon hiring a qualified full-time employee, request a tentative credit reservation from the Franchise Tax Board on or before the last day of the month following the close of the taxable year for which the credit is claimed, in the form and manner prescribed by the Franchise Tax Board.", by rfl⟩
def clause1223 : Clause snapshot :=
  ⟨(103, 1), "RTC23626.20235512", 104, "(4) Notwithstanding Section 19542, provide as a searchable database on its internet website, for each ",
   .period ⟨false, true, .since, ⟨2014, 1, 1⟩, (some (", and ", ⟨2026, 1, 1⟩))⟩, ", the employer names, amounts of tax credit claimed, and number of new jobs created for each taxable year pursuant to this section and Section 17053.73.", by rfl⟩
def clause1224 : Clause snapshot :=
  ⟨(103, 1), "RTC23626.20235512", 133, "(m) (1) ",
   .window "This section" .ends ⟨2029, 12, 1⟩, "", by rfl⟩
def clause1225 : Clause snapshot :=
  ⟨(103, 1), "RTC23626.20235512", 134, "(2) Notwithstanding paragraph (1) of subdivision (a), this section shall continue to be operative for ",
   .period ⟨true, true, .since, ⟨2026, 1, 1⟩, none⟩, ", but only with respect to qualified full-time employees who commenced employment with a qualified taxpayer in a designated census tract or economic development area in a taxable year beginning before January 1, 2026.", by rfl⟩
def clause1226 : Clause snapshot :=
  ⟨(103, 1), "RTC23626.20235512", 134, "(2) Notwithstanding paragraph (1) of subdivision (a), this section shall continue to be operative for taxable years beginning on or after January 1, 2026, but only with respect to qualified full-time employees who commenced employment with a qualified taxpayer in a designated census tract or economic development area in a ",
   .period ⟨false, true, .before, ⟨2026, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1227 : Clause snapshot :=
  ⟨(103, 2), "RTC23628.2023131211", 0, "(a) (1) For each ",
   .period ⟨false, true, .since, ⟨2021, 1, 1⟩, (some (", and ", ⟨2022, 1, 1⟩))⟩, ", there shall be allowed a small business hiring credit against the “tax,” as defined in Section 23036, to a qualified small business employer that receives a tentative credit reservation under Section 6902.10, in an amount calculated pursuant to paragraph (2).", by rfl⟩
def clause1228 : Clause snapshot :=
  ⟨(103, 2), "RTC23628.2023131211", 10, "(2) (A) ",
   .meaning "Qualified employee" .means "an employee who is paid qualified wages by a qualified small business employer", "", by rfl⟩
def clause1229 : Clause snapshot :=
  ⟨(103, 2), "RTC23628.2023131211", 19, "(4) ",
   .meaning "Qualified wages" .means "wages subject to withholding under Division 6 (commencing with Section 13000) of the Unemployment Insurance Code", "", by rfl⟩
def clause1230 : Clause snapshot :=
  ⟨(103, 2), "RTC23628.2023131211", 20, "(5) ",
   .meaning "Time base" .means "the fraction of full-time employment that the qualified employee is employed", "", by rfl⟩
def clause1231 : Clause snapshot :=
  ⟨(103, 2), "RTC23628.2023131211", 37, "(k) The amendments made to this section by Chapter 55 of the Statutes of 2022 shall apply for ",
   .period ⟨true, true, .since, ⟨2021, 1, 1⟩, (some (", and ", ⟨2022, 1, 1⟩))⟩, ".", by rfl⟩
def clause1232 : Clause snapshot :=
  ⟨(103, 2), "RTC23628.2023131211", 38, "(l) ",
   .window "This section" .ends ⟨2026, 12, 1⟩, "", by rfl⟩
def clause1233 : Clause snapshot :=
  ⟨(103, 3), "RTC23629.20225513", 0, "(a) (1) For each ",
   .period ⟨false, true, .since, ⟨2022, 1, 1⟩, (some (", and ", ⟨2027, 1, 1⟩))⟩, ", there shall be allowed to a qualified taxpayer that employs an eligible individual a credit against the “tax,” as defined in Section 23036, an amount as determined pursuant to paragraph (2), not to exceed thirty thousand dollars ($30,000) per taxpayer per taxable year.", by rfl⟩
def clause1234 : Clause snapshot :=
  ⟨(103, 3), "RTC23629.20225513", 18, "(7) ",
   .meaning "Minimum wage" .means "the wage established pursuant to Chapter 1 (commencing with Section 1171) of Part 4 of Division 2 of the Labor Code", "", by rfl⟩
def clause1235 : Clause snapshot :=
  ⟨(103, 3), "RTC23629.20225513", 19, "(8) ",
   .meaning "Qualified taxpayer" .means "an eligible employer that pays wages subject to withholding under Division 6 (commencing with Section 13000) of the Unemployment Insurance Code to an eligible individual", "", by rfl⟩
def clause1236 : Clause snapshot :=
  ⟨(103, 3), "RTC23629.20225513", 36, "(h) ",
   .window "This section" .ends ⟨2027, 12, 1⟩, "", by rfl⟩
def clause1237 : Clause snapshot :=
  ⟨(103, 5), "RTC23636.201631274", 0, "(a) For each ",
   .period ⟨false, true, .since, ⟨2016, 1, 1⟩, (some (", and ", ⟨2031, 1, 1⟩))⟩, ", a qualified taxpayer shall be allowed a credit against the “tax,” as defined in Section 23036, in an amount equal to 171/2 percent of qualified wages paid or incurred by the qualified\n\t\t\t\t\t taxpayer during the taxable year to qualified full-time employees, subject to the limitations under subdivision (c).", by rfl⟩
def clause1238 : Clause snapshot :=
  ⟨(103, 5), "RTC23636.201631274", 11, "(4) ",
   .meaning "Qualified wages" .means "wages paid or incurred by the qualified taxpayer during the taxable year with respect to qualified full-time employees that are direct labor costs, within the meaning of Section 263A of the Internal Revenue Code, relating to capitalization and inclusion in inventory costs of certain expenses, allocable to property manufactured in this state by the qualified taxpayer for ultimate use in or as a component of a new advanced strategic aircraft for the United States Air Force", "", by rfl⟩
def clause1239 : Clause snapshot :=
  ⟨(103, 5), "RTC23636.201631274", 12, "(5) ",
   .meaning "New advanced strategic aircraft for the United States Air Force" .means "a new advanced strategic aircraft developed and produced for the United States Air Force under the New Advanced Strategic Aircraft Program", "", by rfl⟩
def clause1240 : Clause snapshot :=
  ⟨(103, 5), "RTC23636.201631274", 14, "(7) ",
   .meaning "Total annual full-time equivalents" .means "the number of a qualified taxpayer’s qualified full-time employees computed on an annual full-time equivalent basis for the taxable year", "", by rfl⟩
def clause1241 : Clause snapshot :=
  ⟨(103, 5), "RTC23636.201631274", 30, "(i) ",
   .window "This section" .ends ⟨2031, 12, 1⟩, "", by rfl⟩
def clause1242 : Clause snapshot :=
  ⟨(103, 6), "RTC23640.202625810", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2026, 1, 1⟩, (some (", and ", ⟨2036, 1, 1⟩))⟩, ", there shall be allowed to qualified taxpayer, a credit against the “tax,” as defined in Section 23036, in an amount equal to 20 percent of the qualified expenditures paid or incurred by the qualified taxpayer during the taxable year, not to exceed twenty million dollars ($20,000,000) per qualified taxpayer per taxable year.", by rfl⟩
def clause1243 : Clause snapshot :=
  ⟨(103, 6), "RTC23640.202625810", 4, "(3) ",
   .meaning "Qualified expenditures" .means "costs paid or incurred for planning, design, engineering, permitting, construction, and equipment directly related to the eligible transmission project or qualified wages paid or incurred to employees of a qualified taxpayer that perform services directly related to the eligible transmission project", "", by rfl⟩
def clause1244 : Clause snapshot :=
  ⟨(103, 6), "RTC23640.202625810", 6, "(5) ",
   .meaning "Qualified wages" .means "wages subject to withholding under Division 6 (commencing with Section 13000) of the Unemployment Insurance Code", "", by rfl⟩
def clause1245 : Clause snapshot :=
  ⟨(103, 6), "RTC23640.202625810", 13, "(i) ",
   .window "This section" .ends ⟨2036, 12, 1⟩, "", by rfl⟩
def clause1246 : Clause snapshot :=
  ⟨(103, 7), "RTC23642.200086285", 0, "(a) For each ",
   .period ⟨false, true, .since, ⟨1996, 1, 1⟩, none⟩, ", there shall be allowed as a credit against the “tax,” as defined in Section 23036, the amount paid or incurred for eligible access expenditures. The credit shall be allowed in accordance with Section 44 of the Internal Revenue Code, relating to expenditures to provide access to disabled individuals, except that the credit amount specified in subdivision (b) shall be substituted for the credit amount specified in Section 44(a) of the Internal Revenue Code.", by rfl⟩
def clause1247 : Clause snapshot :=
  ⟨(103, 8), "RTC23663.2011296282", 0, "(a) (1) Notwithstanding any other law to the contrary, for each ",
   .period ⟨false, true, .since, ⟨2008, 7, 1⟩, none⟩, ", any credit allowed to a taxpayer under this chapter that is an eligible credit may be assigned by that taxpayer to\n\t\t\t\t\t any eligible assignee.", by rfl⟩
def clause1248 : Clause snapshot :=
  ⟨(103, 8), "RTC23663.2011296282", 1, "(2) A credit assigned under paragraph (1) may only be applied by the eligible assignee against the “tax” (as defined in Section 23036) of the eligible assignee in a ",
   .period ⟨false, true, .since, ⟨2010, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1249 : Clause snapshot :=
  ⟨(103, 8), "RTC23663.2011296282", 4, "(1) ",
   .meaning "Affiliated corporation" .means "a corporation that is a member of a commonly controlled group as defined in Section 25105", "", by rfl⟩
def clause1250 : Clause snapshot :=
  ⟨(103, 8), "RTC23663.2011296282", 6, "(A) Any credit earned by the taxpayer in a ",
   .period ⟨false, true, .since, ⟨2008, 7, 1⟩, none⟩, ", or", by rfl⟩
def clause1251 : Clause snapshot :=
  ⟨(103, 8), "RTC23663.2011296282", 7, "(B) Any credit earned in any ",
   .period ⟨false, true, .before, ⟨2008, 7, 1⟩, none⟩, ", that is eligible to be carried forward to the taxpayer’s first taxable year beginning on or after July 1, 2008, under the provisions of this part.", by rfl⟩
def clause1252 : Clause snapshot :=
  ⟨(103, 8), "RTC23663.2011296282", 7, "(B) Any credit earned in any taxable year beginning before July 1, 2008, that is eligible to be carried forward to the taxpayer’s first ",
   .period ⟨false, true, .since, ⟨2008, 7, 1⟩, none⟩, ", under the provisions of this part.", by rfl⟩
def clause1253 : Clause snapshot :=
  ⟨(103, 8), "RTC23663.2011296282", 9, "(A) In the case of credits earned in ",
   .period ⟨true, true, .before, ⟨2008, 7, 1⟩, none⟩, ":", by rfl⟩
def clause1254 : Clause snapshot :=
  ⟨(103, 8), "RTC23663.2011296282", 12, "(B) In the case of credits earned in ",
   .period ⟨true, true, .since, ⟨2008, 7, 1⟩, none⟩, ".", by rfl⟩
def clause1255 : Clause snapshot :=
  ⟨(103, 9), "RTC23664.20225616", 0, "(a) (1) For each ",
   .period ⟨false, true, .since, ⟨2023, 1, 1⟩, (some (", and ", ⟨2028, 1, 1⟩))⟩, ", there shall be allowed a credit against the “tax,” as defined in Section 23036, to a qualified taxpayer equal to 25 percent of the total amount of the qualified taxpayer’s qualified expenditures in the taxable year, subject to paragraph (2).", by rfl⟩
def clause1256 : Clause snapshot :=
  ⟨(103, 9), "RTC23664.20225616", 7, "(2) ",
   .meaning "Minimum wage" .means "the wage established pursuant to Chapter 1 (commencing with Section 1171) of Part 4 of Division 2 of the Labor Code", "", by rfl⟩
def clause1257 : Clause snapshot :=
  ⟨(103, 10), "RTC23682.20225617", 0, "(a) For each ",
   .period ⟨false, true, .since, ⟨2023, 1, 1⟩, (some (", and ", ⟨2028, 1, 1⟩))⟩, ", there shall be allowed a credit against the “tax,” as defined in Section 23036, to a qualified taxpayer in an amount equal to ten thousand dollars ($10,000).", by rfl⟩
def clause1258 : Clause snapshot :=
  ⟨(103, 10), "RTC23682.20225617", 6, "(g) ",
   .window "This section" .ends ⟨2028, 12, 1⟩, "", by rfl⟩
def clause1259 : Clause snapshot :=
  ⟨(103, 11), "RTC23685.201376188", 0, "(a) (1) For ",
   .period ⟨true, true, .since, ⟨2011, 1, 1⟩, none⟩, ", there shall be allowed to a qualified taxpayer a credit against the “tax,” as defined in Section 23036, in an amount equal to the applicable percentage, as specified in paragraph (4), of the qualified expenditures for the production of a qualified motion picture in California.", by rfl⟩
def clause1260 : Clause snapshot :=
  ⟨(103, 11), "RTC23685.201376188", 7, "(1) ",
   .meaning "Ancillary product" .means "any article for sale to the public that contains a portion of, or any element of, the qualified motion picture", "", by rfl⟩
def clause1261 : Clause snapshot :=
  ⟨(103, 11), "RTC23685.201376188", 9, "(3) ",
   .meaning "Clip use" .means "a use of any portion of a motion picture, other than the\n\t\t\t\t\t qualified motion picture, used in the qualified motion picture", "", by rfl⟩
def clause1262 : Clause snapshot :=
  ⟨(103, 11), "RTC23685.201376188", 10, "(4) ",
   .meaning "Credit certificate" .means "the certificate issued by the California Film Commission pursuant to subparagraph (C) of paragraph (2) of subdivision (g)", "", by rfl⟩
def clause1263 : Clause snapshot :=
  ⟨(103, 11), "RTC23685.201376188", 16, "(6) ",
   .meaning "Independent film" .means "a motion picture with a minimum budget of one million dollars ($1,000,000) and a maximum budget of ten million dollars ($10,000,000) that is produced by a company that is not publicly traded and publicly traded companies do not own, directly or indirectly, more than 25 percent of the producing company", "", by rfl⟩
def clause1264 : Clause snapshot :=
  ⟨(103, 11), "RTC23685.201376188", 17, "(7) ",
   .meaning "Licensing" .means "any grant of rights to distribute the qualified motion picture, in whole or in part", "", by rfl⟩
def clause1265 : Clause snapshot :=
  ⟨(103, 11), "RTC23685.201376188", 18, "(8) ",
   .meaning "New use" .means "any use of a motion\n\t\t\t\t\t picture in a medium other than the medium for which it was initially created", "", by rfl⟩
def clause1266 : Clause snapshot :=
  ⟨(103, 11), "RTC23685.201376188", 19, "(9) (A) ",
   .meaning "Postproduction" .means "the final activities in a qualified motion picture’s production, including editing, foley recording, automatic dialogue replacement, sound editing, scoring and music editing, beginning and end credits, negative cutting, negative processing and duplication, the addition of sound and visual effects, soundmixing, film-to-tape transfers, encoding, and color correction", "", by rfl⟩
def clause1267 : Clause snapshot :=
  ⟨(103, 11), "RTC23685.201376188", 20, "(B) ",
   .meaning "Postproduction" .excludes "the manufacture or shipping of release prints", "", by rfl⟩
def clause1268 : Clause snapshot :=
  ⟨(103, 11), "RTC23685.201376188", 21, "(10) ",
   .meaning "Preproduction" .means "the process of preparation for actual physical production which begins after a qualified motion picture has received a firm agreement of financial commitment, or is greenlit, with, for example, the establishment of a\n\t\t\t\t\t dedicated production office, the hiring of key crew members, and includes, but is not limited to, activities that include location scouting and execution of contracts with vendors of equipment and stage space", "", by rfl⟩
def clause1269 : Clause snapshot :=
  ⟨(103, 11), "RTC23685.201376188", 22, "(11) ",
   .meaning "Principal photography" .means "the phase of production during which the motion picture is actually shot, as distinguished from preproduction and postproduction", "", by rfl⟩
def clause1270 : Clause snapshot :=
  ⟨(103, 11), "RTC23685.201376188", 23, "(12) ",
   .meaning "Production period" .means "the period beginning with preproduction and ending upon completion of postproduction", "", by rfl⟩
def clause1271 : Clause snapshot :=
  ⟨(103, 11), "RTC23685.201376188", 24, "(13) ",
   .meaning "Qualified entity" .means "a personal service corporation as defined in Section 269A(b)(1) of the Internal Revenue Code, a payroll services corporation, or any entity receiving qualified wages with respect to services performed by a qualified individual", "", by rfl⟩
def clause1272 : Clause snapshot :=
  ⟨(103, 11), "RTC23685.201376188", 25, "(14) (A) ",
   .meaning "Qualified individual" .means "any individual who performs services during the production period in an activity related to the production of a qualified motion picture", "", by rfl⟩
def clause1273 : Clause snapshot :=
  ⟨(103, 11), "RTC23685.201376188", 42, "(16) ",
   .meaning "Qualified expenditures" .means "amounts paid or incurred to purchase or lease tangible personal property used within this state in the production of a qualified motion picture and payments, including qualified wages, for services performed within this state in the production of a qualified motion picture", "", by rfl⟩
def clause1274 : Clause snapshot :=
  ⟨(103, 11), "RTC23685.201376188", 43, "(17) (A) ",
   .meaning "Qualified taxpayer" .means "a taxpayer who has paid or incurred qualified expenditures and has been issued a credit certificate by the California Film Commission pursuant to subdivision (g)", "", by rfl⟩
def clause1275 : Clause snapshot :=
  ⟨(103, 11), "RTC23685.201376188", 56, "(19) ",
   .meaning "Residual compensation" .means "supplemental compensation paid at the time that a motion picture is exhibited through new use, reuse, clip use, or in secondary markets, as distinguished from payments made during production", "", by rfl⟩
def clause1276 : Clause snapshot :=
  ⟨(103, 11), "RTC23685.201376188", 57, "(20) ",
   .meaning "Reuse" .means "any use of a qualified motion picture in the same medium for which it was created, following the initial use in that medium", "", by rfl⟩
def clause1277 : Clause snapshot :=
  ⟨(103, 11), "RTC23685.201376188", 58, "(21) ",
   .meaning "Secondary markets" .means "media in which a qualified motion picture is exhibited following the initial media in which it is exhibited", "", by rfl⟩
def clause1278 : Clause snapshot :=
  ⟨(103, 11), "RTC23685.201376188", 59, "(22) ",
   .meaning "Television series that relocated to California" .means "a television series, without regard to episode length or initial\n\t\t\t\t\t media exhibition, that filmed all of its prior season or seasons outside of California and for which the taxpayer certifies that the credit provided pursuant to this section is the primary reason for relocating to California", "", by rfl⟩
def clause1279 : Clause snapshot :=
  ⟨(103, 12), "RTC23687.20229764", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2017, 1, 1⟩, (some (", and ", ⟨2028, 1, 1⟩))⟩, ", there shall be allowed as a credit against the “tax,” as defined in Section 23036, an amount equal to 50 percent of the amount contributed by the taxpayer for the taxable year to the College Access Tax Credit Fund, as allocated and certified by the California Educational Facilities Authority.", by rfl⟩
def clause1280 : Clause snapshot :=
  ⟨(103, 12), "RTC23687.20229764", 11, "(e) ",
   .window "This section" .ends ⟨2028, 12, 1⟩, "", by rfl⟩
def clause1281 : Clause snapshot :=
  ⟨(103, 13), "RTC23688.5.20266574", 0, "(a) In the case of a qualified taxpayer who donates qualified donation items to a food bank located in California under Chapter 5 (commencing with Section 58501) of Part 1 of Division 21 of the Food and Agricultural Code, for ",
   .period ⟨true, true, .since, ⟨2017, 1, 1⟩, (some (", and ", ⟨2032, 1, 1⟩))⟩, ", there shall be allowed as a credit against the “tax,” defined by Section 23036, an amount equal to 15 percent of the qualified value of those qualified donation items.", by rfl⟩
def clause1282 : Clause snapshot :=
  ⟨(103, 13), "RTC23688.5.20266574", 19, "(2) (A) ",
   .meaning "Qualified taxpayer" .means "the person responsible for planting a crop, managing the crop, and harvesting the crop from the land", "", by rfl⟩
def clause1283 : Clause snapshot :=
  ⟨(103, 13), "RTC23688.5.20266574", 28, "(g) ",
   .window "This section" .repealed ⟨2032, 12, 1⟩, "", by rfl⟩
def clause1284 : Clause snapshot :=
  ⟨(103, 13), "RTC23688.5.20266574", 29, "(h) ",
   .window "The amendments made to this section by Chapter 431 of the\n\t\t\t\t\t\tStatutes of 2019" .yearsFrom ⟨2020, 1, 1⟩, "", by rfl⟩
def clause1285 : Clause snapshot :=
  ⟨(103, 14), "RTC23689.2026858", 20, "(2) ",
   .meaning "GO-Biz" .means "the Governor’s Office of Business and Economic Development", "", by rfl⟩
def clause1286 : Clause snapshot :=
  ⟨(103, 14), "RTC23689.2026858", 80, "(l) ",
   .window "This section" .ends ⟨2035, 12, 1⟩, "", by rfl⟩
def clause1287 : Clause snapshot :=
  ⟨(103, 15), "RTC23691.202523184", 0, "For each ",
   .period ⟨false, true, .since, ⟨2021, 1, 1⟩, (some (", and ", ⟨2027, 1, 1⟩))⟩, ", there shall be allowed to a taxpayer that receives a tax credit allocation a credit against the “tax,” as defined in Section 23036, in an amount determined in accordance with Section 47 of the Internal Revenue Code, except as otherwise provided in this section.", by rfl⟩
def clause1288 : Clause snapshot :=
  ⟨(103, 15), "RTC23691.202523184", 45, "(o) (1) ",
   .window "This section" .ends ⟨2027, 12, 1⟩, "", by rfl⟩
def clause1289 : Clause snapshot :=
  ⟨(103, 15), "RTC23691.202523184", 46, "(2) Unless otherwise specified in any bill providing for appropriations related to the Budget Act, for ",
   .period ⟨true, true, .since, ⟨2021, 1, 1⟩, (some (", and ", ⟨2027, 1, 1⟩))⟩, ", the amount of credit allowed pursuant to this section shall be zero dollars ($0).", by rfl⟩
def clause1290 : Clause snapshot :=
  ⟨(103, 16), "RTC23692.20265153", 0, "For each ",
   .period ⟨false, true, .since, ⟨2027, 1, 1⟩, (some (", and ", ⟨2032, 1, 1⟩))⟩, ", there shall be allowed to a taxpayer that receives a tax credit allocation a credit against the “tax,” as defined in Section 23036, in an amount determined in accordance with Section 47 of the Internal Revenue Code, except as otherwise provided in this section.", by rfl⟩
def clause1291 : Clause snapshot :=
  ⟨(103, 16), "RTC23692.20265153", 5, "(2) ",
   .meaning "Housing unit" .means "one or more habitable rooms that are occupied or\n\t\t\t\t\t\tthat are intended or designed to be occupied by one family with facilities for living, sleeping, cooking, and eating", "", by rfl⟩
def clause1292 : Clause snapshot :=
  ⟨(103, 16), "RTC23692.20265153", 39, "(I) ",
   .meaning "Northern California" .means "the Counties of Alameda, Contra Costa, Del Norte, Humboldt, Lake, Marin, Mendocino, Monterey, Napa, Trinity, San Francisco, San Mateo, Santa Clara, Santa Cruz, Solano, and Sonoma", "", by rfl⟩
def clause1293 : Clause snapshot :=
  ⟨(103, 16), "RTC23692.20265153", 40, "(II) ",
   .meaning "Southern California" .means "the Counties of Imperial, Kern, Los Angeles, Orange, Riverside, San Bernardino, San Diego, San Luis Obispo, Santa Barbara, and Ventura", "", by rfl⟩
def clause1294 : Clause snapshot :=
  ⟨(103, 16), "RTC23692.20265153", 41, "(III) ",
   .meaning "Central California" .means "any county not included in northern California or southern California", "", by rfl⟩
def clause1295 : Clause snapshot :=
  ⟨(103, 16), "RTC23692.20265153", 57, "(n) ",
   .window "This section" .ends ⟨2032, 12, 1⟩, "", by rfl⟩
def clause1296 : Clause snapshot :=
  ⟨(103, 17), "RTC23695.20263448", 0, "(a) (1) For ",
   .period ⟨true, true, .since, ⟨2016, 1, 1⟩, none⟩, ", there shall be allowed to a qualified taxpayer a credit against the “tax,” as defined in Section 23036, subject to a computation and ranking by the California Film Commission in subdivision (g) and the allocation amount categories described in subdivision (i), in an amount equal to 20 percent or 25 percent, whichever is the applicable credit percentage described in paragraph (4), of the qualified expenditures for the production of a qualified motion picture in California. A credit shall not be allowed under this section for any qualified expenditures for the production of a motion picture in California if a credit has been claimed for those same expenditures under Section 23685.", by rfl⟩
def clause1297 : Clause snapshot :=
  ⟨(103, 17), "RTC23695.20263448", 12, "(ic) ",
   .meaning "Original photography" .includes "principal photography and reshooting original footage", "", by rfl⟩
def clause1298 : Clause snapshot :=
  ⟨(103, 17), "RTC23695.20263448", 13, "(id) ",
   .meaning "Qualified expenditures relating to original photography outside the Los Angeles zone" .means "amounts paid or incurred during the applicable period for tangible personal property purchased or leased and used or consumed outside the Los Angeles zone and relating to original photography outside the Los Angeles zone and qualified wages paid for services performed outside the Los Angeles zone and relating to original\n\t\t\t\t\t\tphotography outside the Los Angeles zone", "", by rfl⟩
def clause1299 : Clause snapshot :=
  ⟨(103, 17), "RTC23695.20263448", 17, "(1) ",
   .meaning "Ancillary product" .means "any article for sale to the public that contains a portion of, or any element of, the qualified motion picture", "", by rfl⟩
def clause1300 : Clause snapshot :=
  ⟨(103, 17), "RTC23695.20263448", 19, "(3) ",
   .meaning "Clip use" .means "a use of any portion of a motion picture, other than the qualified motion picture, used in the qualified motion picture", "", by rfl⟩
def clause1301 : Clause snapshot :=
  ⟨(103, 17), "RTC23695.20263448", 20, "(4) ",
   .meaning "Credit certificate" .means "the certificate issued by the California Film Commission pursuant to subparagraph (C) of paragraph (3) of subdivision (g)", "", by rfl⟩
def clause1302 : Clause snapshot :=
  ⟨(103, 17), "RTC23695.20263448", 26, "(6) ",
   .meaning "Independent film" .means "a motion picture with a minimum budget of one million dollars ($1,000,000) that is produced by a company that is not publicly traded and publicly traded companies do not own, directly or indirectly, more than 25 percent of the producing company", "", by rfl⟩
def clause1303 : Clause snapshot :=
  ⟨(103, 17), "RTC23695.20263448", 27, "(7) ",
   .meaning "Jobs ratio" .means "the amount of\n\t\t\t\t\t\tqualified wages paid to qualified individuals divided by the amount of tax credit, not including any additional credit allowed pursuant to subparagraph (D) of paragraph (4) of subdivision (a), as computed by the California Film Commission", "", by rfl⟩
def clause1304 : Clause snapshot :=
  ⟨(103, 17), "RTC23695.20263448", 28, "(8) ",
   .meaning "Licensing" .means "any grant of rights to distribute the qualified motion picture, in whole or in part", "", by rfl⟩
def clause1305 : Clause snapshot :=
  ⟨(103, 17), "RTC23695.20263448", 29, "(9) ",
   .meaning "New use" .means "any use of a motion picture in a medium other than the medium for which it was initially created", "", by rfl⟩
def clause1306 : Clause snapshot :=
  ⟨(103, 17), "RTC23695.20263448", 30, "(10) ",
   .meaning "Pilot for a new television series" .means "the initial episode produced for a proposed television series", "", by rfl⟩
def clause1307 : Clause snapshot :=
  ⟨(103, 17), "RTC23695.20263448", 31, "(11) (A) ",
   .meaning "Postproduction" .means "the final activities in a qualified motion picture’s production, including editing, foley recording, automatic dialogue replacement,\n\t\t\t\t\t\tsound editing, scoring, music track recording by musicians and music editing, beginning and end credits, negative cutting, negative processing and duplication, the addition of sound and visual effects, sound mixing, film-to-tape transfers, encoding, and color correction", "", by rfl⟩
def clause1308 : Clause snapshot :=
  ⟨(103, 17), "RTC23695.20263448", 32, "(B) ",
   .meaning "Postproduction" .excludes "the manufacture or shipping of release prints or their equivalent", "", by rfl⟩
def clause1309 : Clause snapshot :=
  ⟨(103, 17), "RTC23695.20263448", 33, "(12) ",
   .meaning "Preproduction" .means "the process of preparation for actual physical production which begins after a qualified motion picture has received a firm agreement of financial commitment, or is greenlit, with, for example, the establishment of a dedicated production office, the hiring of key crew members, and includes, but is not limited to, activities that include location scouting and execution of contracts with vendors of equipment and stage space", "", by rfl⟩
def clause1310 : Clause snapshot :=
  ⟨(103, 17), "RTC23695.20263448", 34, "(13) ",
   .meaning "Principal photography" .means "the phase of production during which the motion picture is actually shot, as distinguished from preproduction and postproduction", "", by rfl⟩
def clause1311 : Clause snapshot :=
  ⟨(103, 17), "RTC23695.20263448", 35, "(14) ",
   .meaning "Production period" .means "the period beginning with preproduction and ending upon completion of postproduction", "", by rfl⟩
def clause1312 : Clause snapshot :=
  ⟨(103, 17), "RTC23695.20263448", 36, "(15) ",
   .meaning "Qualified entity" .means "a personal service corporation as defined in Section 269A(b)(1) of the Internal Revenue Code, a payroll services corporation, or any entity receiving qualified wages with respect to services performed by a qualified individual", "", by rfl⟩
def clause1313 : Clause snapshot :=
  ⟨(103, 17), "RTC23695.20263448", 37, "(16) ",
   .meaning "Qualified expenditures" .means "amounts paid or incurred for tangible personal property purchased or leased, and used, within this state in the production of a qualified motion picture and payments, including qualified wages, for services performed within this state in\n\t\t\t\t\t\tthe production of a qualified motion picture", "", by rfl⟩
def clause1314 : Clause snapshot :=
  ⟨(103, 17), "RTC23695.20263448", 38, "(17) (A) ",
   .meaning "Qualified individual" .means "any individual who performs services during the production period in an activity related to the production of a qualified motion picture", "", by rfl⟩
def clause1315 : Clause snapshot :=
  ⟨(103, 17), "RTC23695.20263448", 56, "(19) (A) ",
   .meaning "Qualified taxpayer" .means "a taxpayer who has paid or incurred qualified expenditures, participated in the Career Readiness requirement, and has been issued a credit certificate by the California Film Commission pursuant to subdivision (g)", "", by rfl⟩
def clause1316 : Clause snapshot :=
  ⟨(103, 17), "RTC23695.20263448", 59, "(20) ",
   .meaning "Qualified visual effects" .means "visual effects where at least 75 percent or a minimum of ten million dollars ($10,000,000) of the qualified expenditures for the visual effects is paid or incurred in California", "", by rfl⟩
def clause1317 : Clause snapshot :=
  ⟨(103, 17), "RTC23695.20263448", 70, "(22) ",
   .meaning "Residual compensation" .means "supplemental compensation\n\t\t\t\t\t\tpaid at the time that a motion picture is exhibited through new use, reuse, clip use, or in secondary markets, as distinguished from payments made during production", "", by rfl⟩
def clause1318 : Clause snapshot :=
  ⟨(103, 17), "RTC23695.20263448", 71, "(23) ",
   .meaning "Reuse" .means "any use of a qualified motion picture in the same medium for which it was created, following the initial use in that medium", "", by rfl⟩
def clause1319 : Clause snapshot :=
  ⟨(103, 17), "RTC23695.20263448", 72, "(24) ",
   .meaning "Secondary markets" .means "media in which a qualified motion picture is exhibited following the initial media in which it is exhibited", "", by rfl⟩
def clause1320 : Clause snapshot :=
  ⟨(103, 17), "RTC23695.20263448", 73, "(25) ",
   .meaning "Television series that relocated to California" .means "a television series, without regard to episode length or initial media exhibition, with a minimum production budget of one million dollars ($1,000,000) per episode, that filmed its most recent season outside of California or has filmed all seasons outside of California and for which the taxpayer certifies that the\n\t\t\t\t\t\tcredit provided pursuant to this section is the primary reason for relocating to California", "", by rfl⟩
def clause1321 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 0, "(a) (1) For ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", there shall be allowed to a qualified taxpayer a credit against the “tax,” as defined in Section 23036, subject to a computation and ranking by the California Film Commission in subdivision (g) and the allocation amount categories described in subdivision (i), in an amount equal to 35 or 40 percent, whichever is the applicable credit percentage described in paragraph (4), of the qualified expenditures for the production of a qualified motion picture in California. A credit shall not be allowed under this section for any qualified expenditures for the production of a motion picture in California if a credit has been claimed for those same expenditures under Section 23685, 23695, or 23698.", by rfl⟩
def clause1322 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 17, "(ic) ",
   .meaning "Original photography" .includes "principal photography and reshooting original footage", "", by rfl⟩
def clause1323 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 18, "(id) ",
   .meaning "Qualified expenditures relating to original photography outside the Los Angeles zone" .means "amounts paid or incurred during the applicable period for tangible personal property purchased or leased and used or consumed outside the Los Angeles zone and relating to original photography outside the Los Angeles zone and\n\t\t\t\t\t\tqualified wages paid for services performed outside the Los Angeles zone and relating to original photography outside the Los Angeles zone", "", by rfl⟩
def clause1324 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 23, "(1) ",
   .meaning "Ancillary product" .means "any article for sale to the public that contains a portion of, or any element of, the qualified motion picture", "", by rfl⟩
def clause1325 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 25, "(3) ",
   .meaning "Clip use" .means "a use of any portion of a motion picture, other than the qualified motion picture, used in the qualified motion picture", "", by rfl⟩
def clause1326 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 26, "(4) ",
   .meaning "Credit certificate" .means "the certificate issued by the California Film Commission pursuant to subparagraph (D) of paragraph (3) of subdivision (g)", "", by rfl⟩
def clause1327 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 27, "(5) ",
   .meaning "Diversity workplan checklist" .means "a checklist developed by regulation by the California Film Commission that may include consideration of inclusive hiring above the line, inclusive hiring below the line, equity education, industry capacity building and supplier diversity as part of any diversity workplan", "", by rfl⟩
def clause1328 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 33, "(7) ",
   .meaning "Independent film" .means "a motion picture with a minimum budget of one million dollars ($1,000,000) that is produced by a\n\t\t\t\t\t\tcompany that is not publicly traded and publicly traded companies do not own, directly or indirectly, more than 30 percent of the producing company", "", by rfl⟩
def clause1329 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 35, "(9) ",
   .meaning "Licensing" .means "any grant of rights to distribute the qualified motion picture, in whole or in part", "", by rfl⟩
def clause1330 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 36, "(10) ",
   .meaning "New use" .means "any use of a\n\t\t\t\t\t\tmotion picture in a medium other than the medium for which it was initially created", "", by rfl⟩
def clause1331 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 37, "(11) ",
   .meaning "Pilot for a new television series" .means "the initial episode produced for a proposed television series", "", by rfl⟩
def clause1332 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 38, "(12) (A) ",
   .meaning "Postproduction" .means "the final activities in a qualified motion picture’s production, including editing, foley recording, automatic dialogue replacement, sound editing, scoring, music track recording by musicians and music editing, beginning and end credits, negative cutting, negative processing and duplication, the addition of sound and visual effects, sound mixing, film-to-tape transfers, encoding, and color correction", "", by rfl⟩
def clause1333 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 39, "(B) ",
   .meaning "Postproduction" .excludes "the manufacture or shipping of release prints or their equivalent", "", by rfl⟩
def clause1334 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 40, "(13) ",
   .meaning "Preproduction" .means "the process of preparation for actual physical production which begins after a qualified motion picture has received a firm agreement of financial commitment, or is greenlit, with, for example, the establishment of a dedicated production office, the hiring of key crew members, and includes, but is not limited to, activities that include location scouting and execution of contracts with vendors of equipment and stage space", "", by rfl⟩
def clause1335 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 41, "(14) ",
   .meaning "Principal photography" .means "the phase of production during which the motion picture is actually shot, as distinguished from preproduction and postproduction", "", by rfl⟩
def clause1336 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 42, "(15) ",
   .meaning "Production period" .means "the period beginning with preproduction and ending upon completion of postproduction", "", by rfl⟩
def clause1337 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 43, "(16) ",
   .meaning "Qualified entity" .means "a personal service corporation as defined in\n\t\t\t\t\t\tSection 269A(b)(1) of the Internal Revenue Code, a payroll services corporation, or any entity receiving qualified wages with respect to services performed by a qualified individual", "", by rfl⟩
def clause1338 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 44, "(17) ",
   .meaning "Qualified expenditures" .means "amounts paid or incurred for tangible personal property purchased or leased, and used, within this state in the production of a qualified motion picture and payments, including qualified wages, for services performed within this state in the production of a qualified motion picture", "", by rfl⟩
def clause1339 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 45, "(18) (A) ",
   .meaning "Qualified individual" .means "any individual who performs services during the production period in an activity related to the production of a qualified motion picture", "", by rfl⟩
def clause1340 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 70, "(20) (A) ",
   .meaning "Qualified taxpayer" .means "a taxpayer, or a single member limited liability company that is disregarded for tax purposes pursuant to Section 23038, who has paid or incurred qualified expenditures, participated in the Career Readiness requirement in Section 23695, and has been issued a credit certificate by the California Film Commission pursuant to subdivision (g)", "", by rfl⟩
def clause1341 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 73, "(21) ",
   .meaning "Qualified visual effects" .means "visual effects where at least 75 percent or a minimum of ten million dollars ($10,000,000) of the qualified expenditures for the visual effects are paid or incurred in\n\t\t\t\t\t\tCalifornia", "", by rfl⟩
def clause1342 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 89, "(i) ",
   .meaning "Base year allocation" .means "the amount received by the recurring television series in its fiscal year 2025–26 Credit Allocation Letter or Letters, or if no amounts were reserved in fiscal year 2025–26, in the next fiscal year in which a Credit Allocation Letter or Letters were received", "", by rfl⟩
def clause1343 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 90, "(ii) ",
   .meaning "The number of subsequent years" .means "the number of full or partial fiscal years that have elapsed since the fiscal year in with the base year allocation was made", "", by rfl⟩
def clause1344 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 91, "(24) ",
   .meaning "Recurring television series" .means "any television series that was previously approved and issued a credit allocation letter under this section", "", by rfl⟩
def clause1345 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 92, "(25) ",
   .meaning "Residual compensation" .means "supplemental compensation paid at the time that a motion picture is exhibited through new use, reuse, clip\n\t\t\t\t\t\tuse, or in secondary markets, as distinguished from payments made during production", "", by rfl⟩
def clause1346 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 93, "(26) ",
   .meaning "Reuse" .means "any use of a qualified motion picture in the same medium for which it was created, following the initial use in that medium", "", by rfl⟩
def clause1347 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 94, "(27) ",
   .meaning "Secondary markets" .means "media in which a qualified motion picture is exhibited following the initial media in which it is exhibited", "", by rfl⟩
def clause1348 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 95, "(28) ",
   .meaning "Television series that relocated to California" .means "a television series, without regard to episode length or initial media exhibition, with a minimum production budget of one million dollars ($1,000,000) per episode, that filmed at least 75 percent of principal photography days in its most recent season outside of California or has filmed all seasons outside of California and for which the taxpayer certifies that the credit provided pursuant to\n\t\t\t\t\t\tthis section is the primary reason for relocating to California", "", by rfl⟩
def clause1349 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 252, "(A) ",
   .meaning "Annual refundable amount" .means "50 percent, rounded to the nearest cent, of the total refundable amount", "", by rfl⟩
def clause1350 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 253, "(B) (i) ",
   .meaning "Credit amount" .means "the credit amount specified in the credit certificate issued to the qualified taxpayer by the California Film Commission pursuant to subdivision (g)", "", by rfl⟩
def clause1351 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 256, "(C) ",
   .meaning "Refundable period" .means "the first taxable year that the credit certificate is issued to the qualified taxpayer by the California Film Commission pursuant to subdivision (g), and the succeeding taxable year", "", by rfl⟩
def clause1352 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 0, "(a) (1) For ",
   .period ⟨true, true, .since, ⟨2020, 1, 1⟩, none⟩, ", there shall be allowed to a qualified taxpayer a credit against the “tax,” as defined in Section 23036, subject to a computation and ranking by the California Film Commission in subdivision (g) and the allocation amount categories described in subdivision (i), in an amount equal to 20 percent or 25 percent, whichever is the applicable credit percentage described in paragraph (4), of the qualified expenditures for the production of a qualified motion picture in California. A credit shall not be allowed under this section for any qualified expenditures for the production of a motion picture in California if a credit has been claimed for those same expenditures under Section 23685 or 23695.", by rfl⟩
def clause1353 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 5, "(II) Notwithstanding subclause (I), for ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", and only for purposes of the credit allowed in subdivision (k), in the case of a feature, up to one hundred twenty million dollars ($120,000,000).", by rfl⟩
def clause1354 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 7, "(II) Notwithstanding subclause (I), for ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", and only for purposes of the credit allowed in subdivision (k), in the case of a miniseries\n\t\t\t\t\t\tdescribed in clause (ii) of subparagraph (A) of paragraph (18) of subdivision (b), up to one hundred twenty million dollars ($120,000,000).", by rfl⟩
def clause1355 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 9, "(II) Notwithstanding subclause (I), for ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", and only for purposes of the credit allowed in subdivision (k), in the case of a television series described in clause (iii) or clause (v) of subparagraph (A) of paragraph (18) of subdivision (b), up to one hundred twenty million dollars ($120,000,000).", by rfl⟩
def clause1356 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 20, "(ic) ",
   .meaning "Original photography" .includes "principal photography and reshooting original footage", "", by rfl⟩
def clause1357 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 21, "(id) ",
   .meaning "Qualified expenditures relating to original photography outside the Los Angeles zone" .means "amounts paid or incurred during the applicable period for tangible personal property purchased or\n\t\t\t\t\t\tleased and used or consumed outside the Los Angeles zone and relating to original photography outside the Los Angeles zone and qualified wages paid for services performed outside the Los Angeles zone and relating to original photography outside the Los Angeles zone", "", by rfl⟩
def clause1358 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 26, "(1) ",
   .meaning "Ancillary product" .means "any article for sale to the public that contains a portion of, or any element of, the qualified motion picture", "", by rfl⟩
def clause1359 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 28, "(3) ",
   .meaning "Clip use" .means "a use of any portion of a motion picture, other than the qualified motion picture, used in the qualified motion picture", "", by rfl⟩
def clause1360 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 29, "(4) ",
   .meaning "Credit certificate" .means "the certificate issued by the California Film Commission pursuant to subparagraph (D) of paragraph (3) of subdivision (g)", "", by rfl⟩
def clause1361 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 35, "(6) (A) ",
   .meaning "Independent film" .means "a motion picture with a minimum budget of one million dollars ($1,000,000) that is produced by a company that is not publicly traded and publicly traded companies do not own, directly or indirectly, more than 25 percent of the producing company", "", by rfl⟩
def clause1362 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 36, "(B) Notwithstanding subparagraph (A), for\n\t\t\t\t\t\t",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", and only for purposes of the credit allowed in subdivision (k), a motion picture with a minimum budget of one million dollars ($1,000,000) that is produced by a company that is not publicly traded and publicly traded companies do not own, directly or indirectly, more than 30 percent of the producing company.", by rfl⟩
def clause1363 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 38, "(8) ",
   .meaning "Licensing" .means "any grant of rights to distribute the qualified motion picture, in whole or in part", "", by rfl⟩
def clause1364 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 39, "(9) ",
   .meaning "New use" .means "any use of a motion picture in a medium other than the medium for which it was initially created", "", by rfl⟩
def clause1365 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 40, "(10) ",
   .meaning "Pilot for a new television series" .means "the initial episode produced for a proposed television series", "", by rfl⟩
def clause1366 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 41, "(11) (A) ",
   .meaning "Postproduction" .means "the final activities in a qualified motion picture’s production, including editing, foley recording, automatic dialogue replacement, sound editing, scoring, music track recording by musicians and music editing, beginning and end credits, negative cutting, negative processing and duplication, the addition of sound and visual effects, sound mixing, film-to-tape transfers, encoding, and color correction", "", by rfl⟩
def clause1367 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 42, "(B) ",
   .meaning "Postproduction" .excludes "the manufacture or shipping of release prints or their equivalent", "", by rfl⟩
def clause1368 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 43, "(12) ",
   .meaning "Preproduction" .means "the process of preparation for actual physical production which begins after a qualified motion picture has received a firm agreement of financial commitment, or is greenlit, with, for example, the establishment of a dedicated production office, the hiring of key crew members, and includes, but is not limited to, activities that include location scouting and execution of contracts with vendors of equipment and stage space", "", by rfl⟩
def clause1369 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 44, "(13) ",
   .meaning "Principal photography" .means "the phase of production during which the motion picture is actually shot, as distinguished from preproduction and postproduction", "", by rfl⟩
def clause1370 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 45, "(14) ",
   .meaning "Production period" .means "the period\n\t\t\t\t\t\tbeginning with preproduction and ending upon completion of postproduction", "", by rfl⟩
def clause1371 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 46, "(15) ",
   .meaning "Qualified entity" .means "a personal service corporation as defined in Section 269A(b)(1) of the Internal Revenue Code, a payroll services corporation, or any entity receiving qualified wages with respect to services performed by a qualified individual", "", by rfl⟩
def clause1372 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 47, "(16) ",
   .meaning "Qualified expenditures" .means "amounts paid or incurred for tangible personal property purchased or leased, and used, within this state in the production of a qualified motion picture and payments, including qualified wages, for services performed within this state in the production of a qualified motion picture", "", by rfl⟩
def clause1373 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 48, "(17) (A) ",
   .meaning "Qualified individual" .means "any individual who performs services during the production period in an activity related to the production of a\n\t\t\t\t\t\tqualified motion picture", "", by rfl⟩
def clause1374 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 58, "(vi) (I) A pilot for a new television series that is longer than 40 minutes of running time, exclusive of commercials, that is produced in California, and with a minimum production\n\t\t\t\t\t\tbudget of one million dollars ($1,000,000). For purposes of the credit allowed in subdivision (k), this subclause shall only apply for ",
   .period ⟨true, true, .before, ⟨2025, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1375 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 59, "(II) For ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", and only for purposes of the credit allowed in subdivision (k), a pilot for a new live action or animated series that is at least 20 minutes of running time, exclusive of commercials, and is produced in California with a minimum production budget of one million dollars ($1,000,000) per episode.", by rfl⟩
def clause1376 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 60, "(vii) For ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", and only for purposes of the credit allowed in subdivision (k), a live action or animated series, averaging across a season at least 20 minutes of running time per episode, exclusive of commercials, that is produced in California, with a minimum production budget of one million dollars\n\t\t\t\t\t\t($1,000,000) per episode.", by rfl⟩
def clause1377 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 61, "(viii) For ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", and only for purposes of the credit allowed in subdivision (k), an animated film that is produced in California, with a minimum production budget of one million dollars ($1,000,000).", by rfl⟩
def clause1378 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 62, "(ix) For ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", and only for purposes of the credit allowed in subdivision (k), a large-scale competition show, not including traditional reality, game shows, talk shows, or docufollow television programming, that is produced in California, with a minimum production budget of one million dollars ($1,000,000) per episode.", by rfl⟩
def clause1379 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 70, "(19) (A) ",
   .meaning "Qualified taxpayer" .means "a taxpayer, or a single member limited liability company that is disregarded for tax purposes pursuant to Section 23038, who has paid or incurred qualified expenditures, participated in the Career Readiness requirement in Section 23695 and has been issued a credit certificate by the California Film Commission pursuant to subdivision (g)", "", by rfl⟩
def clause1380 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 73, "(20) ",
   .meaning "Qualified visual effects" .means "visual effects where at least 75 percent or a minimum of ten million dollars ($10,000,000) of the qualified expenditures for the visual effects are paid or incurred in California", "", by rfl⟩
def clause1381 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 84, "(22) ",
   .meaning "Recurring television series" .means "any television series that was previously approved and issued a credit allocation letter under this section", "", by rfl⟩
def clause1382 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 85, "(23) ",
   .meaning "Residual compensation" .means "supplemental compensation paid at the time that a motion picture is exhibited through new use, reuse, clip use, or in secondary markets, as distinguished from payments made during production", "", by rfl⟩
def clause1383 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 86, "(24) ",
   .meaning "Reuse" .means "any use of a qualified motion picture in the same medium for which it was created, following the initial use in that medium", "", by rfl⟩
def clause1384 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 87, "(25) ",
   .meaning "Secondary markets" .means "media in which a qualified motion picture is exhibited following the initial media in which it is exhibited", "", by rfl⟩
def clause1385 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 88, "(26) ",
   .meaning "Television\n\t\t\t\t\t\tseries that relocated to California" .means "a television series, without regard to episode length or initial media exhibition, with a minimum production budget of one million dollars ($1,000,000) per episode, that filmed at least 75 percent of principal photography days in its most recent season outside of California or has filmed all seasons outside of California and for which the taxpayer certifies that the credit provided pursuant to this section is the primary reason for relocating to California", "", by rfl⟩
def clause1386 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 157, "(v) Notwithstanding any other law, any television series, relocating television series, or any new television series based on a pilot for a new television series that has been approved and issued a credit allocation by the California Film Commission under this section, including subdivision (k), Section 17053.98, including subdivision (k), or Section 17053.85, 17053.95,\n\t\t\t\t\t\t23685, or 23695 shall be issued a credit for each subsequent season, for the life of that television series whenever credits are allocated within a fiscal year. For ",
   .period ⟨true, true, .before, ⟨2025, 1, 1⟩, none⟩, ", the California Film Commission shall limit the amount of credits any recurring television series receives in a subsequent season to no more than the amount reserved in its prior fiscal year Credit Allocation Letter or Letters, or if no amounts were reserved in the prior fiscal year, the most immediate prior fiscal year in which a Credit Allocation Letter or Letters were received. For taxable years beginning on or after January 1, 2025, the California Film Commission shall limit the amount of credits any recurring television series receives in a subsequent season to no more than the recurring television allocation amount, as defined in paragraph (23) of subdivision (b) of Section 23698.1. In the event that insufficient tax credits are available to fund all recurring television series pursuant to this\n\t\t\t\t\t\tclause for any fiscal year or in the event the California Film Commission projects, in collaboration with the Department of Finance, that there will be insufficient tax credits available to fund all recurring television series in either of the subsequent two fiscal years, the California Film Commission shall make the following adjustments in the order given until the shortfall, or any projected shortfall for the two subsequent fiscal years, for recurring television series is eliminated:", by rfl⟩
def clause1387 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 157, "(v) Notwithstanding any other law, any television series, relocating television series, or any new television series based on a pilot for a new television series that has been approved and issued a credit allocation by the California Film Commission under this section, including subdivision (k), Section 17053.98, including subdivision (k), or Section 17053.85, 17053.95,\n\t\t\t\t\t\t23685, or 23695 shall be issued a credit for each subsequent season, for the life of that television series whenever credits are allocated within a fiscal year. For taxable years beginning before January 1, 2025, the California Film Commission shall limit the amount of credits any recurring television series receives in a subsequent season to no more than the amount reserved in its prior fiscal year Credit Allocation Letter or Letters, or if no amounts were reserved in the prior fiscal year, the most immediate prior fiscal year in which a Credit Allocation Letter or Letters were received. For ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", the California Film Commission shall limit the amount of credits any recurring television series receives in a subsequent season to no more than the recurring television allocation amount, as defined in paragraph (23) of subdivision (b) of Section 23698.1. In the event that insufficient tax credits are available to fund all recurring television series pursuant to this\n\t\t\t\t\t\tclause for any fiscal year or in the event the California Film Commission projects, in collaboration with the Department of Finance, that there will be insufficient tax credits available to fund all recurring television series in either of the subsequent two fiscal years, the California Film Commission shall make the following adjustments in the order given until the shortfall, or any projected shortfall for the two subsequent fiscal years, for recurring television series is eliminated:", by rfl⟩
def clause1388 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 215, "(k) (1) For ",
   .period ⟨true, true, .since, ⟨2022, 1, 1⟩, (some (", and ", ⟨2032, 1, 1⟩))⟩, ", there shall be allowed to a\n\t\t\t\t\t\tqualified taxpayer a credit against the “tax,” as defined in Section 23036, subject to allocation by the California Film Commission, in an amount equal to:", by rfl⟩
def clause1389 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 228, "(iii) For ",
   .period ⟨true, true, .before, ⟨2025, 1, 1⟩, none⟩, ", is produced by a qualified taxpayer that is either of the following:", by rfl⟩
def clause1390 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 234, "(i) A statement of the diversity goals the motion picture will seek to achieve in terms of qualified wages paid by race, ethnicity, gender, disability status, and\n\t\t\t\t\t\tfor ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", veteran status.", by rfl⟩
def clause1391 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 237, "(B) The diversity workplan shall include goals that are broadly reflective of California’s population, in terms of race, ethnicity, gender, disability status, and for ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", veteran status. For taxable years beginning on or after January 1, 2025, the\n\t\t\t\t\t\tdiversity workplan shall indicate the ZIP Code for those members of the workforce whose wages are qualified expenditures and those whose wages are not qualified expenditures.", by rfl⟩
def clause1392 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 237, "(B) The diversity workplan shall include goals that are broadly reflective of California’s population, in terms of race, ethnicity, gender, disability status, and for taxable years beginning on or after January 1, 2025, veteran status. For ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", the\n\t\t\t\t\t\tdiversity workplan shall indicate the ZIP Code for those members of the workforce whose wages are qualified expenditures and those whose wages are not qualified expenditures.", by rfl⟩
def clause1393 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 251, "(B) The California Film Commission, commencing with fiscal year 2021–22, shall allocate tax credits each year to qualified motion pictures meeting the criteria of this subdivision. The total amount of credits that may be allocated under this subdivision is one hundred fifty million dollars ($150,000,000). For ",
   .period ⟨true, true, .before, ⟨2025, 1, 1⟩, none⟩, ", the amount of credit that may be allocated to a qualified motion picture under this subdivision shall not exceed the greater of twelve million dollars ($12,000,000), or seven hundred fifty thousand dollars ($750,000) per episode, for a\n\t\t\t\t\t\tseason of a television series. For taxable years beginning on or after January 1, 2025, the amount of credit that may be allocated to a qualified motion picture under this subdivision shall not exceed the greater of twenty-one million dollars ($21,000,000) or one million three hundred thousand dollars ($1,300,000) per episode, for a season of a television series. Recurring television series receiving an initial allocation under this subdivision shall be allocated for subsequent seasons no more than allowed under this paragraph.", by rfl⟩
def clause1394 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 251, "(B) The California Film Commission, commencing with fiscal year 2021–22, shall allocate tax credits each year to qualified motion pictures meeting the criteria of this subdivision. The total amount of credits that may be allocated under this subdivision is one hundred fifty million dollars ($150,000,000). For taxable years beginning before January 1, 2025, the amount of credit that may be allocated to a qualified motion picture under this subdivision shall not exceed the greater of twelve million dollars ($12,000,000), or seven hundred fifty thousand dollars ($750,000) per episode, for a\n\t\t\t\t\t\tseason of a television series. For ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", the amount of credit that may be allocated to a qualified motion picture under this subdivision shall not exceed the greater of twenty-one million dollars ($21,000,000) or one million three hundred thousand dollars ($1,300,000) per episode, for a season of a television series. Recurring television series receiving an initial allocation under this subdivision shall be allocated for subsequent seasons no more than allowed under this paragraph.", by rfl⟩
def clause1395 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 275, "(14) (A) Except as provided in subparagraph (B), the changes made to this subdivision by the act adding this paragraph shall apply to ",
   .period ⟨true, true, .since, ⟨2023, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1396 : Clause snapshot :=
  ⟨(103, 21), "RTC23698.3.202635411", 3, "(2) ",
   .meaning "Qualified alternative soundstage" .means "any soundstage or soundstages in California utilized by a production during the term of a qualified sublease", "", by rfl⟩
def clause1397 : Clause snapshot :=
  ⟨(103, 21), "RTC23698.3.202635411", 4, "(3) ",
   .meaning "Qualified sublease" .means "a sublease of a soundstage that is, or is part of, a certified studio construction project to any organization directly associated with, as determined by the California Film Commission, the Los Angeles 2028 Olympic and Paralympic Games, including, but not limited to, LA28, the United States Olympic and Paralympic Committee, and the International Olympic Committee", "", by rfl⟩
def clause1398 : Clause snapshot :=
  ⟨(104, 0), "RTC23701a.200086291", 2, "(b) The amendments to this section by the act adding this subdivision shall be applied in the computation of taxes for ",
   .period ⟨true, true, .since, ⟨1983, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1399 : Clause snapshot :=
  ⟨(104, 17), "RTC23701t.200362291", 20, "(g) ",
   .window "The amendments made to this section by the act adding this subdivision" .yearsFrom ⟨1998, 1, 1⟩, "", by rfl⟩
def g1200 := [clause1200, clause1201, clause1202, clause1203, clause1204, clause1205, clause1206, clause1207, clause1208, clause1209, clause1210, clause1211, clause1212, clause1213, clause1214, clause1215, clause1216, clause1217, clause1218, clause1219, clause1220, clause1221, clause1222, clause1223, clause1224, clause1225, clause1226, clause1227, clause1228, clause1229, clause1230, clause1231, clause1232, clause1233, clause1234, clause1235, clause1236, clause1237, clause1238, clause1239, clause1240, clause1241, clause1242, clause1243, clause1244, clause1245, clause1246, clause1247, clause1248, clause1249, clause1250, clause1251, clause1252, clause1253, clause1254, clause1255, clause1256, clause1257, clause1258, clause1259, clause1260, clause1261, clause1262, clause1263, clause1264, clause1265, clause1266, clause1267, clause1268, clause1269, clause1270, clause1271, clause1272, clause1273, clause1274, clause1275, clause1276, clause1277, clause1278, clause1279, clause1280, clause1281, clause1282, clause1283, clause1284, clause1285, clause1286, clause1287, clause1288, clause1289, clause1290, clause1291, clause1292, clause1293, clause1294, clause1295, clause1296, clause1297, clause1298, clause1299, clause1300, clause1301, clause1302, clause1303, clause1304, clause1305, clause1306, clause1307, clause1308, clause1309, clause1310, clause1311, clause1312, clause1313, clause1314, clause1315, clause1316, clause1317, clause1318, clause1319, clause1320, clause1321, clause1322, clause1323, clause1324, clause1325, clause1326, clause1327, clause1328, clause1329, clause1330, clause1331, clause1332, clause1333, clause1334, clause1335, clause1336, clause1337, clause1338, clause1339, clause1340, clause1341, clause1342, clause1343, clause1344, clause1345, clause1346, clause1347, clause1348, clause1349, clause1350, clause1351, clause1352, clause1353, clause1354, clause1355, clause1356, clause1357, clause1358, clause1359, clause1360, clause1361, clause1362, clause1363, clause1364, clause1365, clause1366, clause1367, clause1368, clause1369, clause1370, clause1371, clause1372, clause1373, clause1374, clause1375, clause1376, clause1377, clause1378, clause1379, clause1380, clause1381, clause1382, clause1383, clause1384, clause1385, clause1386, clause1387, clause1388, clause1389, clause1390, clause1391, clause1392, clause1393, clause1394, clause1395, clause1396, clause1397, clause1398, clause1399]
end California.Statute
