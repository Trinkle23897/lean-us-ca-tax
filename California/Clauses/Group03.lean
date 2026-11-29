import California.Snapshot
import California.Reading

namespace California.Statute
open Code
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def clause600 : Clause snapshot :=
  ⟨(39, 8), "RTC17156.2.202523124", 0, "(a) ",
   .irc "139C" "certain disability-related first responder retirement payments" .shall, "", by rfl⟩
def clause601 : Clause snapshot :=
  ⟨(39, 8), "RTC17156.2.202523124", 1, "(b) This section shall apply to amounts received with respect to ",
   .period ⟨true, true, .since, ⟨2027, 1, 1⟩, none⟩, ".", by rfl⟩
def clause602 : Clause snapshot :=
  ⟨(39, 11), "RTC17157.5.20251715", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2024, 1, 1⟩, (some (", and ", ⟨2029, 1, 1⟩))⟩, ", gross income does not include any Chiquita Canyon elevated temperature landfill event payment amount received by a taxpayer.", by rfl⟩
def clause603 : Clause snapshot :=
  ⟨(39, 11), "RTC17157.5.20251715", 2, "(1) ",
   .meaning "Chiquita Canyon elevated temperature landfill event" .means "the elevated temperature landfill event, beginning on May 1, 2022, that occurred beneath the Chiquita Canyon Landfill in the County of Los Angeles, California", "", by rfl⟩
def clause604 : Clause snapshot :=
  ⟨(39, 12), "RTC17158.1.202319622", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2020, 1, 1⟩, (some (", and ", ⟨2025, 1, 1⟩))⟩, ", gross income does not include grant allocations received by a taxpayer pursuant to the California Microbusiness COVID-19 Relief Program that is administered by the Office of Small Business Advocate pursuant to Article 9 (commencing with Section 12100.90) of Chapter 1.6 of Part 2 of Division 3 of Title 2 of the Government Code.", by rfl⟩
def clause605 : Clause snapshot :=
  ⟨(39, 13), "RTC17158.2.2022311", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2020, 1, 1⟩, none⟩, ", gross income does not include any amount awarded as a restaurant revitalization grant pursuant to Section 9009c of Title 15 of the United States Code.", by rfl⟩
def clause606 : Clause snapshot :=
  ⟨(39, 13), "RTC17158.2.2022311", 1, "(b) (1) Notwithstanding Section 17280, for ",
   .period ⟨true, true, .since, ⟨2020, 1, 1⟩, none⟩, ", paragraph (2) of Section 9673 of the American Rescue Plan Act of 2021 (Public Law 117-2) shall apply, except as provided.", by rfl⟩
def clause607 : Clause snapshot :=
  ⟨(39, 13), "RTC17158.2.2022311", 4, "(d) ",
   .window "This section" .operativeYearsFrom ⟨2020, 1, 1⟩, "", by rfl⟩
def clause608 : Clause snapshot :=
  ⟨(39, 14), "RTC17158.20227364", 1, "(1) For ",
   .period ⟨true, true, .since, ⟨2020, 1, 1⟩, (some (", and ", ⟨2030, 1, 1⟩))⟩, ", grant allocations received by a taxpayer pursuant to the COVID-19 Relief Grant that is administered by the Office of Small Business Advocate, is funded by Executive Order No. E 20/21-182, and is described in a letter from the Department of Finance to the Joint Legislative Budget Committee, dated December 17, 2020, entitled, “Disaster Response-Emergency Operations Account Request—Increased Funding for the California Rebuilding Fund and Funding to Support a New COVID-19 Relief Grant for Small Businesses.”", by rfl⟩
def clause609 : Clause snapshot :=
  ⟨(39, 14), "RTC17158.20227364", 3, "(3) For ",
   .period ⟨true, true, .since, ⟨2020, 9, 1⟩, (some (", and ", ⟨2030, 1, 1⟩))⟩, ", grant allocations received by a taxpayer pursuant to the California Venues Grant Program established by Section 12100.83.5 of the Government Code.", by rfl⟩
def clause610 : Clause snapshot :=
  ⟨(39, 14), "RTC17158.20227364", 4, "(4) For ",
   .period ⟨true, true, .since, ⟨2021, 1, 1⟩, (some (", and ", ⟨2030, 1, 1⟩))⟩, ", grant allocations received by a taxpayer pursuant to the California Small Business and Nonprofit COVID-19 Supplemental Paid Sick Leave Relief Grant Program established by Section 12100.975 of the Government Code.", by rfl⟩
def clause611 : Clause snapshot :=
  ⟨(39, 15), "RTC17158.3.2022312", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2019, 1, 1⟩, none⟩, ", gross income does not include any amount awarded as a shuttered venue operator grant pursuant to Section 9009a of Title 15 of the United States Code.", by rfl⟩
def clause612 : Clause snapshot :=
  ⟨(39, 15), "RTC17158.3.2022312", 1, "(b) (1) Notwithstanding Section 17280, for ",
   .period ⟨true, true, .since, ⟨2019, 1, 1⟩, none⟩, ", subsection (d) of Section 278 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall apply, except as provided.", by rfl⟩
def clause613 : Clause snapshot :=
  ⟨(39, 15), "RTC17158.3.2022312", 8, "(2) ",
   .meaning "Publicly-traded company" .means "a publicly-traded entity\n\t\t\t\t  as described in Section 342 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260)", "", by rfl⟩
def clause614 : Clause snapshot :=
  ⟨(39, 15), "RTC17158.3.2022312", 9, "(d) ",
   .window "This section" .operativeYearsFrom ⟨2019, 1, 1⟩, "", by rfl⟩
def clause615 : Clause snapshot :=
  ⟨(40, 2), "RTC17201.1.202523127", 1, "(b) ",
   .irc "217(k)" "the suspension of the moving expense deduction for taxable years 2018 to 2025" .shallNot, "", by rfl⟩
def clause616 : Clause snapshot :=
  ⟨(40, 6), "RTC17201.4.200569119", 0, "",
   .irc "179B" "deductions for capital costs incurred in complying with Environmental Protection Agency sulfur regulations" .shallNot, "", by rfl⟩
def clause617 : Clause snapshot :=
  ⟨(40, 7), "RTC17201.5.200569120", 0, "",
   .irc "181" "treatment of certain qualified film and television productions" .shallNot, "", by rfl⟩
def clause618 : Clause snapshot :=
  ⟨(40, 8), "RTC17201.6.202523129", 0, "",
   .irc "199A" "qualified business income" .shallNot, "", by rfl⟩
def clause619 : Clause snapshot :=
  ⟨(40, 13), "RTC17204.202523130", 0, "(a) ",
   .irc "165(h)(3)" "special rules for losses in federally declared disasters" .shallNot, "", by rfl⟩
def clause620 : Clause snapshot :=
  ⟨(40, 13), "RTC17204.202523130", 1, "(b) ",
   .irc "165(h)(5)" "limitation for taxable years 2018 to 2025" .shallNot, "", by rfl⟩
def clause621 : Clause snapshot :=
  ⟨(40, 18), "RTC17207.14.20232851", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2014, 1, 1⟩, (some (", and ", ⟨2029, 1, 1⟩))⟩, ", Section 165(i) of the Internal Revenue Code, relating to disaster losses, shall be applicable to any loss sustained as a result of any disaster occurring in any city, county, or city and county in this state that is proclaimed by the Governor to be in a state of emergency.", by rfl⟩
def clause622 : Clause snapshot :=
  ⟨(40, 19), "RTC17207.2.20104495", 3, "(c) ",
   .meaning "Excess disaster loss" .means "a disaster loss computed pursuant to Section 165 of the Internal Revenue Code which exceeds the adjusted taxable income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the adjusted taxable income of the year preceding the loss", "", by rfl⟩
def clause623 : Clause snapshot :=
  ⟨(40, 20), "RTC17207.20092992", 46, "(c) ",
   .meaning "Excess disaster loss" .means "a disaster loss computed pursuant to Section 165 of the Internal Revenue Code which exceeds the adjusted taxable income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the adjusted taxable income of the year preceding the loss", "", by rfl⟩
def clause624 : Clause snapshot :=
  ⟨(40, 21), "RTC17207.3.20104616", 3, "(c) ",
   .meaning "Excess disaster loss" .means "a disaster loss computed pursuant to Section 165 of the Internal Revenue Code which exceeds the adjusted taxable income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the adjusted taxable income of the year preceding the loss", "", by rfl⟩
def clause625 : Clause snapshot :=
  ⟨(40, 23), "RTC17207.6.20104475", 7, "(c) ",
   .meaning "Excess disaster loss" .means "a disaster loss computed pursuant to Section 165 of the Internal Revenue Code which exceeds the adjusted taxable income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the adjusted\n\t\t\t\t\t\ttaxable income of the year preceding the loss", "", by rfl⟩
def clause626 : Clause snapshot :=
  ⟨(41, 0), "RTC17207.7.2015303469", 3, "(c) ",
   .meaning "Excess disaster loss" .means "a disaster loss computed pursuant to Section 165 of the Internal Revenue Code which exceeds the adjusted taxable income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the adjusted taxable income of the year preceding the loss", "", by rfl⟩
def clause627 : Clause snapshot :=
  ⟨(41, 1), "RTC17207.8.2015303470", 3, "(c) ",
   .meaning "Excess disaster loss" .means "a disaster loss computed pursuant to Section 165 of the Internal Revenue Code which exceeds the adjusted taxable income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the adjusted taxable income of the year preceding the loss", "", by rfl⟩
def clause628 : Clause snapshot :=
  ⟨(41, 2), "RTC17208.1.200152", 7, "(6) ",
   .meaning "Publicly owned utility company loan or financial indebtedness" .means "any amount borrowed from a publicly owned utility company to finance the acquisition and installation of energy efficient products and equipment installed or applied to a qualified residence located in this state", "", by rfl⟩
def clause629 : Clause snapshot :=
  ⟨(41, 3), "RTC17209.20243419", 0, "(a) For each ",
   .period ⟨false, true, .since, ⟨2020, 1, 1⟩, (some (", and ", ⟨2030, 1, 1⟩))⟩, ", Section 280E of the Internal Revenue Code, relating to expenditures in connection with the illegal sale of drugs, shall not apply to the carrying on of any trade or business that is commercial cannabis activity by a licensee.", by rfl⟩
def clause630 : Clause snapshot :=
  ⟨(41, 3), "RTC17209.20243419", 2, "(c) ",
   .window "This section" .ends ⟨2030, 12, 1⟩, "", by rfl⟩
def clause631 : Clause snapshot :=
  ⟨(41, 5), "RTC17215.1.200569126.5", 0, "",
   .irc "220(f)(5)" "rollover contributions" .shallNot, "", by rfl⟩
def clause632 : Clause snapshot :=
  ⟨(41, 6), "RTC17215.201535912", 2, "(c) The amendments made to this section by the act adding this subdivision shall apply to disbursements made during ",
   .period ⟨true, true, .since, ⟨2016, 1, 1⟩, none⟩, ".", by rfl⟩
def clause633 : Clause snapshot :=
  ⟨(41, 7), "RTC17215.4.200569126.6", 0, "",
   .irc "223" "health savings accounts" .shallNot, "", by rfl⟩
def clause634 : Clause snapshot :=
  ⟨(41, 8), "RTC17220.202523133", 1, "(b) ",
   .irc "164(b)(5)" "general sales taxes" .shallNot, "", by rfl⟩
def clause635 : Clause snapshot :=
  ⟨(41, 8), "RTC17220.202523133", 2, "(c) ",
   .irc "164(b)(6)" "the limitation on individual deductions for taxable years 2018 to 2025" .shallNot, "", by rfl⟩
def clause636 : Clause snapshot :=
  ⟨(41, 10), "RTC17224.19904529", 1, "(a) For ",
   .period ⟨true, true, .since, ⟨1987, 1, 1⟩, none⟩, ", and before the taxable year in which the debt obligation matures or is sold, exchanged, or otherwise disposed, the amount deductible under this part is the same as the amount deductible on the federal tax return.", by rfl⟩
def clause637 : Clause snapshot :=
  ⟨(41, 10), "RTC17224.19904529", 2, "(b) The difference between the amount deductible on the federal tax return and the amount allowable under this part,\n\t\t\t\t\t\twith respect to obligations issued after December 31, 1984, for ",
   .period ⟨true, true, .before, ⟨1987, 1, 1⟩, none⟩, ", shall be allowed as a deduction in the taxable year in which the debt obligation matures or is sold, exchanged, or otherwise disposed.", by rfl⟩
def clause638 : Clause snapshot :=
  ⟨(41, 11), "RTC17225.202623610", 0, "(a) ",
   .irc "163(h)(3)(E)" "mortgage insurance premiums treated as interest" .shallNot, "", by rfl⟩
def clause639 : Clause snapshot :=
  ⟨(41, 11), "RTC17225.202623610", 1, "(b) ",
   .irc "163(h)(3)(F)" "special rules for taxable years 2018 to 2025" .shallNot, "", by rfl⟩
def clause640 : Clause snapshot :=
  ⟨(41, 11), "RTC17225.202623610", 2, "(c) ",
   .irc "163(j)" "limitation on business interest" .shallNot, "", by rfl⟩
def clause641 : Clause snapshot :=
  ⟨(41, 12), "RTC17228.20147921", 0, "For ",
   .period ⟨true, true, .since, ⟨2014, 1, 1⟩, none⟩, ", a deduction shall not be allowed for the amount of any fine or penalty paid or incurred by an owner of all or part of a professional sports franchise, where that fine or penalty is assessed or imposed by the professional sports league that includes that franchise.", by rfl⟩
def clause642 : Clause snapshot :=
  ⟨(41, 15), "RTC17241.202523135", 0, "Section 213(a) of the Internal Revenue Code, relating to allowance of deduction, is modified by substituting “7.5 percent” for “10 percent” for ",
   .period ⟨true, true, .before, ⟨2021, 1, 1⟩, none⟩, ".", by rfl⟩
def clause643 : Clause snapshot :=
  ⟨(41, 16), "RTC17250.1.202523137", 0, "(a) ",
   .irc "170(b)(1)(A)(ix)" "percentage limitations" .shallNot, "", by rfl⟩
def clause644 : Clause snapshot :=
  ⟨(41, 16), "RTC17250.1.202523137", 1, "(b) ",
   .irc "170(b)(1)(G)" "increased limitation for cash contributions" .shallNot, "", by rfl⟩
def clause645 : Clause snapshot :=
  ⟨(41, 17), "RTC17250.2.202523138", 0, "",
   .irc "170(p)" "special rule for taxpayers who do not elect to itemize deductions" .shallNot, "", by rfl⟩
def clause646 : Clause snapshot :=
  ⟨(41, 18), "RTC17250.202623612", 2, "(2) ",
   .irc "168(b)(3)(G)" "" .shallNot, "", by rfl⟩
def clause647 : Clause snapshot :=
  ⟨(41, 18), "RTC17250.202623612", 3, "(3) (A) Section 168(e)(3) of the Internal Revenue Code, relating to classification of certain property, is modified to provide that any grapevine, replaced in a\n\t\t\t\t\t\tvineyard in California in any ",
   .period ⟨false, true, .since, ⟨1992, 1, 1⟩, none⟩, ", as a direct result of a phylloxera infestation in that vineyard, or replaced in a vineyard in California in any taxable year beginning on or after January 1, 1997, as a direct result of Pierce’s disease in that vineyard, shall be “five-year property,” rather than “10-year property.”", by rfl⟩
def clause648 : Clause snapshot :=
  ⟨(41, 18), "RTC17250.202623612", 3, "(3) (A) Section 168(e)(3) of the Internal Revenue Code, relating to classification of certain property, is modified to provide that any grapevine, replaced in a\n\t\t\t\t\t\tvineyard in California in any taxable year beginning on or after January 1, 1992, as a direct result of a phylloxera infestation in that vineyard, or replaced in a vineyard in California in any ",
   .period ⟨false, true, .since, ⟨1997, 1, 1⟩, none⟩, ", as a direct result of Pierce’s disease in that vineyard, shall be “five-year property,” rather than “10-year property.”", by rfl⟩
def clause649 : Clause snapshot :=
  ⟨(41, 18), "RTC17250.202623612", 4, "(B) Section 168(g)(3) of the Internal Revenue Code, relating to special rules for determining class life, is modified to provide that any grapevine, replaced in a vineyard in California in any ",
   .period ⟨false, true, .since, ⟨1992, 1, 1⟩, none⟩, ", as a direct result of a phylloxera infestation in that vineyard, or replaced in a vineyard in California in any taxable year beginning on or after January 1, 1997, as a direct result of Pierce’s disease in that vineyard, shall have a class\n\t\t\t\t\t\tlife of 10 years.", by rfl⟩
def clause650 : Clause snapshot :=
  ⟨(41, 18), "RTC17250.202623612", 4, "(B) Section 168(g)(3) of the Internal Revenue Code, relating to special rules for determining class life, is modified to provide that any grapevine, replaced in a vineyard in California in any taxable year beginning on or after January 1, 1992, as a direct result of a phylloxera infestation in that vineyard, or replaced in a vineyard in California in any ",
   .period ⟨false, true, .since, ⟨1997, 1, 1⟩, none⟩, ", as a direct result of Pierce’s disease in that vineyard, shall have a class\n\t\t\t\t\t\tlife of 10 years.", by rfl⟩
def clause651 : Clause snapshot :=
  ⟨(41, 18), "RTC17250.202623612", 6, "(4) ",
   .irc "168(e)(3)(B)(vii)" "" .shallNot, "", by rfl⟩
def clause652 : Clause snapshot :=
  ⟨(41, 18), "RTC17250.202623612", 9, "(7) ",
   .irc "168(e)(6)" "qualified improvement property" .shallNot, "", by rfl⟩
def clause653 : Clause snapshot :=
  ⟨(41, 18), "RTC17250.202623612", 11, "(A) ",
   .irc "168(g)(1)(F)" "" .shallNot, "", by rfl⟩
def clause654 : Clause snapshot :=
  ⟨(41, 18), "RTC17250.202623612", 12, "(B) ",
   .irc "168(g)(1)(G)" "" .shallNot, "", by rfl⟩
def clause655 : Clause snapshot :=
  ⟨(41, 18), "RTC17250.202623612", 14, "(D) ",
   .irc "168(g)(8)" "electing real property trade or business" .shallNot, "", by rfl⟩
def clause656 : Clause snapshot :=
  ⟨(41, 18), "RTC17250.202623612", 16, "(10) ",
   .irc "168(j)" "property on Indian reservations" .shallNot, "", by rfl⟩
def clause657 : Clause snapshot :=
  ⟨(41, 18), "RTC17250.202623612", 17, "(11) ",
   .irc "168(k)" "special allowance for certain property" .shallNot, "", by rfl⟩
def clause658 : Clause snapshot :=
  ⟨(41, 18), "RTC17250.202623612", 19, "(13) ",
   .irc "168(m)" "special allowance for certain reuse and recycling property" .shallNot, "", by rfl⟩
def clause659 : Clause snapshot :=
  ⟨(41, 19), "RTC17250.5.20101420", 3, "(3) ",
   .irc "167(g)(5)(E)" "treatment of distribution costs" .shallNot, "", by rfl⟩
def clause660 : Clause snapshot :=
  ⟨(41, 19), "RTC17250.5.20101420", 4, "(4) ",
   .irc "167(g)(7)" "treatment of participations and residuals" .shallNot, "", by rfl⟩
def clause661 : Clause snapshot :=
  ⟨(41, 19), "RTC17250.5.20101420", 5, "(b) ",
   .irc "167(h)" "amortization of geological and geophysical expenditures" .shallNot, "", by rfl⟩
def clause662 : Clause snapshot :=
  ⟨(41, 20), "RTC17255.202523139", 3, "(d) ",
   .irc "179(c)(2)" "elections" .shallNot, "", by rfl⟩
def clause663 : Clause snapshot :=
  ⟨(41, 20), "RTC17255.202523139", 4, "(e) ",
   .irc "179(d)(1)(A)(ii)" "" .doesNot, "", by rfl⟩
def clause664 : Clause snapshot :=
  ⟨(41, 20), "RTC17255.202523139", 5, "(f) ",
   .irc "179(e)" "special rules for qualified disaster assistance property" .shallNot, "", by rfl⟩
def clause665 : Clause snapshot :=
  ⟨(41, 21), "RTC17256.200569132", 0, "",
   .irc "179A" "deduction for clean-fuel vehicles and certain refueling property" .shallNot, "", by rfl⟩
def clause666 : Clause snapshot :=
  ⟨(41, 22), "RTC17257.2.20101423", 0, "",
   .irc "179D" "energy efficient commercial buildings deduction" .shallNot, "", by rfl⟩
def clause667 : Clause snapshot :=
  ⟨(41, 23), "RTC17257.20101422", 0, "",
   .irc "179C" "election to expense certain refineries" .shallNot, "", by rfl⟩
def clause668 : Clause snapshot :=
  ⟨(42, 0), "RTC17257.4.20101424", 0, "",
   .irc "179E" "election to expense advanced mine safety equipment" .shallNot, "", by rfl⟩
def clause669 : Clause snapshot :=
  ⟨(42, 2), "RTC17269.201126122", 6, "(2) ",
   .meaning "Club" .means "a club as defined in Division 9 (commencing with Section 23000) of the Business and Professions Code, except a club as defined in Section 23425 thereof", "", by rfl⟩
def clause670 : Clause snapshot :=
  ⟨(42, 4), "RTC17271.202523141", 1, "(b) ",
   .irc "162(m)(3)(C)" "covered employee" .shallNot, "", by rfl⟩
def clause671 : Clause snapshot :=
  ⟨(42, 5), "RTC17273.199914623.5", 0, "For each ",
   .period ⟨false, true, .since, ⟨1999, 1, 1⟩, none⟩, ", Section 162(l)(1) of the Internal Revenue Code, relating to applicable percentage, is modified to provide that Section 2002 of the Tax and Trade Relief Extension Act of 1998 (P.L. 105-277), relating to phase in of a 100-percent deduction for health insurance, shall apply.", by rfl⟩
def clause672 : Clause snapshot :=
  ⟨(42, 8), "RTC17275.2.20101425", 0, "",
   .irc "170(e)(3)(C)" "special rule for contributions of food inventory" .shallNot, "", by rfl⟩
def clause673 : Clause snapshot :=
  ⟨(42, 9), "RTC17275.4.20195112", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2014, 1, 1⟩, none⟩, ", a deduction for a charitable contribution to an educational organization that is a postsecondary institution or to the Key Worldwide Foundation, pursuant to Section 170 of the Internal Revenue Code, relating to charitable, etc., contributions and gifts, and a deduction for a business expense related to a payment to the Edge College and Career Network, LLC, pursuant to Section 162 of the Internal Revenue Code,\n\t\t\t\t\t\trelating to trade or business expenses, shall not be allowed to a taxpayer who meets all of the following conditions:", by rfl⟩
def clause674 : Clause snapshot :=
  ⟨(42, 10), "RTC17275.5.20243421", 1, "(b) ",
   .irc "170(f)(10)(F)" "excise tax on premiums paid" .shallNot, "", by rfl⟩
def clause675 : Clause snapshot :=
  ⟨(42, 10), "RTC17275.5.20243421", 3, "(d) ",
   .irc "170(f)(13)" "contributions of certain interests in buildings located in registered historic districts" .shallNot, "", by rfl⟩
def clause676 : Clause snapshot :=
  ⟨(42, 10), "RTC17275.5.20243421", 4, "(e) ",
   .irc "170(f)(18)" "contributions to donor advised funds" .shallNot, "", by rfl⟩
def clause677 : Clause snapshot :=
  ⟨(42, 13), "RTC17276.202623614", 1, "(a) (1) Net operating losses attributable to ",
   .period ⟨true, true, .before, ⟨1987, 1, 1⟩, none⟩, ", shall not be allowed.", by rfl⟩
def clause678 : Clause snapshot :=
  ⟨(42, 13), "RTC17276.202623614", 2, "(2) A net operating loss shall not be carried forward to any ",
   .period ⟨false, true, .before, ⟨1987, 1, 1⟩, none⟩, ".", by rfl⟩
def clause679 : Clause snapshot :=
  ⟨(42, 13), "RTC17276.202623614", 5, "(A) Fifty percent for any ",
   .period ⟨false, true, .before, ⟨2000, 1, 1⟩, none⟩, ".", by rfl⟩
def clause680 : Clause snapshot :=
  ⟨(42, 13), "RTC17276.202623614", 6, "(B) Fifty-five percent for any ",
   .period ⟨false, true, .since, ⟨2000, 1, 1⟩, (some (", and ", ⟨2002, 1, 1⟩))⟩, ".", by rfl⟩
def clause681 : Clause snapshot :=
  ⟨(42, 13), "RTC17276.202623614", 7, "(C) Sixty percent for any ",
   .period ⟨false, true, .since, ⟨2002, 1, 1⟩, (some (", and ", ⟨2004, 1, 1⟩))⟩, ".", by rfl⟩
def clause682 : Clause snapshot :=
  ⟨(42, 13), "RTC17276.202623614", 8, "(D) One hundred percent for any ",
   .period ⟨false, true, .since, ⟨2004, 1, 1⟩, none⟩, ".", by rfl⟩
def clause683 : Clause snapshot :=
  ⟨(42, 13), "RTC17276.202623614", 9, "(2) ",
   .irc "172(b)(2)(C)" "" .shallNot, "", by rfl⟩
def clause684 : Clause snapshot :=
  ⟨(42, 13), "RTC17276.202623614", 10, "(3) In the case of a taxpayer who has a net operating loss in any ",
   .period ⟨false, true, .since, ⟨1994, 1, 1⟩, none⟩, ", and who operates a new business during that taxable year, each of the following shall apply to each loss incurred\n\t\t\t\t\t\tduring the first three taxable years of operating the new business:", by rfl⟩
def clause685 : Clause snapshot :=
  ⟨(42, 13), "RTC17276.202623614", 16, "(4) In the case of a taxpayer who has a net operating loss in any ",
   .period ⟨false, true, .since, ⟨1994, 1, 1⟩, none⟩, ", and who operates an eligible small business during that taxable year, each of the following shall apply:", by rfl⟩
def clause686 : Clause snapshot :=
  ⟨(42, 13), "RTC17276.202623614", 22, "(5) In the case of a taxpayer who has a net operating loss in a ",
   .period ⟨false, true, .since, ⟨1994, 1, 1⟩, none⟩, ", and who operates a business that qualifies as both a new business and an eligible small business under this section, that business shall be treated as a new business for the first three taxable years of the new business.", by rfl⟩
def clause687 : Clause snapshot :=
  ⟨(42, 13), "RTC17276.202623614", 23, "(6) In the case of a taxpayer who has a net operating loss in a ",
   .period ⟨false, true, .since, ⟨1994, 1, 1⟩, none⟩, ", and who operates more than one business, and more than one of those businesses qualifies as either a new business or an eligible small business under\n\t\t\t\t\t\tthis section, paragraph (2) shall be applied first, except that if there is any remaining portion of the net operating loss after application of clause (i) of subparagraph (B) of that paragraph, paragraph (3) shall be applied to the remaining portion of the net operating loss as though that remaining portion of the net operating loss constituted the entire net operating loss.", by rfl⟩
def clause688 : Clause snapshot :=
  ⟨(42, 13), "RTC17276.202623614", 26, "(1) Net operating loss carrybacks shall not be allowed for any net\n\t\t\t\t\t\toperating losses attributable to ",
   .period ⟨true, true, .after, ⟨2018, 12, 31⟩, (some (", and ", ⟨2013, 1, 1⟩))⟩, ".", by rfl⟩
def clause689 : Clause snapshot :=
  ⟨(42, 13), "RTC17276.202623614", 27, "(2) A net operating loss attributable to ",
   .period ⟨true, true, .since, ⟨2013, 1, 1⟩, (some (", and ", ⟨2019, 1, 1⟩))⟩, ", shall be a net operating loss carryback to each of the two taxable years preceding the taxable year of the loss in lieu of the number of years provided therein.", by rfl⟩
def clause690 : Clause snapshot :=
  ⟨(42, 13), "RTC17276.202623614", 28, "(A) For a net operating loss attributable to a ",
   .period ⟨false, true, .since, ⟨2013, 1, 1⟩, (some (", and ", ⟨2014, 1, 1⟩))⟩, ", the amount of carryback to any taxable year shall not exceed 50 percent of the net operating loss.", by rfl⟩
def clause691 : Clause snapshot :=
  ⟨(42, 13), "RTC17276.202623614", 29, "(B) For a net operating loss attributable to a ",
   .period ⟨false, true, .since, ⟨2014, 1, 1⟩, none⟩, ", and before\n\t\t\t\t\t\tJanuary 1, 2015, the amount of carryback to any taxable year shall not exceed 75 percent of the net operating loss.", by rfl⟩
def clause692 : Clause snapshot :=
  ⟨(42, 13), "RTC17276.202623614", 30, "(C) For a net operating loss attributable to a ",
   .period ⟨false, true, .since, ⟨2015, 1, 1⟩, (some (", and ", ⟨2019, 1, 1⟩))⟩, ", the amount of carryback to any taxable year shall not exceed 100 percent of the net operating loss.", by rfl⟩
def clause693 : Clause snapshot :=
  ⟨(42, 13), "RTC17276.202623614", 31, "(3) A net operating loss carryback shall not be carried back to any ",
   .period ⟨false, true, .before, ⟨2011, 1, 1⟩, none⟩, ".", by rfl⟩
def clause694 : Clause snapshot :=
  ⟨(42, 13), "RTC17276.202623614", 32, "(d) (1) (A) For a net operating loss for any ",
   .period ⟨false, true, .since, ⟨1987, 1, 1⟩, (some (", and ", ⟨2000, 1, 1⟩))⟩, ", Section 172(b)(1)(A)(ii) of the Internal Revenue Code shall apply as it read on January 1, 2015, and is\n\t\t\t\t\t\tmodified to substitute “five taxable years” in lieu of “20 taxable years” except as otherwise provided in paragraphs (2) and (3).", by rfl⟩
def clause695 : Clause snapshot :=
  ⟨(42, 13), "RTC17276.202623614", 33, "(B) For a net operating loss for any ",
   .period ⟨false, true, .since, ⟨2000, 1, 1⟩, (some (", and ", ⟨2008, 1, 1⟩))⟩, ", Section 172(b)(1)(A)(ii)(I) of the Internal Revenue Code is modified to substitute “10 taxable years” in lieu of “20 taxable years.”", by rfl⟩
def clause696 : Clause snapshot :=
  ⟨(42, 13), "RTC17276.202623614", 34, "(C) ",
   .irc "172(b)(1)(A)" "years to which loss may be carried" .shallNot, "", by rfl⟩
def clause697 : Clause snapshot :=
  ⟨(42, 13), "RTC17276.202623614", 42, "(B) By two years for a net operating loss attributable to ",
   .period ⟨true, true, .before, ⟨1991, 1, 1⟩, none⟩, ".", by rfl⟩
def clause698 : Clause snapshot :=
  ⟨(42, 13), "RTC17276.202623614", 43, "(4) The net operating loss attributable to ",
   .period ⟨true, true, .since, ⟨1987, 1, 1⟩, (some (", and ", ⟨1994, 1, 1⟩))⟩, ", shall be a net operating loss carryover to each of the 10 taxable years following the year of the loss if it is incurred by a taxpayer that is under the jurisdiction of the court in a Title 11 or similar case at any time during the income year. The loss carryover provided in the preceding sentence does not apply to any loss incurred after the date the taxpayer is no longer under the jurisdiction of the court in\n\t\t\t\t\t\ta Title 11 or similar case.", by rfl⟩
def clause699 : Clause snapshot :=
  ⟨(42, 13), "RTC17276.202623614", 45, "(1) ",
   .meaning "Eligible small business" .means "any trade or business that has gross receipts, less returns and allowances, of less than one million dollars ($1,000,000) during the taxable year", "", by rfl⟩
def clause700 : Clause snapshot :=
  ⟨(42, 13), "RTC17276.202623614", 58, "(7) (A) For ",
   .period ⟨true, true, .since, ⟨1997, 1, 1⟩, none⟩, ", the term “new business” shall include any taxpayer that is engaged in biopharmaceutical activities or other biotechnology activities that are described in Codes 2833 to 2836, inclusive, of the Standard Industrial Classification (SIC) Manual\n\t\t\t\t\t\tpublished by the United States Office of Management and Budget, 1987 edition, and as further amended, and that has not received regulatory approval for any product from the Food and Drug Administration.", by rfl⟩
def clause701 : Clause snapshot :=
  ⟨(42, 13), "RTC17276.202623614", 61, "(ii) ",
   .meaning "Other\n\t\t\t\t\t\tbiotechnology activities" .means "activities consisting of the application of recombinant DNA technology to produce commercial products, as well as activities regarding pharmaceutical delivery systems designed to provide a measure of control over the rate, duration, and site of pharmaceutical delivery", "", by rfl⟩
def clause702 : Clause snapshot :=
  ⟨(42, 13), "RTC17276.202623614", 65, "(j) Except as otherwise provided, the amendments made by Chapter 107 of the Statutes of 2000 apply to net operating losses for ",
   .period ⟨true, true, .since, ⟨2000, 1, 1⟩, none⟩, ".", by rfl⟩
def clause703 : Clause snapshot :=
  ⟨(42, 14), "RTC17276.21.202623619", 0, "(a) Notwithstanding Sections 17276.2, 17276.5, and 17276.6, as those sections read on November 30, 2014, and Sections 17276, 17276.1, 17276.4, and 17276.7, as well as Section 172 of the Internal Revenue Code, relating to net operating loss deduction, no net operating loss deduction shall be allowed for any ",
   .period ⟨false, true, .since, ⟨2008, 1, 1⟩, (some (", and ", ⟨2012, 1, 1⟩))⟩, ".", by rfl⟩
def clause704 : Clause snapshot :=
  ⟨(42, 14), "RTC17276.21.202623619", 2, "(1) By\n\t\t\t\t\t\tone year, for losses incurred in ",
   .period ⟨true, true, .since, ⟨2010, 1, 1⟩, (some (", and ", ⟨2011, 1, 1⟩))⟩, ".", by rfl⟩
def clause705 : Clause snapshot :=
  ⟨(42, 14), "RTC17276.21.202623619", 3, "(2) By two years, for losses incurred in ",
   .period ⟨true, true, .since, ⟨2009, 1, 1⟩, (some (", and ", ⟨2010, 1, 1⟩))⟩, ".", by rfl⟩
def clause706 : Clause snapshot :=
  ⟨(42, 14), "RTC17276.21.202623619", 4, "(3) By three years, for losses incurred in ",
   .period ⟨true, true, .since, ⟨2008, 1, 1⟩, (some (", and ", ⟨2009, 1, 1⟩))⟩, ".", by rfl⟩
def clause707 : Clause snapshot :=
  ⟨(42, 14), "RTC17276.21.202623619", 5, "(4) By four years, for losses incurred in ",
   .period ⟨true, true, .before, ⟨2008, 1, 1⟩, none⟩, ".", by rfl⟩
def clause708 : Clause snapshot :=
  ⟨(42, 14), "RTC17276.21.202623619", 6, "(c) Notwithstanding subdivision (a), a net operating loss deduction shall be allowed for carryback of a net operating loss attributable to a ",
   .period ⟨false, true, .since, ⟨2013, 1, 1⟩, (some (", and ", ⟨2019, 1, 1⟩))⟩, ".", by rfl⟩
def clause709 : Clause snapshot :=
  ⟨(42, 14), "RTC17276.21.202623619", 8, "(1) For a ",
   .period ⟨false, true, .since, ⟨2008, 1, 1⟩, (some (", and ", ⟨2010, 1, 1⟩))⟩, ", this section does not apply to a taxpayer with net business income of less than five hundred thousand dollars ($500,000) for the taxable year. For purposes of this paragraph, business income means:", by rfl⟩
def clause710 : Clause snapshot :=
  ⟨(42, 14), "RTC17276.21.202623619", 12, "(2) For a ",
   .period ⟨false, true, .since, ⟨2010, 1, 1⟩, (some (", and ", ⟨2012, 1, 1⟩))⟩, ", this section does not apply to a taxpayer with modified adjusted gross income of less than three hundred thousand dollars ($300,000) for the taxable year. For purposes of this paragraph, “modified adjusted gross income” means the amount described in paragraph (2) of subdivision (h) of Section 17024.5, determined without regard to the deduction allowed under Section 172 of the Internal Revenue Code, relating to net operating loss deduction.", by rfl⟩
def clause711 : Clause snapshot :=
  ⟨(42, 15), "RTC17276.22.202623620", 0, "Notwithstanding Section 17276.2, 17276.5, or 17276.6, as those sections read on November 30, 2014, or Section 17276.1, 17276.4, or 17276.7 to the contrary, a net operating loss attributable to a ",
   .period ⟨false, true, .since, ⟨2008, 1, 1⟩, none⟩, ", shall be a net operating carryover to each of the 20 taxable years following the year of the loss, and a net operating loss attributable to a taxable year beginning on or after January 1, 2013, and before January 1, 2019, shall also be a net operating loss carryback to each of the two taxable years preceding the taxable year of loss.", by rfl⟩
def clause712 : Clause snapshot :=
  ⟨(42, 15), "RTC17276.22.202623620", 0, "Notwithstanding Section 17276.2, 17276.5, or 17276.6, as those sections read on November 30, 2014, or Section 17276.1, 17276.4, or 17276.7 to the contrary, a net operating loss attributable to a taxable year beginning on or after January 1, 2008, shall be a net operating carryover to each of the 20 taxable years following the year of the loss, and a net operating loss attributable to a ",
   .period ⟨false, true, .since, ⟨2013, 1, 1⟩, (some (", and ", ⟨2019, 1, 1⟩))⟩, ", shall also be a net operating loss carryback to each of the two taxable years preceding the taxable year of loss.", by rfl⟩
def clause713 : Clause snapshot :=
  ⟨(42, 16), "RTC17276.23.2022313", 0, "(a) Notwithstanding Sections 17276, 17276.1, 17276.4, 17276.7, and 17276.22, former Sections 17276.2, 17276.5, 17276.6, and 17276.20, and Section 172 of the Internal Revenue Code, a net operating loss deduction shall not be allowed for any ",
   .period ⟨false, true, .since, ⟨2020, 1, 1⟩, (some (", and ", ⟨2022, 1, 1⟩))⟩, ".", by rfl⟩
def clause714 : Clause snapshot :=
  ⟨(42, 16), "RTC17276.23.2022313", 2, "(1) By one year, for losses incurred in ",
   .period ⟨true, true, .since, ⟨2021, 1, 1⟩, (some (", and ", ⟨2022, 1, 1⟩))⟩, ".", by rfl⟩
def clause715 : Clause snapshot :=
  ⟨(42, 16), "RTC17276.23.2022313", 3, "(2) By two years, for losses incurred in ",
   .period ⟨true, true, .since, ⟨2020, 1, 1⟩, (some (", and ", ⟨2021, 1, 1⟩))⟩, ".", by rfl⟩
def clause716 : Clause snapshot :=
  ⟨(42, 16), "RTC17276.23.2022313", 4, "(3) By three years, for losses incurred in ",
   .period ⟨true, true, .before, ⟨2020, 1, 1⟩, none⟩, ".", by rfl⟩
def clause717 : Clause snapshot :=
  ⟨(42, 16), "RTC17276.23.2022313", 6, "(1) For a ",
   .period ⟨false, true, .since, ⟨2020, 1, 1⟩, (some (", and ", ⟨2022, 1, 1⟩))⟩, ", this section shall not apply to a taxpayer with a net business income of less than one million dollars ($1,000,000) for the taxable year.", by rfl⟩
def clause718 : Clause snapshot :=
  ⟨(42, 16), "RTC17276.23.2022313", 7, "(2) For a ",
   .period ⟨false, true, .since, ⟨2020, 1, 1⟩, (some (", and ", ⟨2022, 1, 1⟩))⟩, ", this section shall not apply to a taxpayer with a modified adjusted gross income of less than one million dollars ($1,000,000)\n\t\t\t\t  for the taxable year.", by rfl⟩
def clause719 : Clause snapshot :=
  ⟨(42, 16), "RTC17276.23.2022313", 14, "(3) ",
   .meaning "Passthrough entity" .means "a partnership or an S corporation", "", by rfl⟩
def clause720 : Clause snapshot :=
  ⟨(42, 16), "RTC17276.23.2022313", 15, "(e) ",
   .window "The amendments made to this section by the act adding this subdivision" .operativeYearsFrom ⟨2022, 1, 1⟩, "", by rfl⟩
def clause721 : Clause snapshot :=
  ⟨(42, 17), "RTC17276.24.202623621", 0, "(a) Notwithstanding Sections 17276.2, 17276.5, and 17276.6, as those sections read on November 30, 2014, Section 17276.20, as that section read on December 31, 2015, Sections 17276, 17276.1, 17276.4, 17276.7, and 17276.22, and Section 172 of the Internal Revenue Code, relating to net operating loss deduction, a net operating loss deduction shall not be allowed for any ",
   .period ⟨false, true, .since, ⟨2024, 1, 1⟩, (some (", and ", ⟨2027, 1, 1⟩))⟩, ".", by rfl⟩
def clause722 : Clause snapshot :=
  ⟨(42, 17), "RTC17276.24.202623621", 2, "(1) By one year, for losses incurred in ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, (some (", and ", ⟨2026, 1, 1⟩))⟩, ".", by rfl⟩
def clause723 : Clause snapshot :=
  ⟨(42, 17), "RTC17276.24.202623621", 3, "(2) By two years, for losses incurred in ",
   .period ⟨true, true, .since, ⟨2024, 1, 1⟩, (some (", and ", ⟨2025, 1, 1⟩))⟩, ".", by rfl⟩
def clause724 : Clause snapshot :=
  ⟨(42, 17), "RTC17276.24.202623621", 4, "(3) By three years, for losses incurred in ",
   .period ⟨true, true, .before, ⟨2024, 1, 1⟩, none⟩, ".", by rfl⟩
def clause725 : Clause snapshot :=
  ⟨(42, 17), "RTC17276.24.202623621", 5, "(c) For a ",
   .period ⟨false, true, .since, ⟨2024, 1, 1⟩, (some (", and ", ⟨2027, 1, 1⟩))⟩, ", this section shall not apply to a taxpayer that has either of the following:", by rfl⟩
def clause726 : Clause snapshot :=
  ⟨(42, 17), "RTC17276.24.202623621", 15, "(e) (1) For ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, (some (", and ", ⟨2026, 1, 1⟩))⟩, ", this section shall not apply if, by May 14, 2025, the Director of Finance determines that General Fund money over the multiyear forecast is sufficient without the revenue impact of the net operating loss suspension and credit limitation, and\n\t\t\t\t\t\tpursuant to legislation in the annual Budget Act to not apply this section of law.", by rfl⟩
def clause727 : Clause snapshot :=
  ⟨(42, 17), "RTC17276.24.202623621", 16, "(2) For ",
   .period ⟨true, true, .since, ⟨2026, 1, 1⟩, (some (", and ", ⟨2027, 1, 1⟩))⟩, ", this section shall not apply if, by May 14, 2026, the Director of Finance determines that General Fund money over the multiyear forecast is sufficient without the revenue impact of the net operating loss suspension and credit limitation, and pursuant to legislation in the annual Budget Act to not apply this section of law.", by rfl⟩
def clause728 : Clause snapshot :=
  ⟨(42, 18), "RTC17276.3.202623616", 0, "(a) Notwithstanding Sections 17276.2, 17276.5, and 17276.6, as those sections read on November 30, 2014, and Sections 17276, 17276.1, 17276.4, and 17276.7, as well as Section 172 of the Internal Revenue Code, relating to net operating loss deduction, no net operating loss deduction shall be allowed for any ",
   .period ⟨false, true, .since, ⟨2002, 1, 1⟩, (some (", and ", ⟨2004, 1, 1⟩))⟩, ".", by rfl⟩
def clause729 : Clause snapshot :=
  ⟨(42, 18), "RTC17276.3.202623616", 2, "(1) By one year, for losses incurred in ",
   .period ⟨true, true, .since, ⟨2002, 1, 1⟩, (some (", and ", ⟨2003, 1, 1⟩))⟩, ".", by rfl⟩
def clause730 : Clause snapshot :=
  ⟨(42, 18), "RTC17276.3.202623616", 3, "(2) By two years, for losses incurred in ",
   .period ⟨true, true, .before, ⟨2002, 1, 1⟩, none⟩, ".", by rfl⟩
def clause731 : Clause snapshot :=
  ⟨(42, 19), "RTC17276.4.202623617", 11, "(6) ",
   .meaning "Los Angeles Revitalization Zone expiration date" .means "the date the Los Angeles Revitalization Zone designation expires, is repealed, or becomes inoperative pursuant to Section 7102, 7103, or 7104 of the Government Code", "", by rfl⟩
def clause732 : Clause snapshot :=
  ⟨(42, 20), "RTC17276.7.202623618", 18, "(f) This section applies to net operating losses attributable to ",
   .period ⟨true, true, .since, ⟨2001, 1, 1⟩, (some (", and ", ⟨2003, 1, 1⟩))⟩, ".", by rfl⟩
def clause733 : Clause snapshot :=
  ⟨(42, 21), "RTC17278.198412762", 7, "(3) ",
   .meaning "Trust" .means "a trust described in subdivision (a)", "", by rfl⟩
def clause734 : Clause snapshot :=
  ⟨(42, 23), "RTC17279.4.200569133", 4, "(b) No inference as to the proper treatment for purposes of this part of qualified environmental remediation expenditures paid or incurred in ",
   .period ⟨true, true, .before, ⟨1998, 1, 1⟩, none⟩, ", shall be made.", by rfl⟩
def clause735 : Clause snapshot :=
  ⟨(42, 23), "RTC17279.4.200569133", 5, "(c) ",
   .irc "198(h)" "termination" .shallNot, "", by rfl⟩
def clause736 : Clause snapshot :=
  ⟨(43, 0), "RTC17279.6.20101429", 0, "",
   .irc "198A" "expensing of qualified disaster expenses" .shallNot, "", by rfl⟩
def clause737 : Clause snapshot :=
  ⟨(43, 18), "RTC17322.5.202523147", 0, "",
   .irc "381(c)(20)" "carryforward of disallowed business interest" .shallNot, "", by rfl⟩
def clause738 : Clause snapshot :=
  ⟨(43, 19), "RTC17323.202523148", 0, "(a) ",
   .irc "382(n)" "special rule for certain ownership changes" .shallNot, "", by rfl⟩
def clause739 : Clause snapshot :=
  ⟨(43, 19), "RTC17323.202523148", 1, "(b) ",
   .irc "382(d)(3)" "application to carryforward of disallowed interest" .shallNot, "", by rfl⟩
def clause740 : Clause snapshot :=
  ⟨(43, 20), "RTC17324.202523149", 0, "",
   .irc "312(k)(3)(B)(ii)" "special rule for real estate investment trusts" .shallNot, "", by rfl⟩
def clause741 : Clause snapshot :=
  ⟨(43, 23), "RTC17501.202523150", 2, "(c) For ",
   .period ⟨true, true, .before, ⟨2025, 1, 1⟩, none⟩, ", the maximum amount of elective deferrals (as defined in Section 402(g)(3)) for the taxable year that may be excluded from gross income under Section 402(g) of the Internal Revenue Code, as applicable for state purposes, shall not exceed the amount of elective deferrals that may be excluded from gross income under Section 402(g) of the Internal Revenue Code, as in effect on January 1, 2010, including additional elective deferrals under Section 414(v) of the Internal Revenue Code, as in effect on January 1, 2010.", by rfl⟩
def clause742 : Clause snapshot :=
  ⟨(43, 23), "RTC17501.202523150", 3, "(d) (1) For ",
   .period ⟨true, true, .since, ⟨2002, 1, 1⟩, none⟩, ", the basis of any person in the plan, account, or annuity shall be increased by the amount of elective deferrals not\n\t\t\t\t\t\texcluded as a result of the application of the elective deferral limitations imposed by subdivision (c).", by rfl⟩
def clause743 : Clause snapshot :=
  ⟨(43, 23), "RTC17501.202523150", 5, "(e) Notwithstanding the limitations provided in subdivision (c), any income attributable to elective deferrals in ",
   .period ⟨true, true, .since, ⟨2002, 1, 1⟩, none⟩, ", in conformance with Part I of Subchapter D of Chapter 1 of Subtitle A of the Internal Revenue Code, as applicable for federal and state purposes, shall not be includable in the gross income of the individual for whose benefit the plan or account was established until distributed pursuant to the plan or by operation of law.", by rfl⟩
def clause744 : Clause snapshot :=
  ⟨(43, 23), "RTC17501.202523150", 6, "(f) (1) ",
   .irc "408A(e)(1)(C)" "qualified rollover contribution" .shallNot, "", by rfl⟩
def clause745 : Clause snapshot :=
  ⟨(44, 6), "RTC17507.199761139", 4, "(3) Notwithstanding the limitations provided in former Section 17272 (as amended by Chapter 1461 of the Statutes of 1985) with respect to the amount of deductible contributions and individuals eligible for the deduction, any income attributable to contributions made to a plan in existence in ",
   .period ⟨true, true, .since, ⟨1982, 1, 1⟩, none⟩, ", in conformance with Sections 219, 220, 408, and 409 of the Internal Revenue Code of 1954, shall not be includable in the gross income of the individual for whose benefit the plan was established until distributed pursuant to the provisions of the plan or by operation of law.", by rfl⟩
def clause746 : Clause snapshot :=
  ⟨(44, 6), "RTC17507.199761139", 6, "(1) For ",
   .period ⟨true, true, .since, ⟨1982, 1, 1⟩, (some (", and ", ⟨1987, 1, 1⟩))⟩, ", the basis of any person in\n\t\t\t\t\t the account or annuity is the amount of contributions not allowed as a deduction under former subdivision (a), (e), or (g) of Section 17272 (as amended by Chapter 1461 of the Statutes of 1985) on account of the purchase of the account or annuity.", by rfl⟩
def clause747 : Clause snapshot :=
  ⟨(44, 8), "RTC17508.2.20135361", 0, "For ",
   .period ⟨true, true, .since, ⟨2013, 1, 1⟩, none⟩, ", Section 409A of the Internal Revenue Code is modified as follows:", by rfl⟩
def clause748 : Clause snapshot :=
  ⟨(44, 10), "RTC17509.5.2026856", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2026, 1, 1⟩, none⟩, ", Section 530A of the Internal Revenue Code, relating to 530A accounts, added by Section 70204(a)(1) of Public Law 119-21, shall apply, except as otherwise provided.", by rfl⟩
def clause749 : Clause snapshot :=
  ⟨(44, 10), "RTC17509.5.2026856", 2, "(c) ",
   .irc "530A(d)(5)(C)" "distributions of excess contributions" .shallNot, "", by rfl⟩
def clause750 : Clause snapshot :=
  ⟨(44, 10), "RTC17509.5.2026856", 3, "(d) ",
   .irc "530A(g)" "trustee selection" .shallNot, "", by rfl⟩
def clause751 : Clause snapshot :=
  ⟨(45, 1), "RTC17551.202623624", 1, "(b) ",
   .irc "444(c)(1)" "effect of election" .shallNot, "", by rfl⟩
def clause752 : Clause snapshot :=
  ⟨(45, 1), "RTC17551.202623624", 4, "(2) For ",
   .period ⟨true, true, .before, ⟨2025, 1, 1⟩, none⟩, ", the maximum deferred compensation for the taxable year that may be excluded from gross income under Section 457 of the Internal Revenue Code, as applicable for state purposes, shall not exceed the amount of deferred compensation that may be excluded from gross income under Section 457 of the Internal Revenue Code, as in effect on January 1, 2010, including additional elective deferrals under Section 414(v) of the Internal Revenue Code, as in effect on January 1, 2010.", by rfl⟩
def clause753 : Clause snapshot :=
  ⟨(45, 1), "RTC17551.202623624", 5, "(e) (1) For ",
   .period ⟨true, true, .since, ⟨2002, 1, 1⟩, none⟩, ", the basis of any person in the plan shall be increased by the amount of compensation not allowed to be excluded under subdivision (a).", by rfl⟩
def clause754 : Clause snapshot :=
  ⟨(45, 1), "RTC17551.202623624", 7, "(f) Notwithstanding the limitations provided in subdivision (a), any income attributable to compensation deferred in a plan in ",
   .period ⟨true, true, .since, ⟨2002, 1, 1⟩, none⟩, ", in conformance with Section 457 of the Internal Revenue Code, as applicable for federal and state purposes, shall not be includable in the gross income of the individual for whose benefit the plan was established until distributed\n\t\t\t\t\t\tpursuant to the provisions of the plan or by\n\t\t\t\t\t\toperation of law.", by rfl⟩
def clause755 : Clause snapshot :=
  ⟨(45, 1), "RTC17551.202623624", 8, "(g) ",
   .irc "451(k)" "special rule for sales or dispositions to implement Federal Energy Regulatory Commission or state electric restructuring policy" .shallNot, "", by rfl⟩
def clause756 : Clause snapshot :=
  ⟨(45, 1), "RTC17551.202623624", 9, "(h) ",
   .irc "457A" "nonqualified deferred compensation from certain tax indifferent parties" .shallNot, "", by rfl⟩
def clause757 : Clause snapshot :=
  ⟨(45, 3), "RTC17552.3.20023422", 1, "(2) In order to provide farmers with the same tax treatment for all payments in years beginning before January 1, 2002, with respect to production flexibility contract payments as provided under federal law as modified by Public Law 105-277, this subdivision shall apply to ",
   .period ⟨true, false, .after, ⟨1995, 12, 31⟩, none⟩, ".", by rfl⟩
def clause758 : Clause snapshot :=
  ⟨(45, 4), "RTC17552.3.20023522", 1, "(2) In order to provide farmers with the same tax treatment for all payments in years beginning before January 1, 2002, with respect to production flexibility contract payments as provided under federal law as modified by Public Law 105-277, this subdivision shall apply to ",
   .period ⟨true, false, .after, ⟨1995, 12, 31⟩, none⟩, ".", by rfl⟩
def clause759 : Clause snapshot :=
  ⟨(45, 5), "RTC17553.199998740", 0, "",
   .irc "454(c)" "matured United States Savings Bonds" .shallNot, "", by rfl⟩
def clause760 : Clause snapshot :=
  ⟨(45, 8), "RTC17559.202523153", 2, "(c) This section shall not apply to ",
   .period ⟨true, true, .since, ⟨1998, 1, 1⟩, none⟩, ".", by rfl⟩
def clause761 : Clause snapshot :=
  ⟨(45, 9), "RTC1756.20171321", 0, "",
   .window "This chapter" .ends ⟨2028, 1, 1⟩, "", by rfl⟩
def clause762 : Clause snapshot :=
  ⟨(45, 10), "RTC17560.20028078", 1, "(b) The provisions of Section 812 of Public Law 99-514, relating to the disallowance of use of installment method for certain obligations as modified by Section 1008(g) of Public Law 100-647, shall apply to ",
   .period ⟨true, true, .since, ⟨1987, 1, 1⟩, none⟩, ".", by rfl⟩
def clause763 : Clause snapshot :=
  ⟨(45, 10), "RTC17560.20028078", 2, "(c) The repeal of Section 453C of the Internal Revenue Code by Section 10202(a) of Public Law 100-203, relating to repeal of the proportionate disallowance of the installment method, shall apply to dispositions in ",
   .period ⟨true, true, .since, ⟨1990, 1, 1⟩, none⟩, ".", by rfl⟩
def clause764 : Clause snapshot :=
  ⟨(45, 10), "RTC17560.20028078", 5, "(A) The provisions of Section 10202 shall apply to dispositions in ",
   .period ⟨true, true, .since, ⟨1990, 1, 1⟩, none⟩, ".", by rfl⟩
def clause765 : Clause snapshot :=
  ⟨(45, 10), "RTC17560.20028078", 6, "(B) The provisions of Section 10204 shall apply to costs incurred in ",
   .period ⟨true, true, .since, ⟨1990, 1, 1⟩, none⟩, ".", by rfl⟩
def clause766 : Clause snapshot :=
  ⟨(45, 10), "RTC17560.20028078", 8, "(i) Fifty percent in the first ",
   .period ⟨false, true, .since, ⟨1990, 1, 1⟩, none⟩, ".", by rfl⟩
def clause767 : Clause snapshot :=
  ⟨(45, 10), "RTC17560.20028078", 9, "(ii) Fifty percent in the second ",
   .period ⟨false, true, .since, ⟨1990, 1, 1⟩, none⟩, ".", by rfl⟩
def clause768 : Clause snapshot :=
  ⟨(45, 11), "RTC17560.5.202623625", 0, "(a) ",
   .irc "461(j)" "limitation on excess farm losses of certain taxpayers" .shallNot, "", by rfl⟩
def clause769 : Clause snapshot :=
  ⟨(45, 12), "RTC17561.201915925", 0, "(a) ",
   .irc "469(c)(7)" "special rules for taxpayers in real property business" .shallNot, "", by rfl⟩
def clause770 : Clause snapshot :=
  ⟨(45, 12), "RTC17561.201915925", 13, "(2) The amendments made to this subdivision by the act adding this paragraph shall apply to each ",
   .period ⟨false, true, .since, ⟨2020, 1, 1⟩, none⟩, ".", by rfl⟩
def clause771 : Clause snapshot :=
  ⟨(45, 12), "RTC17561.201915925", 15, "(f) For ",
   .period ⟨true, true, .since, ⟨1987, 1, 1⟩, none⟩, ", the provisions of Section 10212 of Public Law 100-203, relating to treatment of publicly traded partnerships under Section 469 of the Internal Revenue Code, shall be applicable.", by rfl⟩
def clause772 : Clause snapshot :=
  ⟨(45, 13), "RTC17563.5.20023424", 0, "(a) ",
   .window "The amendment made by Section 7001(a) of the Internal Revenue Service Restructuring and Reform Act of 1998 (Public Law 105-206) to Section 404(a)(11) of the Internal Revenue Code, regarding determinations relating to deferred compensation," .yearsFrom ⟨2002, 1, 1⟩, "", by rfl⟩
def clause773 : Clause snapshot :=
  ⟨(45, 13), "RTC17563.5.20023424", 4, "(3) The net amount of the adjustments required to be taken into account by the taxpayer under Chapter 6 (commencing with Section 17551) shall be taken into account ratably over the three-taxable-year period beginning with that taxpayer’s first ",
   .period ⟨false, true, .since, ⟨2002, 1, 1⟩, none⟩, ".", by rfl⟩
def clause774 : Clause snapshot :=
  ⟨(45, 14), "RTC17563.5.20023524", 1, "(b) In the case of any taxpayer required by enactment of this section to change the method of accounting, for that taxpayer’s first ",
   .period ⟨false, true, .since, ⟨2002, 1, 1⟩, none⟩, ", each of the following shall apply for purposes of this part, Part 10.2 (commencing with Section 18401), and Part 11 (commencing with Section 23001):", by rfl⟩
def clause775 : Clause snapshot :=
  ⟨(45, 15), "RTC17563.51.20193914", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2019, 1, 1⟩, none⟩, ", the amendments made by Section 13102(a) of the Tax Cuts and Jobs Act (Public Law 115-97) to Section 447 of the Internal Revenue Code, relating to method of accounting for corporations engaged in farming, shall apply, except as otherwise provided.", by rfl⟩
def clause776 : Clause snapshot :=
  ⟨(45, 15), "RTC17563.51.20193914", 1, "(b) For ",
   .period ⟨true, true, .since, ⟨2019, 1, 1⟩, none⟩, ", the amendments made by Section 13102(e)(2) of\n\t\t\t\t\t the Tax Cuts and Jobs Act (Public Law 115-97), relating to preservation of suspense account rules with respect to any existing suspense accounts, shall apply to any suspense account existing as of the effective date of the act adding this subdivision.", by rfl⟩
def clause777 : Clause snapshot :=
  ⟨(45, 15), "RTC17563.51.20193914", 2, "(c) For ",
   .period ⟨true, true, .since, ⟨2019, 1, 1⟩, none⟩, ", the amendments made by Section 13102(a) of the Tax Cuts and Jobs Act (Public Law 115-97) to Section 448 of the Internal Revenue Code, relating to limitation on use of cash method of accounting, shall apply, except as otherwise provided.", by rfl⟩
def clause778 : Clause snapshot :=
  ⟨(45, 15), "RTC17563.51.20193914", 3, "(d) For ",
   .period ⟨true, true, .since, ⟨2019, 1, 1⟩, none⟩, ", the amendments made by Section 13102(b) of the Tax Cuts and Jobs Act (Public Law 115-97) to Section 263A of the Internal Revenue Code, relating to capitalization and inclusion in inventory cost of certain expenses, shall apply, except as otherwise provided.", by rfl⟩
def clause779 : Clause snapshot :=
  ⟨(45, 15), "RTC17563.51.20193914", 4, "(e) For ",
   .period ⟨true, true, .since, ⟨2019, 1, 1⟩, none⟩, ", the amendments made by Section 13102(c) of the Tax Cuts and Jobs Act (Public Law 115-97) to Section 471 of the Internal Revenue Code, relating to the general rule for inventories, shall apply, except as otherwise provided.", by rfl⟩
def clause780 : Clause snapshot :=
  ⟨(45, 15), "RTC17563.51.20193914", 7, "(3) (A) Notwithstanding paragraph (2) and except as provided in subparagraph (B), a taxpayer may elect to apply the provisions of this section to ",
   .period ⟨true, true, .since, ⟨2018, 1, 1⟩, (some (", and ", ⟨2019, 1, 1⟩))⟩, ".", by rfl⟩
def clause781 : Clause snapshot :=
  ⟨(45, 16), "RTC17564.202523155", 1, "(b) (1) The provisions of Section 804(d) of Public Law 99-514, relating to the effective date of modifications in the method of accounting for long-term contracts, shall be applicable to ",
   .period ⟨true, true, .since, ⟨1987, 1, 1⟩, none⟩, ".", by rfl⟩
def clause782 : Clause snapshot :=
  ⟨(45, 16), "RTC17564.202523155", 2, "(2) In the case of a contract entered into after February 28, 1986, during a ",
   .period ⟨false, true, .before, ⟨1987, 1, 1⟩, none⟩, ", an adjustment to income shall be made upon completion of the contract, if necessary, to correct any\n\t\t\t\t\t\tunderreporting or overreporting of income, for purposes of this part, resulting from differences between state and federal law for the taxable year in which the contract began.", by rfl⟩
def clause783 : Clause snapshot :=
  ⟨(45, 16), "RTC17564.202523155", 3, "(c) (1) ",
   .window "The amendments to Section 460 of the Internal Revenue Code made by Section 10203 of Public Law 100-203, relating to a reduction in the percentage of items taken into account under the completed contract method," .yearsFrom ⟨1990, 1, 1⟩, "", by rfl⟩
def clause784 : Clause snapshot :=
  ⟨(45, 16), "RTC17564.202523155", 4, "(2) In the case of a contract entered into after October 13, 1987, during a ",
   .period ⟨false, true, .before, ⟨1990, 1, 1⟩, none⟩, ", an adjustment to income shall be made upon completion of the contract, if necessary, to correct any underreporting or overreporting of income, for purposes of this part, resulting\n\t\t\t\t\t\tfrom differences between California and federal law for taxable years beginning prior to January 1, 1990.", by rfl⟩
def clause785 : Clause snapshot :=
  ⟨(45, 16), "RTC17564.202523155", 5, "(d) (1) ",
   .window "The amendments to Section 460 of the Internal Revenue Code made by Section 5041 of Public Law 100-647, relating to a reduction in the percentage of items taken into account under the completed contract method," .yearsFrom ⟨1990, 1, 1⟩, "", by rfl⟩
def clause786 : Clause snapshot :=
  ⟨(45, 16), "RTC17564.202523155", 6, "(2) In the case of a contract entered into after June 20, 1988, during a ",
   .period ⟨false, true, .before, ⟨1990, 1, 1⟩, none⟩, ", an adjustment to income shall be made upon completion of the contract, if necessary, to correct any underreporting or overreporting of income, for purposes of this part, resulting from differences between California and federal law for taxable years beginning\n\t\t\t\t\t\tprior to January 1, 1990.", by rfl⟩
def clause787 : Clause snapshot :=
  ⟨(45, 16), "RTC17564.202523155", 7, "(e) (1) ",
   .window "The amendments to Section 460 of the Internal Revenue Code made by Section 7621 of Public Law 101-239, relating to the repeal of the completed contract method of accounting for long-term contracts," .yearsFrom ⟨1990, 1, 1⟩, "", by rfl⟩
def clause788 : Clause snapshot :=
  ⟨(45, 16), "RTC17564.202523155", 8, "(2) In the case of a contract entered into after July 10, 1989, during a ",
   .period ⟨false, true, .before, ⟨1990, 1, 1⟩, none⟩, ", an adjustment to income shall be made upon completion of the contract, if necessary, to correct any underreporting or overreporting of income, for purposes of this part, resulting from differences between California and federal law for taxable years beginning prior to January 1, 1990.", by rfl⟩
def clause789 : Clause snapshot :=
  ⟨(45, 16), "RTC17564.202523155", 14, "(C) Notwithstanding subparagraph (B), a taxpayer may elect to apply the provisions of this subdivision, where otherwise allowed, to contracts entered into on or after January 1, 2018, in ",
   .period ⟨true, false, .after, ⟨2018, 1, 1⟩, none⟩, ".", by rfl⟩
def clause790 : Clause snapshot :=
  ⟨(45, 19), "RTC17570.20023525", 0, "(a) Section 13233(c)(2)(C) of the Revenue Reconciliation Act of 1993 (Public Law 103-66), relating to the effective date for changes in the mark to market accounting method for securities dealers, is modified to provide that the amount taken into account under Section 481 of the Internal Revenue Code of 1986 shall be taken into account ratably over the five-taxable-year period beginning with the first ",
   .period ⟨false, true, .since, ⟨1997, 1, 1⟩, none⟩, ".", by rfl⟩
def clause791 : Clause snapshot :=
  ⟨(45, 19), "RTC17570.20023525", 1, "(b) In the case of any\n\t\t\t\t\t taxpayer required by the enactment of the act adding this subdivision, which act incorporated by reference the amendments made by Section 7003 of the Internal Revenue Service Restructuring and Reform Act of 1998 (Public Law 105-206) to Section 475 of the Internal Revenue Code, for ",
   .period ⟨true, true, .since, ⟨2002, 1, 1⟩, none⟩, ", to change its method of accounting on its first taxable year beginning on or after January 1, 2002, then each of the following shall apply for purposes of this part, Part 10.2 (commencing with Section 18401), and Part 11 (commencing with Section 23001):", by rfl⟩
def clause792 : Clause snapshot :=
  ⟨(45, 19), "RTC17570.20023525", 1, "(b) In the case of any\n\t\t\t\t\t taxpayer required by the enactment of the act adding this subdivision, which act incorporated by reference the amendments made by Section 7003 of the Internal Revenue Service Restructuring and Reform Act of 1998 (Public Law 105-206) to Section 475 of the Internal Revenue Code, for taxable years beginning on or after January 1, 2002, to change its method of accounting on its first ",
   .period ⟨false, true, .since, ⟨2002, 1, 1⟩, none⟩, ", then each of the following shall apply for purposes of this part, Part 10.2 (commencing with Section 18401), and Part 11 (commencing with Section 23001):", by rfl⟩
def clause793 : Clause snapshot :=
  ⟨(45, 19), "RTC17570.20023525", 4, "(3) The taxpayer shall not be required to make a change in the method of accounting until\n\t\t\t\t\t the first ",
   .period ⟨false, true, .since, ⟨2002, 1, 1⟩, none⟩, ".", by rfl⟩
def clause794 : Clause snapshot :=
  ⟨(45, 19), "RTC17570.20023525", 5, "(4) The net amount of the adjustments required to be taken into account by the taxpayer under Chapter 6 (commencing with Section 17551) shall be taken into account ratably over the three taxable year period beginning with that taxpayer’s first ",
   .period ⟨false, true, .since, ⟨2002, 1, 1⟩, none⟩, ".", by rfl⟩
def clause795 : Clause snapshot :=
  ⟨(45, 19), "RTC17570.20023525", 12, "(f) (1) An election under Section 475(e) or (f) of the Internal Revenue Code made for federal purposes with respect to a ",
   .period ⟨false, true, .before, ⟨1998, 1, 1⟩, none⟩, ", shall be treated as having been made for state\n\t\t\t\t\t purposes with respect to the first taxable year beginning on or after January 1, 1998.", by rfl⟩
def clause796 : Clause snapshot :=
  ⟨(45, 19), "RTC17570.20023525", 12, "(f) (1) An election under Section 475(e) or (f) of the Internal Revenue Code made for federal purposes with respect to a taxable year beginning before January 1, 1998, shall be treated as having been made for state\n\t\t\t\t\t purposes with respect to the first ",
   .period ⟨false, true, .since, ⟨1998, 1, 1⟩, none⟩, ".", by rfl⟩
def clause797 : Clause snapshot :=
  ⟨(45, 19), "RTC17570.20023525", 13, "(2) Section 1001(d)(4)(B) of the Taxpayer Relief Act of 1997 (Public Law 105-34), relating to the effective date for election of mark to market by securities traders and traders and dealers in commodities, is modified to provide that the requirement for timely identification shall be treated as timely made for state purposes if that identification is treated as timely made for federal purposes, and the amount taken into account under Section 481 of the Internal Revenue Code of 1986 shall be taken into account ratably over the four-taxable-year period beginning with the first ",
   .period ⟨false, true, .since, ⟨1998, 1, 1⟩, none⟩, ".", by rfl⟩
def clause798 : Clause snapshot :=
  ⟨(46, 5), "RTC17671.199998745", 0, "",
   .irc "584" "common trust funds" .exceptOtherwise, "", by rfl⟩
def clause799 : Clause snapshot :=
  ⟨(46, 7), "RTC17681.20243424", 1, "(b) For ",
   .period ⟨true, true, .since, ⟨2024, 1, 1⟩, none⟩, ", Section 613(b)(2)(B) of the Internal Revenue Code, in the case of oil shale, shall not apply.", by rfl⟩
def g600 := [clause600, clause601, clause602, clause603, clause604, clause605, clause606, clause607, clause608, clause609, clause610, clause611, clause612, clause613, clause614, clause615, clause616, clause617, clause618, clause619, clause620, clause621, clause622, clause623, clause624, clause625, clause626, clause627, clause628, clause629, clause630, clause631, clause632, clause633, clause634, clause635, clause636, clause637, clause638, clause639, clause640, clause641, clause642, clause643, clause644, clause645, clause646, clause647, clause648, clause649, clause650, clause651, clause652, clause653, clause654, clause655, clause656, clause657, clause658, clause659, clause660, clause661, clause662, clause663, clause664, clause665, clause666, clause667, clause668, clause669, clause670, clause671, clause672, clause673, clause674, clause675, clause676, clause677, clause678, clause679, clause680, clause681, clause682, clause683, clause684, clause685, clause686, clause687, clause688, clause689, clause690, clause691, clause692, clause693, clause694, clause695, clause696, clause697, clause698, clause699, clause700, clause701, clause702, clause703, clause704, clause705, clause706, clause707, clause708, clause709, clause710, clause711, clause712, clause713, clause714, clause715, clause716, clause717, clause718, clause719, clause720, clause721, clause722, clause723, clause724, clause725, clause726, clause727, clause728, clause729, clause730, clause731, clause732, clause733, clause734, clause735, clause736, clause737, clause738, clause739, clause740, clause741, clause742, clause743, clause744, clause745, clause746, clause747, clause748, clause749, clause750, clause751, clause752, clause753, clause754, clause755, clause756, clause757, clause758, clause759, clause760, clause761, clause762, clause763, clause764, clause765, clause766, clause767, clause768, clause769, clause770, clause771, clause772, clause773, clause774, clause775, clause776, clause777, clause778, clause779, clause780, clause781, clause782, clause783, clause784, clause785, clause786, clause787, clause788, clause789, clause790, clause791, clause792, clause793, clause794, clause795, clause796, clause797, clause798, clause799]
end California.Statute
