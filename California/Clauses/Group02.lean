import California.Snapshot
import California.Reading

namespace California.Statute
open Code
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def clause400 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 21, "(id) ",
   .meaning "Qualified expenditures relating to original photography outside the Los Angeles zone" .means "amounts paid or incurred during the applicable period for tangible\n\t\t\t\t\t\tpersonal property purchased or leased and used or consumed outside the Los Angeles zone and relating to original photography outside the Los Angeles zone and qualified wages paid for services performed outside the Los Angeles zone and relating to original photography outside the Los Angeles zone", "", by rfl⟩
def clause401 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 26, "(1) ",
   .meaning "Ancillary product" .means "any article for sale to the public that contains a portion of, or any element of, the qualified motion picture", "", by rfl⟩
def clause402 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 28, "(3) ",
   .meaning "Clip use" .means "a use of any portion of a motion picture, other than the qualified motion picture, used in the qualified motion picture", "", by rfl⟩
def clause403 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 29, "(4) ",
   .meaning "Credit certificate" .means "the certificate issued by the California Film Commission pursuant to subparagraph (D) of paragraph (3) of subdivision (g)", "", by rfl⟩
def clause404 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 35, "(6) (A) ",
   .meaning "Independent film" .means "a motion picture with a minimum budget of one million dollars ($1,000,000) that is produced by a company that is not publicly traded and publicly traded companies do not own, directly or indirectly, more than 25 percent of the producing company", "", by rfl⟩
def clause405 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 36, "(B) Notwithstanding subparagraph (A), for ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", and only for purposes of the credit allowed in subdivision (k), a motion picture with a minimum budget of one million dollars ($1,000,000) that is produced by a company that is not publicly traded and publicly traded companies do not own, directly or indirectly, more than 30 percent of the producing company.", by rfl⟩
def clause406 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 38, "(8) ",
   .meaning "Licensing" .means "any grant of rights to distribute the qualified motion picture, in whole or in part", "", by rfl⟩
def clause407 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 39, "(9) ",
   .meaning "New use" .means "any use of a motion picture in a medium other than the medium for which it was initially created", "", by rfl⟩
def clause408 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 40, "(10) ",
   .meaning "Pilot for a new television series" .means "the initial episode produced for a proposed television series", "", by rfl⟩
def clause409 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 41, "(11) (A) ",
   .meaning "Postproduction" .means "the final activities in a qualified motion picture’s production, including editing, foley recording, automatic dialogue replacement, sound editing, scoring, music track recording by musicians and music editing, beginning and end credits, negative cutting, negative processing and duplication, the addition of sound and visual effects, sound mixing, film-to-tape transfers,\n\t\t\t\t\t\tencoding, and color correction", "", by rfl⟩
def clause410 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 42, "(B) ",
   .meaning "Postproduction" .excludes "the manufacture or shipping of release prints or their equivalent", "", by rfl⟩
def clause411 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 43, "(12) ",
   .meaning "Preproduction" .means "the process of preparation for actual physical production which begins after a qualified motion picture has received a firm agreement of financial commitment, or is greenlit, with, for example, the establishment of a dedicated production office, the hiring of key crew members, and includes, but is not limited to, activities that include location scouting and execution of contracts with vendors of equipment and stage space", "", by rfl⟩
def clause412 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 44, "(13) ",
   .meaning "Principal photography" .means "the phase of production during which the motion picture is actually shot, as distinguished from preproduction and postproduction", "", by rfl⟩
def clause413 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 45, "(14) ",
   .meaning "Production period" .means "the period beginning with preproduction and ending upon completion of postproduction", "", by rfl⟩
def clause414 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 46, "(15) ",
   .meaning "Qualified entity" .means "a personal service corporation as defined in Section 269A(b)(1) of the Internal Revenue Code, a payroll services corporation, or any entity receiving qualified wages with respect to services performed by a qualified individual", "", by rfl⟩
def clause415 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 47, "(16) ",
   .meaning "Qualified expenditures" .means "amounts paid or incurred for tangible personal property purchased or leased, and used, within this state in the production of a qualified motion picture and payments, including qualified wages, for services performed within this state in the production of a qualified motion picture", "", by rfl⟩
def clause416 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 48, "(17) (A) ",
   .meaning "Qualified individual" .means "any individual who performs services during the production\n\t\t\t\t\t\tperiod in an activity related to the production of a qualified motion picture", "", by rfl⟩
def clause417 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 58, "(vi) (I) A pilot for a new television series that is longer than 40 minutes of running time, exclusive of commercials, that is\n\t\t\t\t\t\tproduced in California, and with a minimum production budget of one million dollars ($1,000,000). For purposes of the credit allowed in subdivision (k), this subclause shall only apply for ",
   .period ⟨true, true, .before, ⟨2025, 1, 1⟩, none⟩, ".", by rfl⟩
def clause418 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 59, "(II) For ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", and only for purposes of the credit allowed in subdivision (k), a pilot for a new live action or animated series that is at least 20 minutes of running time, exclusive of commercials, and is produced in California with a minimum production budget of one million dollars ($1,000,000) per episode.", by rfl⟩
def clause419 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 60, "(vii) For ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", and only for purposes of the credit allowed in subdivision (k), a live action or animated series, averaging across a season at least 20 minutes of running time per episode, exclusive of commercials, that is produced in California, with\n\t\t\t\t\t\ta minimum production budget of one million dollars ($1,000,000) per episode.", by rfl⟩
def clause420 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 61, "(viii) For ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", and only for purposes of the credit allowed in subdivision (k), an animated film that is produced in California, with a minimum production budget of one million dollars ($1,000,000).", by rfl⟩
def clause421 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 62, "(ix) For ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", and only for purposes of the credit allowed in subdivision (k), a large-scale competition show, not including traditional reality, game shows, talk shows, or docufollow television programming, that is produced in California, with a minimum production budget of one million dollars ($1,000,000) per episode.", by rfl⟩
def clause422 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 72, "(20) ",
   .meaning "Qualified visual effects" .means "visual effects where at least 75 percent or a minimum of ten million dollars ($10,000,000) of the qualified expenditures for the visual effects are paid or incurred in California", "", by rfl⟩
def clause423 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 83, "(22) ",
   .meaning "Recurring television series" .means "any television series that was previously approved and issued a credit allocation\n\t\t\t\t\t\tletter under this section", "", by rfl⟩
def clause424 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 84, "(23) ",
   .meaning "Residual compensation" .means "supplemental compensation paid at the time that a motion picture is exhibited through new use, reuse, clip use, or in secondary markets, as distinguished from payments made during production", "", by rfl⟩
def clause425 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 85, "(24) ",
   .meaning "Reuse" .means "any use of a qualified motion picture in the same medium for which it was created, following the initial use in that medium", "", by rfl⟩
def clause426 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 86, "(25) ",
   .meaning "Secondary markets" .means "media in which a qualified motion picture is exhibited following the initial media in which it is exhibited", "", by rfl⟩
def clause427 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 87, "(26) ",
   .meaning "Television series that relocated to California" .means "a television series, without regard to episode length or initial media exhibition, with a minimum production budget of one million dollars ($1,000,000) per episode,\n\t\t\t\t\t\tthat filmed at least 75 percent of principal photography days in its most recent season outside of California or has filmed all seasons outside of California and for which the taxpayer certifies that the credit provided pursuant to this section is the primary reason for relocating to California", "", by rfl⟩
def clause428 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 148, "(v) Notwithstanding any other law, any television series, relocating\n\t\t\t\t\t\ttelevision series, or any new television series based on a pilot for a new television series that has been approved and issued a credit allocation by the California Film Commission under this section, including subdivision (k), Section 23698, including subdivision (k), or Section 17053.95, 23695, 17053.85, or 23685 shall be issued a credit for each subsequent season, for the life of that television series whenever credits are allocated within a fiscal year. For ",
   .period ⟨true, true, .before, ⟨2025, 1, 1⟩, none⟩, ", the California Film Commission shall limit the amount of credits any recurring television series receives in a subsequent season to no more than the amount reserved in its prior fiscal year Credit Allocation Letter or Letters, or if no amounts were reserved in the prior fiscal year, the most immediate prior fiscal year in which a Credit Allocation Letter or Letters were received. For taxable years beginning on or after January 1, 2025, the California Film Commission shall limit the amount of credits any\n\t\t\t\t\t\trecurring television series receives in a subsequent season to no more than the recurring television allocation amount, as defined in paragraph (23) of subdivision (b) of Section 17053.98.1. In the event that insufficient tax credits are available to fund all recurring television series pursuant to this clause for any fiscal year or in the event the California Film Commission projects, in collaboration with the Department of Finance, that there will be insufficient tax credits available to fund all recurring television series in either of the subsequent two fiscal years, the California Film Commission shall make the following adjustments in the order given until the shortfall, or any projected shortfall for the two subsequent fiscal years, for recurring television series is eliminated:", by rfl⟩
def clause429 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 148, "(v) Notwithstanding any other law, any television series, relocating\n\t\t\t\t\t\ttelevision series, or any new television series based on a pilot for a new television series that has been approved and issued a credit allocation by the California Film Commission under this section, including subdivision (k), Section 23698, including subdivision (k), or Section 17053.95, 23695, 17053.85, or 23685 shall be issued a credit for each subsequent season, for the life of that television series whenever credits are allocated within a fiscal year. For taxable years beginning before January 1, 2025, the California Film Commission shall limit the amount of credits any recurring television series receives in a subsequent season to no more than the amount reserved in its prior fiscal year Credit Allocation Letter or Letters, or if no amounts were reserved in the prior fiscal year, the most immediate prior fiscal year in which a Credit Allocation Letter or Letters were received. For ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", the California Film Commission shall limit the amount of credits any\n\t\t\t\t\t\trecurring television series receives in a subsequent season to no more than the recurring television allocation amount, as defined in paragraph (23) of subdivision (b) of Section 17053.98.1. In the event that insufficient tax credits are available to fund all recurring television series pursuant to this clause for any fiscal year or in the event the California Film Commission projects, in collaboration with the Department of Finance, that there will be insufficient tax credits available to fund all recurring television series in either of the subsequent two fiscal years, the California Film Commission shall make the following adjustments in the order given until the shortfall, or any projected shortfall for the two subsequent fiscal years, for recurring television series is eliminated:", by rfl⟩
def clause430 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 206, "(k) (1) For ",
   .period ⟨true, true, .since, ⟨2022, 1, 1⟩, (some (", and ", ⟨2032, 1, 1⟩))⟩, ", there shall be allowed to a qualified taxpayer a credit against the “net tax,” as defined in Section 17039, subject to allocation by the California Film Commission, in an amount equal to:", by rfl⟩
def clause431 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 225, "(i) A statement of the diversity goals the motion picture will seek to achieve in terms of qualified wages paid by race, ethnicity, gender, disability status, and for ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", veteran status.", by rfl⟩
def clause432 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 228, "(B) The diversity workplan shall include goals that are broadly reflective of California’s population, in terms of race, ethnicity, gender, disability status, and for ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", veteran status. For taxable years beginning on or after January 1, 2025, the diversity workplan shall indicate the ZIP Code for those members of the workforce whose wages are qualified expenditures and those whose wages are not qualified expenditures.", by rfl⟩
def clause433 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 228, "(B) The diversity workplan shall include goals that are broadly reflective of California’s population, in terms of race, ethnicity, gender, disability status, and for taxable years beginning on or after January 1, 2025, veteran status. For ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", the diversity workplan shall indicate the ZIP Code for those members of the workforce whose wages are qualified expenditures and those whose wages are not qualified expenditures.", by rfl⟩
def clause434 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 242, "(B) The California Film Commission, commencing with fiscal year 2021–22, shall allocate tax credits each year to qualified motion pictures meeting the criteria of this subdivision. The total amount of credits that may be\n\t\t\t\t\t\tallocated under this subdivision is one hundred fifty million dollars ($150,000,000). For ",
   .period ⟨true, true, .before, ⟨2025, 1, 1⟩, none⟩, ", the amount of credit that may be allocated to a qualified motion picture under this subdivision shall not exceed the greater of twelve million dollars ($12,000,000), or seven hundred fifty thousand dollars ($750,000) per episode, for a season of a television series. For taxable years beginning on or after January 1, 2025, the amount of credit that may be allocated to a qualified motion picture under this subdivision shall not exceed the greater of twenty-one million dollars ($21,000,000), or one million three hundred thousand dollars ($1,300,000) per episode, for a season of a television series. Recurring television series receiving an initial allocation under this subdivision shall be allocated for subsequent seasons no more than allowed under this paragraph.", by rfl⟩
def clause435 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 242, "(B) The California Film Commission, commencing with fiscal year 2021–22, shall allocate tax credits each year to qualified motion pictures meeting the criteria of this subdivision. The total amount of credits that may be\n\t\t\t\t\t\tallocated under this subdivision is one hundred fifty million dollars ($150,000,000). For taxable years beginning before January 1, 2025, the amount of credit that may be allocated to a qualified motion picture under this subdivision shall not exceed the greater of twelve million dollars ($12,000,000), or seven hundred fifty thousand dollars ($750,000) per episode, for a season of a television series. For ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", the amount of credit that may be allocated to a qualified motion picture under this subdivision shall not exceed the greater of twenty-one million dollars ($21,000,000), or one million three hundred thousand dollars ($1,300,000) per episode, for a season of a television series. Recurring television series receiving an initial allocation under this subdivision shall be allocated for subsequent seasons no more than allowed under this paragraph.", by rfl⟩
def clause436 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 266, "(14) (A) Except as provided in\n\t\t\t\t\t\tsubparagraph (B), the changes made to this subdivision by the act adding this paragraph shall apply to ",
   .period ⟨true, true, .since, ⟨2023, 1, 1⟩, none⟩, ".", by rfl⟩
def clause437 : Clause snapshot :=
  ⟨(34, 6), "RTC17053.98.3.202635410", 3, "(2) ",
   .meaning "Qualified alternative soundstage" .means "any soundstage or soundstages in California utilized by a production during the term of a qualified sublease", "", by rfl⟩
def clause438 : Clause snapshot :=
  ⟨(34, 6), "RTC17053.98.3.202635410", 4, "(3) ",
   .meaning "Qualified sublease" .means "a sublease of a soundstage that is, or is part of, a certified studio construction project to any organization directly associated with, as determined by the California Film Commission, the Los Angeles 2028 Olympic and Paralympic Games, including, but not limited to, LA28, the United States Olympic and Paralympic Committee, and the International Olympic Committee", "", by rfl⟩
def clause439 : Clause snapshot :=
  ⟨(34, 8), "RTC17054.1.19914747", 14, "(f) For ",
   .period ⟨true, true, .since, ⟨1992, 1, 1⟩, none⟩, ", the threshold amounts specified in subdivision (b) shall be recomputed annually in the same manner as the recomputation of income tax brackets under subdivision (h) of Section 17041.", by rfl⟩
def clause440 : Clause snapshot :=
  ⟨(34, 8), "RTC17054.1.19914747", 15, "(g) ",
   .window "This section" .yearsFrom ⟨1991, 1, 1⟩, "", by rfl⟩
def clause441 : Clause snapshot :=
  ⟨(34, 9), "RTC17054.2020991", 4, "(d) (1) A credit of two hundred twenty-seven dollars ($227) for each dependent (as defined in Section 17056) for whom an exemption is allowable under Section 151(c) of the Internal Revenue Code, relating to additional exemption for dependents. The credit allowed under this subdivision for ",
   .period ⟨true, true, .since, ⟨1999, 1, 1⟩, none⟩, ", shall not be adjusted pursuant to subdivision (i) for any taxable year beginning before January 1, 2000.", by rfl⟩
def clause442 : Clause snapshot :=
  ⟨(34, 9), "RTC17054.2020991", 4, "(d) (1) A credit of two hundred twenty-seven dollars ($227) for each dependent (as defined in Section 17056) for whom an exemption is allowable under Section 151(c) of the Internal Revenue Code, relating to additional exemption for dependents. The credit allowed under this subdivision for taxable years beginning on or after January 1, 1999, shall not be adjusted pursuant to subdivision (i) for any ",
   .period ⟨false, true, .before, ⟨2000, 1, 1⟩, none⟩, ".", by rfl⟩
def clause443 : Clause snapshot :=
  ⟨(34, 9), "RTC17054.2020991", 5, "(2) (A) (i) For\n\t\t\t\t  ",
   .period ⟨true, true, .since, ⟨2015, 1, 1⟩, none⟩, ",\n\t\t\t\t  and before January 1, 2018, a credit shall not be allowed under paragraph (1) with respect to any individual unless the identification number, as defined in Section 6109 of the Internal Revenue Code, of that individual is included on the return claiming the credit.", by rfl⟩
def clause444 : Clause snapshot :=
  ⟨(34, 9), "RTC17054.2020991", 6, "(ii) For ",
   .period ⟨true, true, .since, ⟨2018, 1, 1⟩, none⟩, ", a credit shall not be allowed under paragraph (1) with respect to any individual unless either of the following occurs:", by rfl⟩
def clause445 : Clause snapshot :=
  ⟨(34, 9), "RTC17054.2020991", 10, "(3) (A) For ",
   .period ⟨true, true, .since, ⟨2009, 1, 1⟩, none⟩, ", the credit allowed under paragraph (1) for each dependent shall be equal to the credit allowed under subdivision (a). This subparagraph shall cease to be operative for taxable years beginning on or after January 1, 2011, unless the Director of\n\t\t\t\t  Finance makes the notification pursuant to Section 99040 of the Government Code, in which case this subparagraph shall cease to be operative for taxable years beginning on or after January 1, 2013.", by rfl⟩
def clause446 : Clause snapshot :=
  ⟨(34, 9), "RTC17054.2020991", 10, "(3) (A) For taxable years beginning on or after January 1, 2009, the credit allowed under paragraph (1) for each dependent shall be equal to the credit allowed under subdivision (a). This subparagraph shall cease to be operative for ",
   .period ⟨true, true, .since, ⟨2011, 1, 1⟩, none⟩, ", unless the Director of\n\t\t\t\t  Finance makes the notification pursuant to Section 99040 of the Government Code, in which case this subparagraph shall cease to be operative for taxable years beginning on or after January 1, 2013.", by rfl⟩
def clause447 : Clause snapshot :=
  ⟨(34, 9), "RTC17054.2020991", 10, "(3) (A) For taxable years beginning on or after January 1, 2009, the credit allowed under paragraph (1) for each dependent shall be equal to the credit allowed under subdivision (a). This subparagraph shall cease to be operative for taxable years beginning on or after January 1, 2011, unless the Director of\n\t\t\t\t  Finance makes the notification pursuant to Section 99040 of the Government Code, in which case this subparagraph shall cease to be operative for ",
   .period ⟨true, true, .since, ⟨2013, 1, 1⟩, none⟩, ".", by rfl⟩
def clause448 : Clause snapshot :=
  ⟨(34, 9), "RTC17054.2020991", 16, "(i) For each ",
   .period ⟨false, true, .since, ⟨1989, 1, 1⟩, none⟩, ", the Franchise Tax Board shall compute the credits prescribed in this section. That computation shall be made as follows:", by rfl⟩
def clause449 : Clause snapshot :=
  ⟨(34, 10), "RTC17054.5.19999876.5", 1, "(2) For ",
   .period ⟨true, true, .since, ⟨1987, 1, 1⟩, (some (", and ", ⟨1988, 1, 1⟩))⟩, ", a qualified individual means a qualified joint custody head of household as defined in subdivision (c).", by rfl⟩
def clause450 : Clause snapshot :=
  ⟨(34, 10), "RTC17054.5.19999876.5", 6, "(b) For each ",
   .period ⟨false, true, .since, ⟨1988, 1, 1⟩, none⟩, ", the Franchise Tax Board shall recompute the maximum credit prescribed in subdivision (a). That computation shall be made as follows:", by rfl⟩
def clause451 : Clause snapshot :=
  ⟨(34, 11), "RTC17054.7.199387712", 1, "(b) For each ",
   .period ⟨false, true, .since, ⟨1991, 1, 1⟩, none⟩, ", the Franchise Tax Board shall recompute the adjusted gross income specified in paragraph (3) of subdivision (c). Those computations shall be made as follows:", by rfl⟩
def clause452 : Clause snapshot :=
  ⟨(34, 15), "RTC17058.20269313", 23, "(vii) The changes made to this subparagraph by the act adding this clause shall apply for ",
   .period ⟨true, true, .since, ⟨2023, 1, 1⟩, none⟩, ".", by rfl⟩
def clause453 : Clause snapshot :=
  ⟨(34, 15), "RTC17058.20269313", 166, "(s) The amendments to this section made by Chapter 1222 of the Statutes of 1993 apply only to ",
   .period ⟨true, true, .since, ⟨1994, 1, 1⟩, none⟩, ".", by rfl⟩
def clause454 : Clause snapshot :=
  ⟨(34, 16), "RTC17058.20269313.5", 23, "(vii) The changes made to this subparagraph by the act adding this clause shall apply for ",
   .period ⟨true, true, .since, ⟨2023, 1, 1⟩, none⟩, ".", by rfl⟩
def clause455 : Clause snapshot :=
  ⟨(34, 17), "RTC17059.2.2026852", 20, "(2) ",
   .meaning "GO-Biz" .means "the Governor’s Office of Business and Economic Development", "", by rfl⟩
def clause456 : Clause snapshot :=
  ⟨(34, 17), "RTC17059.2.2026852", 79, "(l) ",
   .window "This section" .ends ⟨2035, 12, 1⟩, "", by rfl⟩
def clause457 : Clause snapshot :=
  ⟨(34, 20), "RTC17062.20252315", 7, "(i) For any ",
   .period ⟨false, true, .since, ⟨1991, 1, 1⟩, (some (", and ", ⟨1996, 1, 1⟩))⟩, ", 8.5 percent.", by rfl⟩
def clause458 : Clause snapshot :=
  ⟨(34, 20), "RTC17062.20252315", 8, "(ii) For any ",
   .period ⟨false, true, .since, ⟨1996, 1, 1⟩, (some (", and ", ⟨2009, 1, 1⟩))⟩, ", 7 percent.", by rfl⟩
def clause459 : Clause snapshot :=
  ⟨(34, 20), "RTC17062.20252315", 10, "(iv) For any ",
   .period ⟨false, true, .since, ⟨2011, 1, 1⟩, none⟩, ", 7 percent.", by rfl⟩
def clause460 : Clause snapshot :=
  ⟨(34, 20), "RTC17062.20252315", 43, "(6) For ",
   .period ⟨true, true, .since, ⟨1998, 1, 1⟩, none⟩, ", Section 55(d)(3) of the Internal Revenue Code, relating to phaseout of exemption amount, is modified, for purposes of this part, to provide the following phaseout of exemption amounts in lieu of those contained therein:", by rfl⟩
def clause461 : Clause snapshot :=
  ⟨(34, 20), "RTC17062.20252315", 47, "(7) For each ",
   .period ⟨false, true, .since, ⟨1999, 1, 1⟩, none⟩, ", the Franchise Tax Board shall recompute the exemption amounts prescribed in paragraph (5) and the phaseout of exemption amounts prescribed in paragraph (6). Those computations shall be made as follows:", by rfl⟩
def clause462 : Clause snapshot :=
  ⟨(34, 21), "RTC17062.3.20252319", 0, "",
   .irc "56A" "adjusted financial statement income" .shallNot, "", by rfl⟩
def clause463 : Clause snapshot :=
  ⟨(34, 22), "RTC17062.5.199832215", 0, "",
   .irc "55(b)(3)" "maximum rate of tax on net capital gain of noncorporate taxpayers" .shallNot, "", by rfl⟩
def clause464 : Clause snapshot :=
  ⟨(34, 23), "RTC17063.202523110", 5, "(d) ",
   .irc "53(e)" "the application to applicable corporations" .doesNot, "", by rfl⟩
def clause465 : Clause snapshot :=
  ⟨(35, 0), "RTC17071.19999877", 0, "",
   .irc "61" "gross income defined" .exceptOtherwise, "", by rfl⟩
def clause466 : Clause snapshot :=
  ⟨(35, 1), "RTC17072.2010149", 0, "(a) ",
   .irc "62" "adjusted gross income defined" .exceptOtherwise, "", by rfl⟩
def clause467 : Clause snapshot :=
  ⟨(35, 1), "RTC17072.2010149", 1, "(b) ",
   .irc "62(a)(2)(D)" "certain expenses of elementary and secondary school teachers" .shallNot, "", by rfl⟩
def clause468 : Clause snapshot :=
  ⟨(35, 1), "RTC17072.2010149", 2, "(c) ",
   .irc "62(a)(21)" "attorneys fees relating to awards to whistleblowers" .shallNot, "", by rfl⟩
def clause469 : Clause snapshot :=
  ⟨(35, 2), "RTC17073.2002664202", 0, "(a) ",
   .irc "63" "taxable income defined" .exceptOtherwise, "", by rfl⟩
def clause470 : Clause snapshot :=
  ⟨(35, 3), "RTC17073.5.199832216", 6, "(d) For each ",
   .period ⟨false, true, .since, ⟨1988, 1, 1⟩, none⟩, ", the Franchise Tax Board shall recompute the standard deduction amounts prescribed in subdivision (a). That computation shall be made as follows:", by rfl⟩
def clause471 : Clause snapshot :=
  ⟨(35, 4), "RTC17074.19999879", 0, "",
   .irc "64" "ordinary income defined" .exceptOtherwise, "", by rfl⟩
def clause472 : Clause snapshot :=
  ⟨(35, 5), "RTC17075.199998710", 0, "",
   .irc "65" "ordinary loss defined" .exceptOtherwise, "", by rfl⟩
def clause473 : Clause snapshot :=
  ⟨(35, 6), "RTC17076.202523111", 0, "(a) ",
   .irc "67" "the 2-percent floor on miscellaneous itemized deductions" .exceptOtherwise, "", by rfl⟩
def clause474 : Clause snapshot :=
  ⟨(35, 6), "RTC17076.202523111", 2, "(c) ",
   .irc "67(g)" "suspension\n\t\t\t\t\t\tfor taxable years 2018 to 2025" .shallNot, "", by rfl⟩
def clause475 : Clause snapshot :=
  ⟨(35, 7), "RTC17077.20262363", 0, "",
   .irc "68" "overall limitation on itemized deductions" .exceptOtherwise, "", by rfl⟩
def clause476 : Clause snapshot :=
  ⟨(35, 7), "RTC17077.20262363", 3, "(c) ",
   .irc "68(b)(2)" "inflation adjustments" .shallNot, " However, for any taxable year beginning on or after January 1, 1992, the applicable amounts specified in subdivision (b) shall be recomputed annually in the same manner as the recomputation of income tax brackets under subdivision (h) of Section 17041.", by rfl⟩
def clause477 : Clause snapshot :=
  ⟨(35, 7), "RTC17077.20262363", 3, "(c) Section 68(b)(2) of the Internal Revenue Code, relating to inflation adjustments, shall not apply. However, for any ",
   .period ⟨false, true, .since, ⟨1992, 1, 1⟩, none⟩, ", the applicable amounts specified in subdivision (b) shall be recomputed annually in the same manner as the recomputation of income tax brackets under subdivision (h) of Section 17041.", by rfl⟩
def clause478 : Clause snapshot :=
  ⟨(35, 7), "RTC17077.20262363", 4, "(d) ",
   .irc "68(f)" "section not to apply" .shallNot, "", by rfl⟩
def clause479 : Clause snapshot :=
  ⟨(35, 8), "RTC17078.199387713", 0, "(a) ",
   .irc "988" "treatment of certain foreign currency transactions" .exceptOtherwise, "", by rfl⟩
def clause480 : Clause snapshot :=
  ⟨(35, 8), "RTC17078.199387713", 1, "(b) ",
   .irc "988(a)(3)" "source" .shallNot, "", by rfl⟩
def clause481 : Clause snapshot :=
  ⟨(35, 10), "RTC17082.20254102", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2023, 1, 1⟩, none⟩, ", the income of an incomplete gift nongrantor trust shall be included in a qualified taxpayer’s gross income to the extent the income of the trust would be taken into account in computing the qualified taxpayer’s taxable income if the trust in its entirety were treated as a grantor trust under Section 17731.", by rfl⟩
def clause482 : Clause snapshot :=
  ⟨(35, 10), "RTC17082.20254102", 11, "(2) ",
   .meaning "Qualified taxpayer" .means "a grantor of an incomplete gift nongrantor trust", "", by rfl⟩
def clause483 : Clause snapshot :=
  ⟨(35, 10), "RTC17082.20254102", 12, "(3) ",
   .meaning "Resident nongrantor trust" .means "a trust that is not a grantor trust and where the tax applies to the entire taxable income of the trust\n\t\t\t\t\t\tbased on the residency of the fiduciary or beneficiary in accordance with Section 17742", "", by rfl⟩
def clause484 : Clause snapshot :=
  ⟨(35, 11), "RTC17083.199998714", 0, "",
   .irc "85" "unemployment compensation" .shallNot, "", by rfl⟩
def clause485 : Clause snapshot :=
  ⟨(35, 15), "RTC17087.199998718", 0, "(a) ",
   .irc "86" "Social Security and Tier 1 Railroad Retirement Benefits" .shallNot, "", by rfl⟩
def clause486 : Clause snapshot :=
  ⟨(35, 15), "RTC17087.199998718", 1, "(b) ",
   .irc "72(r)" "Tier 2 Railroad Retirement Benefits" .shallNot, "", by rfl⟩
def clause487 : Clause snapshot :=
  ⟨(35, 15), "RTC17087.199998718", 2, "(c) ",
   .irc "105(h)" "sick pay under the Railroad Unemployment Insurance Act" .shallNot, "", by rfl⟩
def clause488 : Clause snapshot :=
  ⟨(35, 16), "RTC17087.5.202523113", 1, "(b) ",
   .irc "1371(f)" "cash distributions following post-termination transition period" .shallNot, "", by rfl⟩
def clause489 : Clause snapshot :=
  ⟨(35, 19), "RTC17088.20153595", 2, "(c) (1) ",
   .irc "852(b)(3)(D)" "treatment by shareholders of undistributed capital gains" .shallNot, "", by rfl⟩
def clause490 : Clause snapshot :=
  ⟨(35, 20), "RTC17088.3.199761112", 0, "(a) ",
   .irc "7518" "tax incentives relating to merchant marine capital construction funds" .exceptOtherwise, "", by rfl⟩
def clause491 : Clause snapshot :=
  ⟨(36, 1), "RTC17131.1.20027012", 3, "(2) ",
   .meaning "Eligible individual" .means "a person who was persecuted on the basis of race, religion, physical or mental disability, or sexual orientation by Nazi Germany, any other Axis regime, or any other Nazi-controlled or Nazi-allied country", "", by rfl⟩
def clause492 : Clause snapshot :=
  ⟨(36, 7), "RTC17131.15.2023131209", 1, "(b)  ",
   .window "This section" .ends ⟨2027, 1, 1⟩, "", by rfl⟩
def clause493 : Clause snapshot :=
  ⟨(36, 8), "RTC17131.16.202239", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2021, 1, 1⟩, (some (", and ", ⟨2026, 1, 1⟩))⟩, ", gross income does not include a bill credit or credits received by a customer from a community water system or wastewater treatment provider pursuant to the Water and Wastewater System Payments Under the American Rescue Plan Act of 2021 (Chapter 4.7 (commencing with Section 116773) of Part 12 of Division 104 of the Health and Safety Code).", by rfl⟩
def clause494 : Clause snapshot :=
  ⟨(36, 8), "RTC17131.16.202239", 1, "(b) ",
   .window "This section" .ends ⟨2026, 12, 1⟩, "", by rfl⟩
def clause495 : Clause snapshot :=
  ⟨(36, 9), "RTC17131.17.2022310", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2021, 1, 1⟩, (some (", and ", ⟨2026, 1, 1⟩))⟩, ", gross income does not include a bill credit or credits received by a customer from a utility applicant under the California Arrearage Payment Program (CAPP), pursuant to the California Arrearage Payment Program Under the American Rescue Plan Act of 2021 (Article 12 (commencing with Section 16429.5) of Chapter 2 of Part 2 of Division 4 of Title 2 of the Government Code).", by rfl⟩
def clause496 : Clause snapshot :=
  ⟨(36, 9), "RTC17131.17.2022310", 1, "(b) ",
   .window "This section" .ends ⟨2026, 12, 1⟩, "", by rfl⟩
def clause497 : Clause snapshot :=
  ⟨(36, 11), "RTC17131.2.20044022", 3, "(2) ",
   .meaning "Eligible individual" .means "a person who was persecuted on the basis of race or religion by the regime that was in control of the Ottoman Turkish Empire from 1915 through 1923", "", by rfl⟩
def clause498 : Clause snapshot :=
  ⟨(36, 12), "RTC17131.20.20226112", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2022, 1, 1⟩, (some (", and ", ⟨2027, 1, 1⟩))⟩, ", gross income does not include a bill credit or credits received by a customer from a utility applicant under the 2022 California Arrearage Payment Program, pursuant to Article 13 (commencing with Section 16429.8) of Chapter 2 of Part 2 of Division 4 of Title 2 of the Government Code.", by rfl⟩
def clause499 : Clause snapshot :=
  ⟨(36, 12), "RTC17131.20.20226112", 1, "(b) ",
   .window "This section" .ends ⟨2027, 12, 1⟩, "", by rfl⟩
def clause500 : Clause snapshot :=
  ⟨(36, 14), "RTC17131.21.202351", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2022, 1, 1⟩, (some (", and ", ⟨2027, 1, 1⟩))⟩, ", gross income does not include any amount relating to the discharge of any unpaid fees due or owed by a student to a community college which was discharged pursuant to subparagraph (G) of paragraph (3) of subdivision (a) of Section 32527 of the Education Code.", by rfl⟩
def clause501 : Clause snapshot :=
  ⟨(36, 14), "RTC17131.21.202351", 4, "(c) ",
   .window "This section" .ends ⟨2027, 12, 1⟩, "", by rfl⟩
def clause502 : Clause snapshot :=
  ⟨(36, 15), "RTC17131.22.202352", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2020, 1, 1⟩, (some (", and ", ⟨2028, 1, 1⟩))⟩, ", gross income does not include amounts of certain emergency financial aid grants received by a student in postsecondary education pursuant to, or described in, any of the following:", by rfl⟩
def clause503 : Clause snapshot :=
  ⟨(36, 15), "RTC17131.22.202352", 8, "(c) ",
   .window "This section" .ends ⟨2028, 12, 1⟩, "", by rfl⟩
def clause504 : Clause snapshot :=
  ⟨(36, 17), "RTC17131.4.202523116", 0, "(a) ",
   .irc "106(d)" "contributions to health savings accounts" .shallNot, "", by rfl⟩
def clause505 : Clause snapshot :=
  ⟨(36, 17), "RTC17131.4.202523116", 1, "(b) ",
   .irc "106(g)" "qualified small employer health reimbursement arrangement" .shallNot, "", by rfl⟩
def clause506 : Clause snapshot :=
  ⟨(36, 18), "RTC17131.5.20056917.6", 0, "",
   .irc "125(d)(2)(D)" "the exception for health savings accounts" .shallNot, "", by rfl⟩
def clause507 : Clause snapshot :=
  ⟨(36, 20), "RTC17131.7.2018524", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2018, 1, 1⟩, none⟩, ", gross income shall not include earned income of an eligible taxpayer.", by rfl⟩
def clause508 : Clause snapshot :=
  ⟨(36, 20), "RTC17131.7.2018524", 3, "(2) ",
   .meaning "Eligible taxpayer" .means "an individual who is a member of a federally recognized Indian tribe in this state who resides within Indian country in this state", "", by rfl⟩
def clause509 : Clause snapshot :=
  ⟨(36, 21), "RTC17131.8.202523117", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2019, 1, 1⟩, none⟩, ", gross income does not include any covered loan amount forgiven pursuant to Section 1106 of the Coronavirus Aid, Relief, and Economic Security Act (Public Law 116-136), pursuant to the Paycheck Protection Program and Health Care Enhancement Act (Public Law 116-139), pursuant to the Paycheck Protection Program Flexibility Act of 2020 (Public Law 116-142), pursuant to the Consolidated Appropriations Act, 2021 (Public Law 116-260), or pursuant to the PPP Extension Act of 2021 (Public Law 117-6).", by rfl⟩
def clause510 : Clause snapshot :=
  ⟨(36, 21), "RTC17131.8.202523117", 1, "(b) For ",
   .period ⟨true, true, .since, ⟨2019, 1, 1⟩, none⟩, ", gross income does not include any advance grant amount issued pursuant\n\t\t\t\t\t\tto Section 1110(e) of the Coronavirus Aid, Relief, and Economic Security Act (Public Law 116-136), or pursuant to Section 331 of the Consolidated Appropriations Act, 2021 (Public Law 116-260).", by rfl⟩
def clause511 : Clause snapshot :=
  ⟨(36, 21), "RTC17131.8.202523117", 2, "(c) (1) Notwithstanding Section 17280, for ",
   .period ⟨true, true, .since, ⟨2019, 1, 1⟩, none⟩, ", subsection (a) of Section 276 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall apply, except as provided.", by rfl⟩
def clause512 : Clause snapshot :=
  ⟨(36, 21), "RTC17131.8.202523117", 6, "(d) (1) Notwithstanding Section 17280, for ",
   .period ⟨true, true, .since, ⟨2019, 1, 1⟩, none⟩, ", subsection (b) of Section 276 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall apply, except as provided.", by rfl⟩
def clause513 : Clause snapshot :=
  ⟨(36, 21), "RTC17131.8.202523117", 9, "(e) (1) Notwithstanding Section 17280, for ",
   .period ⟨true, true, .since, ⟨2019, 1, 1⟩, none⟩, ", subsection (a) of Section 278 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall apply, except as provided.", by rfl⟩
def clause514 : Clause snapshot :=
  ⟨(36, 21), "RTC17131.8.202523117", 12, "(f) (1) Notwithstanding Section 17280, for ",
   .period ⟨true, true, .since, ⟨2019, 1, 1⟩, none⟩, ", subsection (b) of Section 278 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall apply, except as provided.", by rfl⟩
def clause515 : Clause snapshot :=
  ⟨(36, 21), "RTC17131.8.202523117", 14, "(g) Notwithstanding Section 17280, for ",
   .period ⟨true, true, .since, ⟨2019, 1, 1⟩, none⟩, ", Section 304(a) of Title III of Division N of the Consolidated Appropriations Act, 2021 (Public law 116-260) shall apply, except as provided.", by rfl⟩
def clause516 : Clause snapshot :=
  ⟨(36, 21), "RTC17131.8.202523117", 17, "(2) ",
   .meaning "Advance grant amount" .means "an emergency Economic Injury Disaster Loan grant pursuant to Section 1110(e) of the Coronavirus\n\t\t\t\t\t\tAid, Relief, and Economic Security Act (Public Law 116-136), or a targeted Economic Injury Disaster Loan advance pursuant to Section 331 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260)", "", by rfl⟩
def clause517 : Clause snapshot :=
  ⟨(36, 21), "RTC17131.8.202523117", 21, "(4) ",
   .meaning "Publicly traded company" .means "a publicly traded entity as described in Section 342 of Division N of the Consolidated Appropriations\n\t\t\t\t\t\tAct, 2021 (Public Law 116-260)", "", by rfl⟩
def clause518 : Clause snapshot :=
  ⟨(36, 21), "RTC17131.8.202523117", 23, "(j) ",
   .window "The amendments made by the act adding this subdivision" .operativeYearsFrom ⟨2019, 1, 1⟩, "", by rfl⟩
def clause519 : Clause snapshot :=
  ⟨(36, 21), "RTC17131.8.202523117", 24, "(k) ",
   .window "The amendments made to this section by Chapter 55 of the Statutes of 2022" .operativeYearsFrom ⟨2019, 1, 1⟩, "", by rfl⟩
def clause520 : Clause snapshot :=
  ⟨(36, 23), "RTC17132.1.2025731", 0, "For ",
   .period ⟨true, true, .since, ⟨2021, 1, 1⟩, none⟩, ", a nonresident alien’s gross income does not include any payment made by an agent pursuant to subdivision (c) of Section 18537.", by rfl⟩
def clause521 : Clause snapshot :=
  ⟨(37, 0), "RTC17132.10.20251713", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, (some (", and ", ⟨2030, 1, 1⟩))⟩, ", gross income shall not include annuity payments received by a qualified taxpayer during the taxable year, not to exceed twenty thousand dollars ($20,000), pursuant to a United States Department of Defense Survivor Benefit Plan.", by rfl⟩
def clause522 : Clause snapshot :=
  ⟨(37, 0), "RTC17132.10.20251713", 6, "(c) ",
   .window "This section" .ends ⟨2030, 12, 1⟩, "", by rfl⟩
def clause523 : Clause snapshot :=
  ⟨(37, 1), "RTC17132.11.201892193", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2014, 1, 1⟩, none⟩, ", gross income shall not include any loan amount repaid by the United States Secretary of Education or canceled pursuant to Section 1098e of Title 20 of the United States Code relating to income-based repayment.", by rfl⟩
def clause524 : Clause snapshot :=
  ⟨(37, 1), "RTC17132.11.201892193", 1, "(b) For ",
   .period ⟨true, true, .since, ⟨2017, 1, 1⟩, none⟩, ", and before January\n\t\t\t\t\t\t1, 2022, gross income shall not include any loan amount repaid by the United States Secretary of Education or canceled pursuant to Section 1087e(e) of Title 20 of the United States Code relating to income-contingent repayment.", by rfl⟩
def clause525 : Clause snapshot :=
  ⟨(37, 2), "RTC17132.3.20252152", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2026, 1, 1⟩, (some (", and ", ⟨2031, 1, 1⟩))⟩, ", gross income does not include any payment made pursuant to Section 6417 of the Internal Revenue Code, as added by Public Law 117-169, relating to elective payment of applicable credits. Sections 6417(c)(1)(C) and 6417(c)(1)(D) of the Internal Revenue Code, as added by Public Law 117-169, shall apply.", by rfl⟩
def clause526 : Clause snapshot :=
  ⟨(37, 2), "RTC17132.3.20252152", 9, "(e) ",
   .window "This section" .ends ⟨2031, 12, 1⟩, "", by rfl⟩
def clause527 : Clause snapshot :=
  ⟨(37, 3), "RTC17132.4.20209746", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2005, 1, 1⟩, none⟩, ", gross income does not include the death benefits received by an eligible individual.", by rfl⟩
def clause528 : Clause snapshot :=
  ⟨(37, 3), "RTC17132.4.20209746", 3, "(2) ",
   .meaning "Eligible individual" .means "the surviving spouse of, or a beneficiary designated by, any member of the California National Guard,\n\t\t\t\t  State Guard, or Naval Militia who dies or is killed in the performance of duty, as provided in Section 850 of the Military and Veterans Code", "", by rfl⟩
def clause529 : Clause snapshot :=
  ⟨(37, 4), "RTC17132.5.20101412", 1, "(a) Section 101(h) of the Internal Revenue Code, relating to survivor benefits attributable to service by a public safety officer who is killed in the line of duty, is modified to apply to amounts received in ",
   .period ⟨true, true, .after, ⟨1996, 12, 31⟩, none⟩, ",\n\t\t\t\t\t\twith respect to individuals dying after December 31, 1996.", by rfl⟩
def clause530 : Clause snapshot :=
  ⟨(37, 4), "RTC17132.5.20101412", 5, "(2) The amendments made to this section by Chapter 552 of the Statutes of 2004 shall apply to amounts received in ",
   .period ⟨true, true, .after, ⟨2002, 12, 31⟩, none⟩, ", with respect to deaths occurring after that date.", by rfl⟩
def clause531 : Clause snapshot :=
  ⟨(37, 7), "RTC17132.9.20251712", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, (some (", and ", ⟨2030, 1, 1⟩))⟩, ", gross income shall not include retirement pay received by a qualified taxpayer during the taxable year, not to exceed twenty thousand dollars ($20,000), from the federal government for service in the uniformed services.", by rfl⟩
def clause532 : Clause snapshot :=
  ⟨(37, 7), "RTC17132.9.20251712", 5, "(2) ",
   .meaning "Uniformed services" .means "the Armed Forces of the United States, the Army National Guard and the Air National Guard when engaged in active duty for training, inactive duty training, or full-time National Guard duty, the commissioned corps of the United States Public Health Service, and the National Oceanic and Atmospheric Administration Commissioned Officer Corps", "", by rfl⟩
def clause533 : Clause snapshot :=
  ⟨(37, 7), "RTC17132.9.20251712", 6, "(c) ",
   .window "This section" .ends ⟨2030, 12, 1⟩, "", by rfl⟩
def clause534 : Clause snapshot :=
  ⟨(37, 13), "RTC17136.1985146114", 2, "(b) This section shall be effective only for payments made in ",
   .period ⟨true, true, .since, ⟨1985, 1, 1⟩, none⟩, ".", by rfl⟩
def clause535 : Clause snapshot :=
  ⟨(37, 15), "RTC17138.2.20226741", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2022, 1, 1⟩, (some (", and ", ⟨2027, 1, 1⟩))⟩, ", gross income does not include any amount received as a rebate, voucher, or other financial incentive issued by a public water system, local government, or state agency for participation in a turf replacement water conservation program.", by rfl⟩
def clause536 : Clause snapshot :=
  ⟨(37, 15), "RTC17138.2.20226741", 2, "(c) ",
   .window "This section" .ends ⟨2027, 12, 1⟩, "", by rfl⟩
def clause537 : Clause snapshot :=
  ⟨(37, 17), "RTC17138.3.201532310", 0, "(a) For each ",
   .period ⟨false, true, .since, ⟨2015, 7, 1⟩, none⟩, ", gross income does not include an amount received as a loan forgiveness, grant, credit, rebate, voucher, or other financial incentive issued by the California Residential Mitigation Program or the California Earthquake Authority to assist a residential property owner or occupant with expenses paid, or obligations incurred, for earthquake\n\t\t\t\t\t\tloss mitigation.", by rfl⟩
def clause538 : Clause snapshot :=
  ⟨(37, 19), "RTC17138.5.20227492", 2, "(1) ",
   .meaning "Qualified amount" .means "any amount received in settlement by a qualified taxpayer from the Fire Victims Trust, established pursuant to the order of the United States Bankruptcy Court for the Northern District of California dated June 20, 2020, case number 19-30088, docket number 8053", "", by rfl⟩
def clause539 : Clause snapshot :=
  ⟨(37, 19), "RTC17138.5.20227492", 13, "(e) ",
   .window "This section" .ends ⟨2028, 1, 1⟩, "", by rfl⟩
def clause540 : Clause snapshot :=
  ⟨(37, 20), "RTC17138.6.20228412", 0, "(a) For ",
   .period ⟨true, true, .before, ⟨2027, 1, 1⟩, none⟩, ", gross income does not include any qualified amount received by a qualified taxpayer.", by rfl⟩
def clause541 : Clause snapshot :=
  ⟨(37, 20), "RTC17138.6.20228412", 2, "(1) ",
   .meaning "Qualified amount" .means "any amount received in settlement by a qualified taxpayer from Southern California Edison in settlement for claims relating to the 2017 Thomas Fire or the 2018 Woolsey Fire", "", by rfl⟩
def clause542 : Clause snapshot :=
  ⟨(37, 20), "RTC17138.6.20228412", 10, "(3) ",
   .meaning "Settlement entity" .means "the entity making the settlement payment to a qualified taxpayer as described in paragraph (2)", "", by rfl⟩
def clause543 : Clause snapshot :=
  ⟨(37, 21), "RTC17138.7.20251121", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2021, 1, 1⟩, (some (", and ", ⟨2030, 1, 1⟩))⟩, ", gross income shall not include any qualified amount received by a qualified taxpayer in the taxable year.", by rfl⟩
def clause544 : Clause snapshot :=
  ⟨(37, 21), "RTC17138.7.20251121", 2, "(1) ",
   .meaning "Qualified amount" .means "any amount received from a settlement entity by a qualified taxpayer in connection with a qualified wildfire disaster in California", "", by rfl⟩
def clause545 : Clause snapshot :=
  ⟨(37, 21), "RTC17138.7.20251121", 11, "(e) ",
   .window "This section" .ends ⟨2030, 12, 1⟩, "", by rfl⟩
def clause546 : Clause snapshot :=
  ⟨(37, 22), "RTC17138.8.20262611", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2024, 1, 1⟩, (some (", and ", ⟨2031, 1, 1⟩))⟩, ", gross income shall not include any amount received by a qualified taxpayer as a California qualified wildfire loss mitigation payment.", by rfl⟩
def clause547 : Clause snapshot :=
  ⟨(37, 22), "RTC17138.8.20262611", 5, "(2) ",
   .meaning "Qualified taxpayer" .means "a taxpayer that owns the structure for which a California qualified wildfire loss mitigation payment was received", "", by rfl⟩
def clause548 : Clause snapshot :=
  ⟨(37, 22), "RTC17138.8.20262611", 6, "(3) ",
   .meaning "Wildfire loss mitigation" .means "an activity that reduces wildfire risks to a residential structure or its contents, or both", "", by rfl⟩
def clause549 : Clause snapshot :=
  ⟨(37, 22), "RTC17138.8.20262611", 15, "(d) ",
   .window "This section" .ends ⟨2031, 12, 1⟩, "", by rfl⟩
def clause550 : Clause snapshot :=
  ⟨(37, 23), "RTC17139.2.2023555", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2020, 1, 1⟩, (some (", and ", ⟨2028, 1, 1⟩))⟩, ", gross income does not include any qualified amount received by a qualified taxpayer.", by rfl⟩
def clause551 : Clause snapshot :=
  ⟨(37, 23), "RTC17139.2.2023555", 2, "(1) ",
   .meaning "Qualified amount" .means "any amount received in settlement by a qualified taxpayer from a settlement entity in connection with the 2019 Kincade Fire", "", by rfl⟩
def clause552 : Clause snapshot :=
  ⟨(37, 23), "RTC17139.2.2023555", 7, "(3) ",
   .meaning "Settlement entity" .means "Pacific Gas and Electric Company or its subsidiary that is making the settlement payment to a qualified taxpayer", "", by rfl⟩
def clause553 : Clause snapshot :=
  ⟨(37, 23), "RTC17139.2.2023555", 14, "(e) ",
   .window "This section" .ends ⟨2028, 12, 1⟩, "", by rfl⟩
def clause554 : Clause snapshot :=
  ⟨(38, 0), "RTC17139.3.2023556", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2020, 1, 1⟩, (some (", and ", ⟨2028, 1, 1⟩))⟩, ", gross income does not include any qualified amount received by a qualified taxpayer.", by rfl⟩
def clause555 : Clause snapshot :=
  ⟨(38, 0), "RTC17139.3.2023556", 2, "(1) ",
   .meaning "Qualified amount" .means "any amount received in settlement by a qualified taxpayer from a settlement entity in connection with the 2020 Zogg Fire", "", by rfl⟩
def clause556 : Clause snapshot :=
  ⟨(38, 0), "RTC17139.3.2023556", 7, "(3) ",
   .meaning "Settlement entity" .means "Pacific Gas and Electric Company or its subsidiary that is making the settlement payment to a qualified taxpayer", "", by rfl⟩
def clause557 : Clause snapshot :=
  ⟨(38, 0), "RTC17139.3.2023556", 14, "(e) ",
   .window "This section" .ends ⟨2028, 12, 1⟩, "", by rfl⟩
def clause558 : Clause snapshot :=
  ⟨(38, 2), "RTC17139.6.200569112", 0, "",
   .irc "139A" "federal subsidies for prescription drug plans" .shallNot, "", by rfl⟩
def clause559 : Clause snapshot :=
  ⟨(38, 3), "RTC17140.202523119", 6, "(b) For ",
   .period ⟨true, true, .since, ⟨1998, 1, 1⟩, (some (", and ", ⟨2002, 1, 1⟩))⟩, ", except as otherwise provided in subdivision (c), gross income of a beneficiary or a participant does not include any of the following:", by rfl⟩
def clause560 : Clause snapshot :=
  ⟨(38, 3), "RTC17140.202523119", 9, "(c) For ",
   .period ⟨true, true, .since, ⟨1998, 1, 1⟩, (some (", and ", ⟨2002, 1, 1⟩))⟩, ":", by rfl⟩
def clause561 : Clause snapshot :=
  ⟨(38, 3), "RTC17140.202523119", 18, "(d) For ",
   .period ⟨true, true, .since, ⟨2002, 1, 1⟩, none⟩, ", Sections 529(c) and 529(e) of the Internal Revenue Code, relating to tax treatment of designated beneficiaries and contributors and to other definitions and special rules, respectively, shall apply, except as otherwise provided in Part 11 (commencing with Section 23001) and this part.", by rfl⟩
def clause562 : Clause snapshot :=
  ⟨(38, 3), "RTC17140.202523119", 27, "(g) (1) For ",
   .period ⟨true, true, .since, ⟨2021, 1, 1⟩, none⟩, ", the amendments made by Section 302(a) of Division O of the Further Consolidated Appropriations Act, 2020 (Public Law 116-94) to Section 529(c)(8) of the Internal Revenue Code, relating to distributions for certain expenses associated with registered apprenticeship programs, shall apply.", by rfl⟩
def clause563 : Clause snapshot :=
  ⟨(38, 3), "RTC17140.202523119", 28, "(2) For ",
   .period ⟨true, true, .since, ⟨2021, 1, 1⟩, none⟩, ", the amendments made by Section 302(b)(1) of Division O of the Further Consolidated Appropriations Act, 2020 (Public Law 116-94)\n\t\t\t\t\t\tto Section 529(c)(9) of the Internal Revenue Code, relating to distributions for qualified education loan repayments, shall apply.", by rfl⟩
def clause564 : Clause snapshot :=
  ⟨(38, 3), "RTC17140.202523119", 29, "(h) (1) ",
   .irc "529(c)(3)(E)" "special rollovers to Roth IRAs from long-term qualified tuition programs" .shallNot, "", by rfl⟩
def clause565 : Clause snapshot :=
  ⟨(38, 4), "RTC17140.3.202523120", 0, "",
   .irc "529" "qualified state tuition programs" .exceptOtherwise, "", by rfl⟩
def clause566 : Clause snapshot :=
  ⟨(38, 4), "RTC17140.3.202523120", 13, "(e) (1) For ",
   .period ⟨true, true, .since, ⟨2021, 1, 1⟩, none⟩, ", the amendments made by Section 302(a) of Division O of the Further Consolidated Appropriations Act, 2020 (Public Law 116-94) to Section 529(c)(8) of the Internal Revenue Code, relating to distributions for certain expenses associated with registered apprenticeship programs, shall apply.", by rfl⟩
def clause567 : Clause snapshot :=
  ⟨(38, 4), "RTC17140.3.202523120", 14, "(2) For ",
   .period ⟨true, true, .since, ⟨2021, 1, 1⟩, none⟩, ", the amendments made by Section 302(b)(1) of Division O of the Further Consolidated Appropriations Act, 2020 (Public Law 116-94) to Section 529(c)(9) of the Internal Revenue Code, relating to distributions for qualified education loan repayments, shall apply.", by rfl⟩
def clause568 : Clause snapshot :=
  ⟨(38, 4), "RTC17140.3.202523120", 15, "(f) (1) ",
   .irc "529(c)(3)(E)" "special rollovers to Roth IRAs from long-term qualified tuition programs" .shallNot, "", by rfl⟩
def clause569 : Clause snapshot :=
  ⟨(38, 5), "RTC17140.4.2026853", 0, "For ",
   .period ⟨true, true, .since, ⟨2016, 1, 1⟩, none⟩, ", Section 529A of the Internal Revenue Code, relating to qualified ABLE programs, added by Section 102 of Division B of Public Law 113-295, shall apply, except as otherwise provided.", by rfl⟩
def clause570 : Clause snapshot :=
  ⟨(38, 5), "RTC17140.4.2026853", 10, "(f) (1) For ",
   .period ⟨true, true, .since, ⟨2026, 1, 1⟩, none⟩, ", the amendments made by Section 124 of the Consolidated Appropriations Act, 2023 (Public Law 117-328) to Section 529A(e) of the Internal Revenue Code, relating to qualified ABLE programs,\n\t\t\t\t\t\tshall apply, except as otherwise provided.", by rfl⟩
def clause571 : Clause snapshot :=
  ⟨(38, 5), "RTC17140.4.2026853", 15, "(g) For ",
   .period ⟨true, true, .since, ⟨2026, 1, 1⟩, none⟩, ", the amendments made by Section 70204(a)(2) of Public Law 119-21 to Sections 529A(b)(2)(B), relating to cash contributions, and 529A(b)(6), relating to prohibition on excess contributions, of the Internal Revenue Code shall apply.", by rfl⟩
def clause572 : Clause snapshot :=
  ⟨(38, 9), "RTC17141.5.202256954", 0, "(a) Notwithstanding any other law or guidance, for ",
   .period ⟨true, true, .since, ⟨2023, 1, 1⟩, none⟩, ", gross income does not include either of the following:", by rfl⟩
def clause573 : Clause snapshot :=
  ⟨(38, 9), "RTC17141.5.202256954", 3, "(b) Notwithstanding any\n\t\t\t\t  other law or guidance, for ",
   .period ⟨true, true, .since, ⟨2023, 1, 1⟩, none⟩, ", funds deposited, any investment returns accrued, and any accrued interest in a trust account under the California Hope, Opportunity, Perseverance, and Empowerment (HOPE) for Children Trust Account Act (Chapter 16.1 (commencing with Section 18997.5) of Part 6 of Division 9 of the Welfare and Institutions Code) and any funds from a trust account that is withdrawn or transferred by an eligible youth shall not be considered earned income for purposes of eligibility for the California Earned Income Tax Credit pursuant to Section 17052 and the Young Child Tax Credit pursuant to Section 17052.1.", by rfl⟩
def clause574 : Clause snapshot :=
  ⟨(38, 13), "RTC17144.201535910", 1, "(b) ",
   .irc "108(b)(2)(G)" "foreign tax credit carryovers" .shallNot, "", by rfl⟩
def clause575 : Clause snapshot :=
  ⟨(38, 13), "RTC17144.201535910", 6, "(f) ",
   .irc "108(i)" "deferral and ratable inclusion of income arising from business indebtedness discharged by the reacquisition of a debt instrument" .shallNot, "", by rfl⟩
def clause576 : Clause snapshot :=
  ⟨(38, 15), "RTC17144.8.202480120", 2, "(c) (1) For ",
   .period ⟨true, true, .since, ⟨2021, 1, 1⟩, none⟩, ", and before January\n\t\t\t\t\t\t1, 2026, the amendments made by Section 9675(a) of the American Rescue Plan Act of 2021 (Public Law 117-2) to Section 108(f)(5) of the Internal Revenue Code, relating to the special rule for discharges in 2021 through 2025, shall apply.", by rfl⟩
def clause577 : Clause snapshot :=
  ⟨(38, 16), "RTC17145.20114902", 2, "(1) ",
   .meaning "Aggregate reported amount" .means "the aggregate amount of dividends reported by the company under paragraph (4) as exempt-interest dividends for the taxable year (including exempt-interest dividends paid after the close of the taxable year described in Section 855 of the Internal Revenue Code)", "", by rfl⟩
def clause578 : Clause snapshot :=
  ⟨(38, 16), "RTC17145.20114902", 3, "(2) ",
   .meaning "Excess reported amount" .means "the excess of the aggregate reported amount over the exempt interest of the company for the taxable year", "", by rfl⟩
def clause579 : Clause snapshot :=
  ⟨(38, 16), "RTC17145.20114902", 9, "(5) ",
   .meaning "Post-December reported amount" .means "the\n\t\t\t\t\t\taggregate reported amount determined by taking into account only dividends paid after December 31 of the taxable year", "", by rfl⟩
def clause580 : Clause snapshot :=
  ⟨(38, 16), "RTC17145.20114902", 10, "(6) ",
   .meaning "Reported exempt-interest dividend amount" .means "the amount reported to its shareholders under paragraph (4) as an exempt-interest dividend", "", by rfl⟩
def clause581 : Clause snapshot :=
  ⟨(38, 16), "RTC17145.20114902", 11, "(7) ",
   .meaning "Series" .means "a segregated portfolio of assets, the beneficial interest in which is owned by the holders of a class or series of stock of the regulated investment company that is preferred over all other classes or series with respect to that portfolio of assets", "", by rfl⟩
def clause582 : Clause snapshot :=
  ⟨(38, 19), "RTC17149.1.202523122", 0, "",
   .irc "132(f)(8)" "suspension of qualified bicycle commuting reimbursement exclusion" .shallNot, "", by rfl⟩
def clause583 : Clause snapshot :=
  ⟨(38, 20), "RTC17149.19946223", 13, "(1) ",
   .meaning "Vanpool" .means "seven or more persons commuting on a daily basis to and from work by means of a vehicle with a seating arrangement designed to carry 7 to 15 adults, including the driver, that is used to transport those persons who commute to and from work on a regular basis", "", by rfl⟩
def clause584 : Clause snapshot :=
  ⟨(38, 20), "RTC17149.19946223", 14, "(2) ",
   .meaning "Transit pass" .means "any purchase of transit rides that entitles the holder to any number of\n\t\t\t\t\t\ttransit rides to and from the workplace, whether at a discount rate or the base fare rate", "", by rfl⟩
def clause585 : Clause snapshot :=
  ⟨(38, 20), "RTC17149.19946223", 15, "(3) ",
   .meaning "Transit" .means "transportation service for use by the general public that utilizes buses, railcars, or ferries with a seating capacity of 16 or more persons", "", by rfl⟩
def clause586 : Clause snapshot :=
  ⟨(38, 20), "RTC17149.19946223", 16, "(4) ",
   .meaning "Subscription taxipool" .means "a type of service in which employers or groups of employees contract with a public or private taxi operator to provide daily commuter service for a group of preassembled subscribers on a prepaid or daily fare basis following a relatively fixed route and schedule tailored to meet the needs of the subscribers", "", by rfl⟩
def clause587 : Clause snapshot :=
  ⟨(38, 20), "RTC17149.19946223", 18, "(6) ",
   .meaning "Carpool" .means "two or more persons commuting on a daily basis to and from work by means of a vehicle with a seating arrangement designed to carry less than seven adults, including the driver", "", by rfl⟩
def clause588 : Clause snapshot :=
  ⟨(38, 20), "RTC17149.19946223", 19, "(7) ",
   .meaning "Buspool" .means "16 or more persons commuting on a daily basis to and from work by means of a vehicle with a seating arrangement designed to carry more than 15 adult passengers", "", by rfl⟩
def clause589 : Clause snapshot :=
  ⟨(38, 20), "RTC17149.19946223", 25, "(9) ",
   .meaning "Free or subsidized parking" .means "the benefit received from an employer for parking while participating in a ridesharing arrangement within California", "", by rfl⟩
def clause590 : Clause snapshot :=
  ⟨(38, 20), "RTC17149.19946223", 26, "(10) ",
   .meaning "Alternative commute program" .means "any alternative transportation method or program the purpose of which is to reduce the use of a motor vehicle by a single occupant to travel to and from that individual’s place of employment", "", by rfl⟩
def clause591 : Clause snapshot :=
  ⟨(38, 21), "RTC17149.2.202523123", 0, "",
   .irc "132(g)(2)" "qualified moving expense reimbursement suspension for taxable years 2018 to 2025" .shallNot, "", by rfl⟩
def clause592 : Clause snapshot :=
  ⟨(38, 22), "RTC17151.1.2026854", 0, "For ",
   .period ⟨true, true, .since, ⟨2026, 1, 1⟩, none⟩, ", Section 128 of the Internal Revenue Code, relating to employer contributions to 530A accounts, added by Section 70204(b)(1) of Public Law 119-21, shall apply.", by rfl⟩
def clause593 : Clause snapshot :=
  ⟨(38, 23), "RTC17151.2.2026855", 0, "For ",
   .period ⟨true, true, .since, ⟨2026, 1, 1⟩, none⟩, ", Section 139J of the Internal Revenue Code, relating to certain contributions to 530A accounts, added by Section 70204(c)(1) of Public Law 119-21, shall apply.", by rfl⟩
def clause594 : Clause snapshot :=
  ⟨(39, 0), "RTC17151.20001076", 13, "(3) ",
   .meaning "Employee" .includes "self-employed individuals within the meaning of Section 401(c)(1) of the Internal Revenue Code", "", by rfl⟩
def clause595 : Clause snapshot :=
  ⟨(39, 0), "RTC17151.20001076", 22, "(e) ",
   .irc "127" "" .shallNot, "", by rfl⟩
def clause596 : Clause snapshot :=
  ⟨(39, 1), "RTC17152.20101415", 9, "(f) ",
   .irc "121(d)(11)" "property acquired from a decedent" .shallNot, "", by rfl⟩
def clause597 : Clause snapshot :=
  ⟨(39, 4), "RTC17155.19989621", 5, "(A) ",
   .meaning "Holocaust victim" .means "a person who was persecuted by Nazi Germany or any Axis regime during any period from 1933 to 1945, inclusive", "", by rfl⟩
def clause598 : Clause snapshot :=
  ⟨(39, 6), "RTC17156.1.20262368", 0, "",
   .irc "139F" "certain amounts received by wrongfully incarcerated individuals" .shall, "", by rfl⟩
def clause599 : Clause snapshot :=
  ⟨(39, 7), "RTC17156.19996192", 1, "(b) ",
   .window "This section" .yearsFrom ⟨1999, 1, 1⟩, "", by rfl⟩
def g400 := [clause400, clause401, clause402, clause403, clause404, clause405, clause406, clause407, clause408, clause409, clause410, clause411, clause412, clause413, clause414, clause415, clause416, clause417, clause418, clause419, clause420, clause421, clause422, clause423, clause424, clause425, clause426, clause427, clause428, clause429, clause430, clause431, clause432, clause433, clause434, clause435, clause436, clause437, clause438, clause439, clause440, clause441, clause442, clause443, clause444, clause445, clause446, clause447, clause448, clause449, clause450, clause451, clause452, clause453, clause454, clause455, clause456, clause457, clause458, clause459, clause460, clause461, clause462, clause463, clause464, clause465, clause466, clause467, clause468, clause469, clause470, clause471, clause472, clause473, clause474, clause475, clause476, clause477, clause478, clause479, clause480, clause481, clause482, clause483, clause484, clause485, clause486, clause487, clause488, clause489, clause490, clause491, clause492, clause493, clause494, clause495, clause496, clause497, clause498, clause499, clause500, clause501, clause502, clause503, clause504, clause505, clause506, clause507, clause508, clause509, clause510, clause511, clause512, clause513, clause514, clause515, clause516, clause517, clause518, clause519, clause520, clause521, clause522, clause523, clause524, clause525, clause526, clause527, clause528, clause529, clause530, clause531, clause532, clause533, clause534, clause535, clause536, clause537, clause538, clause539, clause540, clause541, clause542, clause543, clause544, clause545, clause546, clause547, clause548, clause549, clause550, clause551, clause552, clause553, clause554, clause555, clause556, clause557, clause558, clause559, clause560, clause561, clause562, clause563, clause564, clause565, clause566, clause567, clause568, clause569, clause570, clause571, clause572, clause573, clause574, clause575, clause576, clause577, clause578, clause579, clause580, clause581, clause582, clause583, clause584, clause585, clause586, clause587, clause588, clause589, clause590, clause591, clause592, clause593, clause594, clause595, clause596, clause597, clause598, clause599]
end California.Statute
