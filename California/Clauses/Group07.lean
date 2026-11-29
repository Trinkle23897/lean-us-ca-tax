import California.Snapshot
import California.Reading

namespace California.Statute
open Code
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def clause1400 : Clause snapshot :=
  ⟨(105, 0), "RTC23702.200025222", 0, "",
   .irc "502" "feeder organizations" .exceptOtherwise, "", by rfl⟩
def clause1401 : Clause snapshot :=
  ⟨(105, 3), "RTC23703.7.20101460", 0, "",
   .irc "501(q)" "special rules for credit counseling organizations" .exceptOtherwise, "", by rfl⟩
def clause1402 : Clause snapshot :=
  ⟨(105, 4), "RTC23704.200025224", 0, "",
   .irc "501(e)" "cooperative hospital service organizations" .exceptOtherwise, "", by rfl⟩
def clause1403 : Clause snapshot :=
  ⟨(105, 6), "RTC23704.4.2007130227", 0, "",
   .irc "501(k)" "the treatment of certain organizations providing care of children" .exceptOtherwise, "", by rfl⟩
def clause1404 : Clause snapshot :=
  ⟨(105, 7), "RTC23704.5.200025230", 0, "",
   .irc "501(h)" "expenditures by public charities engaged in activities to influence legislation" .exceptOtherwise, "", by rfl⟩
def clause1405 : Clause snapshot :=
  ⟨(105, 8), "RTC23704.6.200025232", 0, "",
   .irc "504" "status after organization ceases to qualify for exemption under Section 501(c)(3) because of substantial lobbying or because of political activities" .exceptOtherwise, "", by rfl⟩
def clause1406 : Clause snapshot :=
  ⟨(105, 12), "RTC23708.198348895", 19, "(A) To any ",
   .period ⟨false, true, .before, ⟨1972, 1, 1⟩, none⟩, ",", by rfl⟩
def clause1407 : Clause snapshot :=
  ⟨(105, 15), "RTC23711.202523185", 0, "",
   .irc "529" "qualified state tuition programs" .exceptOtherwise, "", by rfl⟩
def clause1408 : Clause snapshot :=
  ⟨(105, 15), "RTC23711.202523185", 13, "(e) (1) ",
   .irc "529(c)(3)(E)" "special rollovers to Roth IRAs from long-term qualified tuition programs" .shallNot, "", by rfl⟩
def clause1409 : Clause snapshot :=
  ⟨(105, 16), "RTC23711.4.2026859", 0, "For ",
   .period ⟨true, true, .since, ⟨2016, 1, 1⟩, none⟩, ", Section 529A of the Internal Revenue Code, relating to qualified ABLE programs, added by Section 102 of Division B of Public Law 113-295, shall apply, except as otherwise provided.", by rfl⟩
def clause1410 : Clause snapshot :=
  ⟨(105, 16), "RTC23711.4.2026859", 10, "(f) (1) For ",
   .period ⟨true, true, .since, ⟨2026, 1, 1⟩, none⟩, ", the amendments made by Section 124 of the Consolidated Appropriations Act, 2023 (Public Law 117-328) to Section 529A(e) of the Internal Revenue Code, relating to qualified ABLE\n\t\t\t\t\t\tprograms, shall apply, except as otherwise provided.", by rfl⟩
def clause1411 : Clause snapshot :=
  ⟨(105, 16), "RTC23711.4.2026859", 12, "(g) For ",
   .period ⟨true, true, .since, ⟨2026, 1, 1⟩, none⟩, ", the amendments made by Section 70204(a)(2) of Public Law 119-21 to Sections 529A(b)(2)(B), relating to cash contributions, and 529A(b)(6), relating to prohibition on excess contributions, of the Internal Revenue Code shall apply.", by rfl⟩
def clause1412 : Clause snapshot :=
  ⟨(105, 18), "RTC23712.20101461", 0, "",
   .irc "530" "Coverdell education savings accounts" .exceptOtherwise, "", by rfl⟩
def clause1413 : Clause snapshot :=
  ⟨(105, 18), "RTC23712.20101461", 4, "(b) For ",
   .period ⟨true, true, .before, ⟨2002, 1, 1⟩, none⟩, ", Section 530(b)(1) of the Internal Revenue Code, relating to Coverdell education savings account, is modified to additionally require that upon the date that the designated beneficiary becomes 30 years of age, any balance to the credit of the beneficiary shall be distributed within 30 days after the date the beneficiary becomes 30 years of age to that beneficiary.", by rfl⟩
def clause1414 : Clause snapshot :=
  ⟨(105, 18), "RTC23712.20101461", 10, "(D) For ",
   .period ⟨true, true, .before, ⟨2005, 1, 1⟩, none⟩, ":", by rfl⟩
def clause1415 : Clause snapshot :=
  ⟨(105, 18), "RTC23712.20101461", 12, "(ii) ",
   .window "The amendments made to this section by Section 12 of Chapter 552 of the Statutes\n\t\t\t\t\t\tof 2004" .yearsAfter ⟨2002, 12, 31⟩, "", by rfl⟩
def clause1416 : Clause snapshot :=
  ⟨(105, 19), "RTC23731.200086296", 3, "This section applies to ",
   .period ⟨true, true, .after, ⟨1970, 12, 31⟩, none⟩, ".", by rfl⟩
def clause1417 : Clause snapshot :=
  ⟨(105, 20), "RTC23732.2015303490", 1, "(a) ",
   .irc "512(a)(2)" "special rule for foreign organizations" .doesNot, "", by rfl⟩
def clause1418 : Clause snapshot :=
  ⟨(105, 21), "RTC23734.199387739", 0, "(a) ",
   .irc "513" "unrelated trade or business" .exceptOtherwise, "", by rfl⟩
def clause1419 : Clause snapshot :=
  ⟨(105, 21), "RTC23734.199387739", 1, "(b) ",
   .irc "513(g)" "certain pole rentals" .shallNot, "", by rfl⟩
def clause1420 : Clause snapshot :=
  ⟨(105, 22), "RTC23735.200086297", 0, "(a) ",
   .irc "514" "unrelated debt-financed income" .exceptOtherwise, "", by rfl⟩
def clause1421 : Clause snapshot :=
  ⟨(105, 22), "RTC23735.200086297", 1, "(b) Section 10214 of Public Law 100-203, relating to the treatment of certain partnership allocations, shall apply to ",
   .period ⟨true, true, .since, ⟨1990, 1, 1⟩, none⟩, ", for property acquired by the partnership after October 13, 1987, and partnership interests acquired after October 13, 1987.", by rfl⟩
def clause1422 : Clause snapshot :=
  ⟨(106, 5), "RTC23740.200025234", 0, "",
   .irc "4911" "tax on excess expenditures to influence legislation" .exceptOtherwise, "", by rfl⟩
def clause1423 : Clause snapshot :=
  ⟨(106, 5), "RTC23740.200025234", 1, "(a) ",
   .irc "4911(a)(1)" "" .shallNot, "", by rfl⟩
def clause1424 : Clause snapshot :=
  ⟨(106, 8), "RTC23772.2020594", 42, "(d) ",
   .window "The amendments made to this section by Chapter 858 of the Statutes of 2012" .yearsFrom ⟨2012, 1, 1⟩, "", by rfl⟩
def clause1425 : Clause snapshot :=
  ⟨(106, 8), "RTC23772.2020594", 43, "(e) ",
   .window "The amendments made to this section by the act adding this subdivision" .startsOn ⟨2021, 1, 1⟩, "", by rfl⟩
def clause1426 : Clause snapshot :=
  ⟨(106, 16), "RTC23801.20032686", 9, "(h) (1) The provisions of Section 1362(b)(5) of the Internal Revenue Code, relating to authority to treat late elections, etc., as timely, shall apply only for ",
   .period ⟨true, true, .since, ⟨1997, 1, 1⟩, none⟩, ", with respect to elections under Section 1362(a) of the Internal Revenue Code for taxable years beginning on or after January 1, 1997.", by rfl⟩
def clause1427 : Clause snapshot :=
  ⟨(106, 16), "RTC23801.20032686", 9, "(h) (1) The provisions of Section 1362(b)(5) of the Internal Revenue Code, relating to authority to treat late elections, etc., as timely, shall apply only for taxable years beginning on or after January 1, 1997, with respect to elections under Section 1362(a) of the Internal Revenue Code for ",
   .period ⟨true, true, .since, ⟨1997, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1428 : Clause snapshot :=
  ⟨(106, 16), "RTC23801.20032686", 10, "(2) Notwithstanding the provisions of paragraph (1), if for any ",
   .period ⟨false, true, .since, ⟨2003, 1, 1⟩, none⟩, ", a corporation fails to qualify as an “S corporation” for federal income tax purposes solely because the federal Form 2553 (Election by a Small Business Corporation) was not filed timely, the corporation shall be treated for purposes of this part as an “S corporation” for\n\t\t\t\t\t the taxable year the “S corporation” election should have been made, and for each subsequent year until terminated, if the corporation and its shareholders have filed with the Internal Revenue Service a federal Form 2553 requesting automatic relief with respect to the late “S corporation” election, in full compliance with the federal Revenue Procedure 1997-48, I.R.B. 1997-43, and have received notification of the acceptance of the untimely filed “S corporation” election from the Internal Revenue Service. A copy of the notification shall be provided to the Franchise Tax Board upon request.", by rfl⟩
def clause1429 : Clause snapshot :=
  ⟨(106, 16), "RTC23801.20032686", 11, "(i) The provisions of Section 1362(f) of the Internal Revenue Code, relating to inadvertent invalid elections or terminations, shall apply only for ",
   .period ⟨true, true, .since, ⟨1997, 1, 1⟩, none⟩, ", with respect to elections under Section 1362(a) of the Internal Revenue Code for taxable years beginning on or after January 1, 1997.", by rfl⟩
def clause1430 : Clause snapshot :=
  ⟨(106, 16), "RTC23801.20032686", 11, "(i) The provisions of Section 1362(f) of the Internal Revenue Code, relating to inadvertent invalid elections or terminations, shall apply only for taxable years beginning on or after January 1, 1997, with respect to elections under Section 1362(a) of the Internal Revenue Code for ",
   .period ⟨true, true, .since, ⟨1997, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1431 : Clause snapshot :=
  ⟨(106, 21), "RTC23806.202523186", 2, "(c) ",
   .irc "1371(d)" "" .shallNot, "", by rfl⟩
def clause1432 : Clause snapshot :=
  ⟨(106, 21), "RTC23806.202523186", 3, "(d) (1) Subdivisions (a) and (b) shall apply to any transaction occurring on or after January 1, 1998, in a ",
   .period ⟨false, true, .since, ⟨1997, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1433 : Clause snapshot :=
  ⟨(106, 21), "RTC23806.202523186", 4, "(2) Subdivision (c) shall apply to ",
   .period ⟨true, true, .since, ⟨1997, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1434 : Clause snapshot :=
  ⟨(106, 21), "RTC23806.202523186", 5, "(e) ",
   .irc "1371(f)" "cash distributions following post-termination\n\t\t\t\t\t\ttransition period" .shallNot, "", by rfl⟩
def clause1435 : Clause snapshot :=
  ⟨(107, 0), "RTC23809.202523187", 4, "(c) The provisions of Section 1374(b)(4) of the Internal Revenue Code, relating to coordination with Section 1201(a), do not apply to ",
   .period ⟨true, true, .before, ⟨2018, 1, 1⟩, none⟩, ", and ending before January 1, 2025.", by rfl⟩
def clause1436 : Clause snapshot :=
  ⟨(107, 0), "RTC23809.202523187", 6, "(2) This subdivision applies to a corporation that, for its last ",
   .period ⟨false, true, .before, ⟨2002, 1, 1⟩, none⟩, ", was an “S” corporation for federal tax purposes and a “C” corporation for purposes of Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), and this part, and, as a result of the enactment of Chapter 35 of the Statutes of 2002, is an “S” corporation for the corporation’s taxable years beginning on or after January 1, 2002.", by rfl⟩
def clause1437 : Clause snapshot :=
  ⟨(107, 0), "RTC23809.202523187", 6, "(2) This subdivision applies to a corporation that, for its last taxable year beginning before January 1, 2002, was an “S” corporation for federal tax purposes and a “C” corporation for purposes of Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), and this part, and, as a result of the enactment of Chapter 35 of the Statutes of 2002, is an “S” corporation for the corporation’s ",
   .period ⟨true, true, .since, ⟨2002, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1438 : Clause snapshot :=
  ⟨(107, 0), "RTC23809.202523187", 8, "(f) ",
   .window "The amendments to this section made by Section 1 of Chapter 782 of the Statutes of 2004" .yearsFrom ⟨2002, 1, 1⟩, "", by rfl⟩
def clause1439 : Clause snapshot :=
  ⟨(107, 4), "RTC241.20011611", 2, "(1) ",
   .meaning "Hand tools" .means "hand-held implements and equipment, including hand-held power tools, of which any one may be transported to and from the workplace and which are\n\t\t\t\tnecessary for the ordinary and regular performance of the employee’s work, and also means the appropriate storage containers used to store those implements and that equipment", "", by rfl⟩
def clause1440 : Clause snapshot :=
  ⟨(107, 4), "RTC241.20011611", 3, "(2) ",
   .meaning "Hand tools owned and supplied by an employee" .means "only those hand tools that are either owned by the employee prior to the employment or acquired and paid for by the employee during the employment, that the employee will continue to own after termination of the employment", "", by rfl⟩
def clause1441 : Clause snapshot :=
  ⟨(107, 5), "RTC242.202480119", 5, "(2) ",
   .meaning "Space flight" .means "any flight designed for suborbital, orbital, or interplanetary travel by a space vehicle, satellite, space facility, or space station of any kind", "", by rfl⟩
def clause1442 : Clause snapshot :=
  ⟨(107, 5), "RTC242.202480119", 19, "(h) ",
   .window "This section" .ends ⟨2030, 7, 1⟩, "", by rfl⟩
def clause1443 : Clause snapshot :=
  ⟨(107, 7), "RTC24271.199387741", 0, "(a) ",
   .irc "61" "gross income defined" .exceptOtherwise, "", by rfl⟩
def clause1444 : Clause snapshot :=
  ⟨(107, 10), "RTC24272.5.199761177", 0, "(a) ",
   .irc "7518" "tax incentives relating to merchant marine capital construction funds" .exceptOtherwise, "", by rfl⟩
def clause1445 : Clause snapshot :=
  ⟨(107, 14), "RTC24276.2000862116", 0, "Section 90 of the Internal Revenue Code, relating to illegal federal irrigation subsidies, shall apply to water delivered to the taxpayer on or after January 1, 1988, in ",
   .period ⟨true, true, .since, ⟨1989, 1, 1⟩, none⟩, ", except as otherwise provided.", by rfl⟩
def clause1446 : Clause snapshot :=
  ⟨(107, 19), "RTC24306.200569159", 6, "(b) For ",
   .period ⟨true, true, .since, ⟨1998, 1, 1⟩, (some (", and ", ⟨2002, 1, 1⟩))⟩, ", except as otherwise provided in subdivision (c), gross income of a participant shall not include any of the following:", by rfl⟩
def clause1447 : Clause snapshot :=
  ⟨(107, 19), "RTC24306.200569159", 9, "(c) For ",
   .period ⟨true, true, .since, ⟨1998, 1, 1⟩, (some (", and ", ⟨2002, 1, 1⟩))⟩, ":", by rfl⟩
def clause1448 : Clause snapshot :=
  ⟨(107, 19), "RTC24306.200569159", 18, "(d) For ",
   .period ⟨true, true, .since, ⟨2002, 1, 1⟩, none⟩, ", Sections 529(c) and 529(e) of the Internal Revenue Code shall apply except as otherwise provided in Part 10 (commencing with Section 17001) and this part.", by rfl⟩
def clause1449 : Clause snapshot :=
  ⟨(107, 20), "RTC24307.201535930", 0, "(a) ",
   .irc "108" "income from discharge of indebtedness" .exceptOtherwise, "", by rfl⟩
def clause1450 : Clause snapshot :=
  ⟨(107, 20), "RTC24307.201535930", 2, "(c) ",
   .irc "108(b)(2)(G)" "foreign tax credit carryovers" .shallNot, "", by rfl⟩
def clause1451 : Clause snapshot :=
  ⟨(107, 20), "RTC24307.201535930", 5, "(f) (1) The amendments to Section 108 of the Internal Revenue Code made\n\t\t\t\t\t\tby Section 13150 of the Revenue Reconciliation Act of 1993 (Public Law 103-66), relating to exclusion from gross income for income from discharge of qualified real property business indebtedness, shall apply to discharges occurring on or after January 1, 1996, in ",
   .period ⟨true, true, .since, ⟨1996, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1452 : Clause snapshot :=
  ⟨(107, 20), "RTC24307.201535930", 8, "(g) The amendments to Section 108 of the Internal Revenue Code made by Section 13226 of the Revenue Reconciliation Act of 1993 (Public Law 103-66), relating to modifications of discharge of indebtedness provisions, shall apply to discharges occurring on or after January 1, 1996, in ",
   .period ⟨true, true, .since, ⟨1996, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1453 : Clause snapshot :=
  ⟨(107, 20), "RTC24307.201535930", 10, "(i) ",
   .irc "108(i)" "deferral and ratable inclusion of income arising from business indebtedness discharged by the reacquisition of a debt instrument" .shallNot, "", by rfl⟩
def clause1454 : Clause snapshot :=
  ⟨(107, 22), "RTC24308.10.20262612", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2024, 1, 1⟩, (some (", and ", ⟨2031, 1, 1⟩))⟩, ", gross income shall not include any amount received by a qualified taxpayer as a California qualified wildfire loss mitigation payment.", by rfl⟩
def clause1455 : Clause snapshot :=
  ⟨(107, 22), "RTC24308.10.20262612", 5, "(2) ",
   .meaning "Qualified taxpayer" .means "a taxpayer that owns the structure for which a California qualified wildfire loss mitigation payment was received", "", by rfl⟩
def clause1456 : Clause snapshot :=
  ⟨(107, 22), "RTC24308.10.20262612", 6, "(3) ",
   .meaning "Wildfire loss mitigation" .means "an activity that reduces wildfire risks to a residential structure or its contents, or both", "", by rfl⟩
def clause1457 : Clause snapshot :=
  ⟨(107, 22), "RTC24308.10.20262612", 7, "(c) ",
   .window "This section" .ends ⟨2031, 12, 1⟩, "", by rfl⟩
def clause1458 : Clause snapshot :=
  ⟨(107, 23), "RTC24308.2.2022317", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2020, 1, 1⟩, none⟩, ", gross income does not include any amount awarded as a restaurant revitalization grant pursuant to Section 9009c of Title 15 of the United States Code.", by rfl⟩
def clause1459 : Clause snapshot :=
  ⟨(107, 23), "RTC24308.2.2022317", 1, "(b) (1) Notwithstanding Section 24425, for ",
   .period ⟨true, true, .since, ⟨2020, 1, 1⟩, none⟩, ", paragraph (2) of Section 9673 of the American Rescue Plan Act of 2021 (Public Law 117-2) shall apply, except as provided.", by rfl⟩
def clause1460 : Clause snapshot :=
  ⟨(107, 23), "RTC24308.2.2022317", 4, "(d) ",
   .window "This section" .operativeYearsFrom ⟨2020, 1, 1⟩, "", by rfl⟩
def clause1461 : Clause snapshot :=
  ⟨(108, 1), "RTC24308.3.2022318", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2019, 1, 1⟩, none⟩, ", gross income does not include any amount awarded as a shuttered venue operator grant pursuant to Section 9009a of Title 15 of the United States Code.", by rfl⟩
def clause1462 : Clause snapshot :=
  ⟨(108, 1), "RTC24308.3.2022318", 1, "(b) (1) Notwithstanding Section 24425, for ",
   .period ⟨true, true, .since, ⟨2019, 1, 1⟩, none⟩, ", subsection (d) of Section 278 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall apply, except as provided.", by rfl⟩
def clause1463 : Clause snapshot :=
  ⟨(108, 1), "RTC24308.3.2022318", 8, "(2) ",
   .meaning "Publicly-traded company" .means "a publicly-traded entity\n\t\t\t\t  as described in Section 342 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260)", "", by rfl⟩
def clause1464 : Clause snapshot :=
  ⟨(108, 1), "RTC24308.3.2022318", 9, "(d) ",
   .window "This section" .operativeYearsFrom ⟨2019, 1, 1⟩, "", by rfl⟩
def clause1465 : Clause snapshot :=
  ⟨(108, 2), "RTC24308.4.2022319", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2021, 1, 1⟩, (some (", and ", ⟨2026, 1, 1⟩))⟩, ", gross income does not include a bill credit or credits received by a customer from a community water system or wastewater treatment provider pursuant to the Water and Wastewater System Payments Under the American Rescue Plan Act of 2021 (Chapter 4.7 (commencing with Section 116773) of Part 12 of Division 104 of the Health and Safety Code).", by rfl⟩
def clause1466 : Clause snapshot :=
  ⟨(108, 2), "RTC24308.4.2022319", 1, "(b) ",
   .window "This section" .ends ⟨2026, 12, 1⟩, "", by rfl⟩
def clause1467 : Clause snapshot :=
  ⟨(108, 4), "RTC24308.5.2022320", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2021, 1, 1⟩, (some (", and ", ⟨2026, 1, 1⟩))⟩, ", gross income does not include a bill credit or credits received by a customer from a utility applicant pursuant to the California Arrearage Payment Program Under the American Rescue Plan Act of 2021 (Article 12 (commencing with Section 16429.5) of Chapter 2 of Part 2 of Division 4 of Title 2 of the Government Code).", by rfl⟩
def clause1468 : Clause snapshot :=
  ⟨(108, 4), "RTC24308.5.2022320", 1, "(b) ",
   .window "This section" .ends ⟨2026, 12, 1⟩, "", by rfl⟩
def clause1469 : Clause snapshot :=
  ⟨(108, 5), "RTC24308.6.202523188", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2019, 1, 1⟩, none⟩, ", gross income does not include any covered loan amount forgiven pursuant to Section 1106 of the Coronavirus Aid, Relief, and Economic Security Act (Public Law 116-136), pursuant to the Paycheck Protection Program and Health Care Enhancement Act (Public Law 116-139), pursuant to the Paycheck Protection Program Flexibility Act of 2020 (Public Law 116-142), pursuant to the Consolidated Appropriations Act, 2021 (Public Law 116-260), or pursuant to the PPP Extension Act of 2021 (Public Law 117-6).", by rfl⟩
def clause1470 : Clause snapshot :=
  ⟨(108, 5), "RTC24308.6.202523188", 1, "(b) For ",
   .period ⟨true, true, .since, ⟨2019, 1, 1⟩, none⟩, ", gross income does not include any advance grant amount issued pursuant\n\t\t\t\t\t\tto Section 1110(e) of the Coronavirus Aid, Relief, and Economic Security Act (Public Law 116-136), or pursuant to Section 331 of the Consolidated Appropriations Act, 2021 (Public Law 116-260).", by rfl⟩
def clause1471 : Clause snapshot :=
  ⟨(108, 5), "RTC24308.6.202523188", 2, "(c) (1) Notwithstanding Section 24425, for ",
   .period ⟨true, true, .since, ⟨2019, 1, 1⟩, none⟩, ", subsection (a) of Section 276 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall apply, except as provided.", by rfl⟩
def clause1472 : Clause snapshot :=
  ⟨(108, 5), "RTC24308.6.202523188", 6, "(d) (1) Notwithstanding Section 24425, for ",
   .period ⟨true, true, .since, ⟨2019, 1, 1⟩, none⟩, ", subsection (b) of Section 276 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall apply, except as provided.", by rfl⟩
def clause1473 : Clause snapshot :=
  ⟨(108, 5), "RTC24308.6.202523188", 9, "(e) (1) Notwithstanding Section 24425, for ",
   .period ⟨true, true, .since, ⟨2019, 1, 1⟩, none⟩, ", subsection (a) of Section 278 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall apply, except as provided.", by rfl⟩
def clause1474 : Clause snapshot :=
  ⟨(108, 5), "RTC24308.6.202523188", 12, "(f) (1) Notwithstanding Section 24425, for ",
   .period ⟨true, true, .since, ⟨2019, 1, 1⟩, none⟩, ", subsection (b) of Section 278 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall apply, except as provided.", by rfl⟩
def clause1475 : Clause snapshot :=
  ⟨(108, 5), "RTC24308.6.202523188", 14, "(g) Notwithstanding Section 17280, for ",
   .period ⟨true, true, .since, ⟨2019, 1, 1⟩, none⟩, ", subsection (a) of Section 304 of Title III of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall apply, except as provided.", by rfl⟩
def clause1476 : Clause snapshot :=
  ⟨(108, 5), "RTC24308.6.202523188", 17, "(2) ",
   .meaning "Advance grant amount" .means "an emergency Economic Injury Disaster Loan grant pursuant to Section\n\t\t\t\t\t\t1110(e) of the Coronavirus Aid, Relief, and Economic Security Act (Public Law 116-136), or a targeted Economic Injury Disaster Loan advance pursuant to Section 331 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260)", "", by rfl⟩
def clause1477 : Clause snapshot :=
  ⟨(108, 5), "RTC24308.6.202523188", 21, "(4) ",
   .meaning "Publicly traded company" .means "a publicly traded entity as described in Section 342\n\t\t\t\t\t\tof Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260)", "", by rfl⟩
def clause1478 : Clause snapshot :=
  ⟨(108, 5), "RTC24308.6.202523188", 23, "(j) ",
   .window "The amendments made by the act adding this subdivision" .operativeYearsFrom ⟨2019, 1, 1⟩, "", by rfl⟩
def clause1479 : Clause snapshot :=
  ⟨(108, 6), "RTC24308.7.201532311", 0, "(a) For each ",
   .period ⟨false, true, .since, ⟨2015, 7, 1⟩, none⟩, ", gross income does not include an amount received as a loan forgiveness, grant, credit, rebate, voucher, or other financial incentive issued by the California Residential Mitigation Program or the California Earthquake Authority to assist a residential property owner or occupant with expenses paid, or obligations incurred, for earthquake\n\t\t\t\t\t\tloss mitigation.", by rfl⟩
def clause1480 : Clause snapshot :=
  ⟨(108, 8), "RTC24308.9.20226742", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2022, 1, 1⟩, (some (", and ", ⟨2027, 1, 1⟩))⟩, ", gross income does not include any amount received as a rebate, voucher, or other financial incentive issued by a public water system, local government, or state agency for participation in a turf replacement water conservation program.", by rfl⟩
def clause1481 : Clause snapshot :=
  ⟨(108, 8), "RTC24308.9.20226742", 2, "(c) ",
   .window "This section" .ends ⟨2027, 12, 1⟩, "", by rfl⟩
def clause1482 : Clause snapshot :=
  ⟨(108, 9), "RTC24309.1.20228413", 0, "(a) For ",
   .period ⟨true, true, .before, ⟨2027, 1, 1⟩, none⟩, ", gross income does not include any qualified amount received by a qualified taxpayer.", by rfl⟩
def clause1483 : Clause snapshot :=
  ⟨(108, 9), "RTC24309.1.20228413", 2, "(1) ",
   .meaning "Qualified amount" .means "any amount received in settlement by a qualified taxpayer from Southern California Edison in settlement for claims relating to the 2017\n\t\t\t\t\t\tThomas Fire or the 2018 Woolsey Fire", "", by rfl⟩
def clause1484 : Clause snapshot :=
  ⟨(108, 9), "RTC24309.1.20228413", 8, "(3) ",
   .meaning "Settlement entity" .means "the entity making the settlement payment to a qualified taxpayer as described in subparagraphs (A) and (B) of paragraph (2)", "", by rfl⟩
def clause1485 : Clause snapshot :=
  ⟨(108, 11), "RTC24309.2.20251122", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2021, 1, 1⟩, (some (", and ", ⟨2030, 1, 1⟩))⟩, ", gross income shall not include any qualified amount received by a qualified taxpayer in the taxable year.", by rfl⟩
def clause1486 : Clause snapshot :=
  ⟨(108, 11), "RTC24309.2.20251122", 2, "(1) ",
   .meaning "Qualified amount" .means "any amount received from a settlement entity by a qualified taxpayer in connection with a qualified wildfire disaster in California", "", by rfl⟩
def clause1487 : Clause snapshot :=
  ⟨(108, 11), "RTC24309.2.20251122", 7, "(4) ",
   .meaning "Settlement entity" .means "an entity making a settlement payment of a qualified amount to a qualified taxpayer", "", by rfl⟩
def clause1488 : Clause snapshot :=
  ⟨(108, 11), "RTC24309.2.20251122", 10, "(e) ",
   .window "This section" .ends ⟨2030, 12, 1⟩, "", by rfl⟩
def clause1489 : Clause snapshot :=
  ⟨(108, 12), "RTC24309.3.20227493", 2, "(1) ",
   .meaning "Qualified amount" .means "any amount received in settlement by a qualified taxpayer from the Fire Victims Trust, established pursuant to the order of the United States Bankruptcy Court for the Northern District of California dated June 20, 2020, case number 19-30088, docket number 8053", "", by rfl⟩
def clause1490 : Clause snapshot :=
  ⟨(108, 12), "RTC24309.3.20227493", 10, "(e) ",
   .window "This section" .ends ⟨2028, 1, 1⟩, "", by rfl⟩
def clause1491 : Clause snapshot :=
  ⟨(108, 13), "RTC24309.5.199832278", 0, "",
   .irc "110" "qualified lessee construction allowances for short-term leases" .exceptOtherwise, "", by rfl⟩
def clause1492 : Clause snapshot :=
  ⟨(108, 14), "RTC24309.6.20235513", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2020, 1, 1⟩, (some (", and ", ⟨2028, 1, 1⟩))⟩, ", gross income does not include any qualified amount received by a qualified taxpayer.", by rfl⟩
def clause1493 : Clause snapshot :=
  ⟨(108, 14), "RTC24309.6.20235513", 2, "(1) ",
   .meaning "Qualified amount" .means "any amount received in settlement by a qualified taxpayer from a settlement entity in connection with the 2019 Kincade Fire", "", by rfl⟩
def clause1494 : Clause snapshot :=
  ⟨(108, 14), "RTC24309.6.20235513", 6, "(3) ",
   .meaning "Settlement entity" .means "Pacific Gas and Electric Company or its subsidiary that is making the settlement payment to a qualified taxpayer", "", by rfl⟩
def clause1495 : Clause snapshot :=
  ⟨(108, 14), "RTC24309.6.20235513", 8, "(d) ",
   .window "This section" .ends ⟨2028, 12, 1⟩, "", by rfl⟩
def clause1496 : Clause snapshot :=
  ⟨(108, 15), "RTC24309.7.20235514", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2020, 1, 1⟩, (some (", and ", ⟨2028, 1, 1⟩))⟩, ", gross income does not include any qualified amount received by a qualified taxpayer.", by rfl⟩
def clause1497 : Clause snapshot :=
  ⟨(108, 15), "RTC24309.7.20235514", 2, "(1) ",
   .meaning "Qualified amount" .means "any amount received in settlement by a qualified taxpayer from a settlement entity in connection with the 2020 Zogg Fire", "", by rfl⟩
def clause1498 : Clause snapshot :=
  ⟨(108, 15), "RTC24309.7.20235514", 6, "(3) ",
   .meaning "Settlement entity" .means "Pacific Gas and Electric Company or its subsidiary that is making the settlement payment to a qualified taxpayer", "", by rfl⟩
def clause1499 : Clause snapshot :=
  ⟨(108, 15), "RTC24309.7.20235514", 8, "(d) ",
   .window "This section" .ends ⟨2028, 12, 1⟩, "", by rfl⟩
def clause1500 : Clause snapshot :=
  ⟨(108, 16), "RTC24309.9.20251721", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2024, 1, 1⟩, (some (", and ", ⟨2029, 1, 1⟩))⟩, ", gross income does not include any Chiquita Canyon elevated temperature landfill event payment amount received by a taxpayer.", by rfl⟩
def clause1501 : Clause snapshot :=
  ⟨(108, 16), "RTC24309.9.20251721", 2, "(1) ",
   .meaning "Chiquita Canyon elevated temperature landfill event" .means "the elevated temperature landfill event, beginning on May 1, 2022, that occurred beneath the Chiquita Canyon Landfill in the County of Los Angeles, California", "", by rfl⟩
def clause1502 : Clause snapshot :=
  ⟨(108, 17), "RTC24310.199111758", 0, "(a) ",
   .irc "111" "recovery of tax benefit items" .exceptOtherwise, "", by rfl⟩
def clause1503 : Clause snapshot :=
  ⟨(108, 18), "RTC24310.5.20252153", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2026, 1, 1⟩, (some (", and ", ⟨2031, 1, 1⟩))⟩, ", gross income does not include any payment made pursuant to Section 6417 of the Internal Revenue Code, as added by Public Law 117-169, relating to elective payment of applicable credits. Sections 6417(c)(1)(C) and 6417(c)(1)(D) of the Internal Revenue Code, as added by Public Law 117-169, shall apply.", by rfl⟩
def clause1504 : Clause snapshot :=
  ⟨(108, 18), "RTC24310.5.20252153", 5, "(d) ",
   .window "This section" .ends ⟨2031, 12, 1⟩, "", by rfl⟩
def clause1505 : Clause snapshot :=
  ⟨(108, 19), "RTC24311.202319623", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2020, 9, 1⟩, (some (", and ", ⟨2025, 1, 1⟩))⟩, ", gross income does not include grant allocations received by a taxpayer pursuant to the California Microbusiness COVID-19 Relief Program that is administered by the Office of Small Business Advocate pursuant to Article 9 (commencing with Section 12100.90) of Chapter 1.6 of Part 2 of Division 3 of Title 2 of the Government Code.", by rfl⟩
def clause1506 : Clause snapshot :=
  ⟨(108, 20), "RTC24312.20227366", 1, "(1) For ",
   .period ⟨true, true, .since, ⟨2020, 1, 1⟩, (some (", and ", ⟨2030, 1, 1⟩))⟩, ", grant allocations received by a taxpayer pursuant to the COVID-19 Relief Grant that is administered by the Office of Small Business Advocate, is funded by Executive Order No. E 20/21-182, and is described in a letter from the Department of Finance to the Joint Legislative Budget Committee, dated December 17, 2020, entitled, “Disaster Response-Emergency Operations Account Request—Increased Funding for the California Rebuilding Fund and Funding to Support a New COVID-19 Relief Grant for Small Businesses.”", by rfl⟩
def clause1507 : Clause snapshot :=
  ⟨(108, 20), "RTC24312.20227366", 3, "(3) For ",
   .period ⟨true, true, .since, ⟨2020, 9, 1⟩, (some (", and ", ⟨2030, 1, 1⟩))⟩, ", grant allocations received by a taxpayer pursuant to the California Venues Grant Program established by Section 12100.83.5 of the Government Code.", by rfl⟩
def clause1508 : Clause snapshot :=
  ⟨(108, 20), "RTC24312.20227366", 4, "(4) For ",
   .period ⟨true, true, .since, ⟨2021, 1, 1⟩, (some (", and ", ⟨2030, 1, 1⟩))⟩, ", grant allocations received by a taxpayer pursuant to the California Small Business and Nonprofit COVID-19 Supplemental Paid Sick Leave Relief Grant Program established by Section 12100.975 of the Government Code.", by rfl⟩
def clause1509 : Clause snapshot :=
  ⟨(109, 3), "RTC24324.2000862121", 12, "(A) ",
   .meaning "Contribution in aid of construction" .excludes "amounts paid as customer connection fees (including amounts paid to connect the customer’s line to an electric line, a gas main, a steam line, or a main water or sewer line) and amounts paid as service charges for starting or stopping services", "", by rfl⟩
def clause1510 : Clause snapshot :=
  ⟨(109, 3), "RTC24324.2000862121", 13, "(B) ",
   .meaning "Contribution in aid of construction" .includes "amounts received by a regulated public utility from a contributor to recover the federal tax imposed upon contributions in aid of construction, provided that the method used to recover the tax is authorized by Public Utilities Commission Decision 87-09-026", "", by rfl⟩
def clause1511 : Clause snapshot :=
  ⟨(109, 3), "RTC24324.2000862121", 14, "(C) ",
   .meaning "Predominantly" .means "80 percent or more", "", by rfl⟩
def clause1512 : Clause snapshot :=
  ⟨(109, 3), "RTC24324.2000862121", 15, "(D) ",
   .meaning "Regulated public utility" .means "a regulated public utility as defined by Section 7701(a)(33) of the Internal Revenue Code, except that it does not\n\t\t\t\t\t\tinclude any utility which is not required to provide electric energy, gas, water, or sewerage disposal services to members of the general public (including, in the case of a gas transmission utility, the provision of gas services by sale for resale to the general public) in its service area", "", by rfl⟩
def clause1513 : Clause snapshot :=
  ⟨(109, 5), "RTC24326.199761179", 0, "(a) ",
   .irc "136" "energy conservation subsidies provided by public utilities" .exceptOtherwise, "", by rfl⟩
def clause1514 : Clause snapshot :=
  ⟨(109, 6), "RTC24327.199695248", 0, "",
   .irc "892" "the tax treatment of foreign governments and international organizations" .shall, "", by rfl⟩
def clause1515 : Clause snapshot :=
  ⟨(109, 7), "RTC24329.20101466", 0, "",
   .irc "139" "disaster relief payments" .exceptOtherwise, "", by rfl⟩
def clause1516 : Clause snapshot :=
  ⟨(109, 8), "RTC24341.1984193127", 0, "",
   .meaning "Net income" .means "the gross income, computed under Chapter 6 (commencing with Section 24271), less the deductions allowed under this article and Article 2 (commencing with Section 24401)", "", by rfl⟩
def clause1517 : Clause snapshot :=
  ⟨(109, 10), "RTC24343.2.201126123", 5, "(1) ",
   .meaning "Expenses" .means "those expenses otherwise\n\t\t\t\t\t\tdeductible under Section 24343, except for subdivision (a), and includes, but is not limited to, club membership dues and assessments, food and beverage expenses, expenses for services furnished by the club, and reimbursements or salary adjustments to officers or employees for any of the preceding expenses", "", by rfl⟩
def clause1518 : Clause snapshot :=
  ⟨(109, 10), "RTC24343.2.201126123", 6, "(2) ",
   .meaning "Club" .means "a club as defined in Division 9 (commencing with Section 23000) of the Business and Professions Code, except a club as defined in Section 23425 thereof", "", by rfl⟩
def clause1519 : Clause snapshot :=
  ⟨(109, 11), "RTC24343.20193922", 0, "(a) ",
   .irc "162" "trade or business expenses" .exceptOtherwise, "", by rfl⟩
def clause1520 : Clause snapshot :=
  ⟨(109, 13), "RTC24343.5.2000862123", 19, "(4) ",
   .meaning "Employer-sponsored ridesharing incentive program" .means "a program undertaken by an employer either alone or in cooperation with other employers to encourage or provide, or both, fiscal other incentives to employees to make the home-to-work commute trip by any mode other than the single-occupant motor vehicle", "", by rfl⟩
def clause1521 : Clause snapshot :=
  ⟨(109, 13), "RTC24343.5.2000862123", 24, "(6) ",
   .meaning "Vanpool" .means "seven or more persons commuting on a daily basis to and from work by means of a vehicle with a seating arrangement designed to carry 7 to 15 adult persons", "", by rfl⟩
def clause1522 : Clause snapshot :=
  ⟨(109, 13), "RTC24343.5.2000862123", 25, "(7) ",
   .meaning "Monthly transit pass" .means "any bulk purchase of transit rides that entitles the purchaser to 40 or more rides per month, whether at a discount rate or the base fare rate", "", by rfl⟩
def clause1523 : Clause snapshot :=
  ⟨(109, 13), "RTC24343.5.2000862123", 26, "(8) ",
   .meaning "Transit" .means "transportation service for use by the general public that utilizes buses, railcars, or ferries with a seating capacity of 16 or more persons", "", by rfl⟩
def clause1524 : Clause snapshot :=
  ⟨(109, 13), "RTC24343.5.2000862123", 27, "(9) ",
   .meaning "Subscription taxipool" .means "a type of service in which employers or groups of employees contract with a public or private taxi operator to provide daily commuter service for a group of\n\t\t\t\t\t\tpreassembled subscribers on a prepaid or daily-fare basis, following a relatively fixed route and schedule tailored to meet the needs of the subscribers", "", by rfl⟩
def clause1525 : Clause snapshot :=
  ⟨(109, 13), "RTC24343.5.2000862123", 29, "(11) ",
   .meaning "Carpool" .means "two or more persons commuting on a daily basis to and from work by means of a vehicle with a seating arrangement designed to carry less than seven adults, including the driver", "", by rfl⟩
def clause1526 : Clause snapshot :=
  ⟨(109, 13), "RTC24343.5.2000862123", 30, "(12) ",
   .meaning "Buspool" .means "16 or more persons commuting on a daily basis to and from work by means of a vehicle with a seating arrangement designed to carry more than 15 adult passengers", "", by rfl⟩
def clause1527 : Clause snapshot :=
  ⟨(109, 14), "RTC24343.7.20023548", 0, "",
   .irc "162(k)(2)(A)(ii)" "" .shallNot, "", by rfl⟩
def clause1528 : Clause snapshot :=
  ⟨(109, 15), "RTC24343.8.20147922", 0, "For ",
   .period ⟨true, true, .since, ⟨2014, 1, 1⟩, none⟩, ", a deduction shall not be allowed for the amount of any fine or penalty paid or incurred by an owner of all or part of a professional sports franchise, where that fine or penalty is assessed or imposed by the professional sports league that includes that franchise.", by rfl⟩
def clause1529 : Clause snapshot :=
  ⟨(109, 16), "RTC24344.202523189", 0, "(a) ",
   .irc "163" "interest" .exceptOtherwise, "", by rfl⟩
def clause1530 : Clause snapshot :=
  ⟨(109, 16), "RTC24344.202523189", 3, "(2) For ",
   .period ⟨true, true, .since, ⟨1997, 1, 1⟩, none⟩, ", the amount of interest computed pursuant to paragraph (1) shall be multiplied by the same percentage used to determine the dividend\n\t\t\t\t\t\tdeduction under Section 24411 to determine that amount of interest that may be offset as provided in paragraph (1).", by rfl⟩
def clause1531 : Clause snapshot :=
  ⟨(109, 16), "RTC24344.202523189", 5, "(e) ",
   .irc "163(j)" "the limitation on business interest" .shallNot, "", by rfl⟩
def clause1532 : Clause snapshot :=
  ⟨(109, 17), "RTC24344.5.2000862126", 1, "(b) For ",
   .period ⟨true, true, .since, ⟨1987, 1, 1⟩, none⟩, ", and before the taxable year in which the debt obligation matures or is sold, exchanged, or otherwise disposed, the amount deductible under this part shall be the same as the amount deductible on the federal tax return.", by rfl⟩
def clause1533 : Clause snapshot :=
  ⟨(109, 17), "RTC24344.5.2000862126", 2, "(c) The difference between the amount deductible on the federal tax return and the amount allowable under this part, with respect to obligations issued after December 31, 1984, for ",
   .period ⟨true, true, .before, ⟨1987, 1, 1⟩, none⟩, ", shall be allowed as a deduction in the taxable year in which the debt obligation matures or is sold, exchanged, or otherwise disposed.", by rfl⟩
def clause1534 : Clause snapshot :=
  ⟨(109, 18), "RTC24344.7.2000862127", 0, "",
   .window "The amendments to Section 163 of the Internal Revenue Code made by Section 13228 of the Revenue Reconciliation Act of 1993 (P.L. 103-66), relating to modification to limitation on deduction for certain interest," .yearsFrom ⟨1996, 1, 1⟩, "", by rfl⟩
def clause1535 : Clause snapshot :=
  ⟨(109, 23), "RTC24346.2000862129", 7, "(2) Subdivision (a) shall apply to ",
   .period ⟨true, true, .after, ⟨1960, 12, 31⟩, none⟩, ", but only in the case of sales after December 31, 1960.", by rfl⟩
def clause1536 : Clause snapshot :=
  ⟨(110, 0), "RTC24347.10.2015303492", 3, "(c) ",
   .meaning "Excess\n\t\t\t\t\t\tdisaster loss" .means "a disaster loss computed pursuant to Section 165 of the Internal Revenue Code, which exceeds the net income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the net income of the year preceding the loss", "", by rfl⟩
def clause1537 : Clause snapshot :=
  ⟨(110, 4), "RTC24347.14.20232852", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2014, 1, 1⟩, (some (", and ", ⟨2029, 1, 1⟩))⟩, ", Section 165(i) of the Internal Revenue Code, relating to disaster losses, shall be applicable to any loss sustained as a result of any disaster occurring in any city, county, or city and county in this state that is proclaimed by the Governor to be in a state of emergency.", by rfl⟩
def clause1538 : Clause snapshot :=
  ⟨(110, 5), "RTC24347.2000862130", 0, "For ",
   .period ⟨true, true, .since, ⟨1990, 1, 1⟩, none⟩, ", all of the following shall apply:", by rfl⟩
def clause1539 : Clause snapshot :=
  ⟨(110, 7), "RTC24347.5.20092993", 46, "(c) ",
   .meaning "Excess disaster loss" .means "a disaster loss computed pursuant to Section 165 of the Internal Revenue Code, which exceeds the net income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the net income of the year preceding the loss", "", by rfl⟩
def clause1540 : Clause snapshot :=
  ⟨(110, 8), "RTC24347.6.2015303491", 3, "(c) ",
   .meaning "Excess disaster\n\t\t\t\t\t\tloss" .means "a disaster loss computed pursuant to Section 165 of the Internal Revenue Code, which exceeds the net income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the net income of the year preceding the loss", "", by rfl⟩
def clause1541 : Clause snapshot :=
  ⟨(110, 9), "RTC24347.7.20104496", 3, "(c) ",
   .meaning "Excess disaster loss" .means "a disaster loss computed pursuant to Section 165 of the Internal Revenue Code, which exceeds the net income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the net income of the year preceding the loss", "", by rfl⟩
def clause1542 : Clause snapshot :=
  ⟨(110, 10), "RTC24347.8.20104617", 3, "(c) ",
   .meaning "Excess disaster loss" .means "a\n\t\t\t\t\t\tdisaster loss computed pursuant to Section 165 of the Internal Revenue Code, which exceeds the net income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the net income of the year preceding the loss", "", by rfl⟩
def clause1543 : Clause snapshot :=
  ⟨(110, 11), "RTC24347.9.20104476", 7, "(c) ",
   .meaning "Excess disaster loss" .means "a disaster loss computed pursuant to Section 165 of the Internal Revenue Code, which exceeds the net income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the net income of the year preceding the loss", "", by rfl⟩
def clause1544 : Clause snapshot :=
  ⟨(110, 12), "RTC24348.20024889", 4, "(c) (1) The amendments to this section made by the act adding this subdivision shall apply only to ",
   .period ⟨true, true, .since, ⟨2002, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1545 : Clause snapshot :=
  ⟨(110, 12), "RTC24348.20024889", 5, "(2) In the case of any bank, savings and loan association, or financial corporation (whether a taxpayer or a member of a combined reporting group) that maintained a reserve for bad debts for the last ",
   .period ⟨false, true, .before, ⟨2002, 1, 1⟩, none⟩, ", and that is required by the amendments to this section made by the act adding this subdivision to change its method of computing reserves for bad debts, all of the following shall apply:", by rfl⟩
def clause1546 : Clause snapshot :=
  ⟨(110, 12), "RTC24348.20024889", 11, "(ii) As so determined, shall be taken into account on the last day of the first ",
   .period ⟨false, true, .since, ⟨2002, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1547 : Clause snapshot :=
  ⟨(110, 12), "RTC24348.20024889", 13, "(d) (1) In the case of a large bank (as defined in Section 585(c)(2) of the Internal Revenue Code), or a financial corporation that is not allowed to use the reserve for bad debts under Section 585 of the Internal Revenue Code, the term “applicable excess reserves” means the balance of the reserves described in former subparagraph (B) of paragraph (1) of subdivision (a) (prior to the amendments made by the act adding this subdivision) as of the close of the last ",
   .period ⟨false, true, .before, ⟨2002, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1548 : Clause snapshot :=
  ⟨(110, 13), "RTC24349.1.202523192", 0, "(a) ",
   .irc "280F" "limitations on depreciation for luxury automobiles and certain property used for personal purposes" .exceptOtherwise, "", by rfl⟩
def clause1549 : Clause snapshot :=
  ⟨(110, 14), "RTC24349.2.20101467", 0, "",
   .irc "280G" "golden parachute payments" .exceptOtherwise, "", by rfl⟩
def clause1550 : Clause snapshot :=
  ⟨(110, 15), "RTC24349.200569160", 9, "(c) Any grapevine replaced in a vineyard in California in a ",
   .period ⟨false, true, .since, ⟨1992, 1, 1⟩, none⟩, ", as a direct result of a phylloxera infestation in that vineyard, and any grapevine replaced in a vineyard in California in a taxable year beginning on or after January 1, 1997, as a direct result of Pierce’s disease in that vineyard, shall have a useful life of five years, except that it shall have a class life of 10 years for purposes of depreciation under Section 168(g)(2) of the Internal Revenue Code where the taxpayer has made an election under Section 263A(d)(3) of the Internal Revenue Code not to\n\t\t\t\t\t\tcapitalize costs of the infested vineyard. Every taxpayer claiming a deduction under this section with respect to a grapevine as described in this subdivision shall obtain a written certification from an independent state-certified integrated pest management adviser, or a state agricultural commissioner or adviser, that specifies that the replanting was necessary to restore a vineyard infested with phylloxera or Pierce’s disease. The taxpayer shall retain the certification for future audit purposes.", by rfl⟩
def clause1551 : Clause snapshot :=
  ⟨(110, 15), "RTC24349.200569160", 9, "(c) Any grapevine replaced in a vineyard in California in a taxable year beginning on or after January 1, 1992, as a direct result of a phylloxera infestation in that vineyard, and any grapevine replaced in a vineyard in California in a ",
   .period ⟨false, true, .since, ⟨1997, 1, 1⟩, none⟩, ", as a direct result of Pierce’s disease in that vineyard, shall have a useful life of five years, except that it shall have a class life of 10 years for purposes of depreciation under Section 168(g)(2) of the Internal Revenue Code where the taxpayer has made an election under Section 263A(d)(3) of the Internal Revenue Code not to\n\t\t\t\t\t\tcapitalize costs of the infested vineyard. Every taxpayer claiming a deduction under this section with respect to a grapevine as described in this subdivision shall obtain a written certification from an independent state-certified integrated pest management adviser, or a state agricultural commissioner or adviser, that specifies that the replanting was necessary to restore a vineyard infested with phylloxera or Pierce’s disease. The taxpayer shall retain the certification for future audit purposes.", by rfl⟩
def clause1552 : Clause snapshot :=
  ⟨(110, 15), "RTC24349.200569160", 23, "(4) ",
   .irc "167(g)(5)(E)" "treatment of distribution costs" .shallNot, "", by rfl⟩
def clause1553 : Clause snapshot :=
  ⟨(110, 15), "RTC24349.200569160", 24, "(5) ",
   .irc "167(g)(7)" "treatment of participations and residuals" .shallNot, "", by rfl⟩
def clause1554 : Clause snapshot :=
  ⟨(110, 23), "RTC24355.199761183", 0, "",
   .irc "167(f)" "treatment of property excluded from Section 197" .exceptOtherwise, "", by rfl⟩
def clause1555 : Clause snapshot :=
  ⟨(111, 2), "RTC24355.5.202623635", 0, "",
   .irc "197" "amortization of goodwill and certain other intangibles" .shall, "", by rfl⟩
def clause1556 : Clause snapshot :=
  ⟨(111, 4), "RTC24356.202523193", 6, "(5) ",
   .irc "179(c)(2)" "elections" .shallNot, "", by rfl⟩
def clause1557 : Clause snapshot :=
  ⟨(111, 4), "RTC24356.202523193", 8, "(7) ",
   .irc "179(e)" "special rules for qualified disaster assistance property" .shallNot, "", by rfl⟩
def clause1558 : Clause snapshot :=
  ⟨(111, 5), "RTC24357.1.20101471", 9, "(A) ",
   .meaning "Applicable disposition" .means "any sale, exchange, or other disposition by the donee of applicable property after the last day of the taxable year of the donor in which that property was contributed, and before the last day of the three-year period beginning on the date of the contribution of that property, unless the donee makes a certification in accordance with paragraph (3)", "", by rfl⟩
def clause1559 : Clause snapshot :=
  ⟨(111, 5), "RTC24357.1.20101471", 10, "(B) ",
   .meaning "Applicable property" .means "charitable deduction property, as defined in Section 6050L(a)(2)(A) of the Internal Revenue Code, that is tangible personal property, the use of which is identified by the donee as related to the purpose or function constituting the basis of the donee’s exemption under Section 501 of the Internal Revenue Code or Section 23701, and for which a deduction in excess of the donor’s basis is allowed", "", by rfl⟩
def clause1560 : Clause snapshot :=
  ⟨(111, 8), "RTC24357.202523195", 7, "(e) (1) ",
   .irc "170(f)(8)" "substantiation requirement for certain contributions" .exceptOtherwise, "", by rfl⟩
def clause1561 : Clause snapshot :=
  ⟨(111, 8), "RTC24357.202523195", 9, "(f) ",
   .irc "170(f)(9)" "denial of deduction where contribution for lobbying activities" .exceptOtherwise, "", by rfl⟩
def clause1562 : Clause snapshot :=
  ⟨(111, 8), "RTC24357.202523195", 12, "(h) (1) ",
   .irc "170(f)(11)(E)" "qualified appraisal and appraiser" .exceptOtherwise, "", by rfl⟩
def clause1563 : Clause snapshot :=
  ⟨(111, 8), "RTC24357.202523195", 16, "(j) (1) ",
   .irc "170(f)(17)" "recordkeeping" .exceptOtherwise, "", by rfl⟩
def clause1564 : Clause snapshot :=
  ⟨(111, 8), "RTC24357.202523195", 18, "(k) (1) ",
   .irc "170(o)" "special rules for fractional gifts" .exceptOtherwise, "", by rfl⟩
def clause1565 : Clause snapshot :=
  ⟨(111, 13), "RTC24357.7.20101472", 23, "(3) In the case of any contribution made in a ",
   .period ⟨false, true, .since, ⟨2010, 1, 1⟩, none⟩, ", the taxpayer includes with the taxpayer’s return for the taxable year of the contribution all of the following information:", by rfl⟩
def clause1566 : Clause snapshot :=
  ⟨(111, 15), "RTC24357.9.20023550", 25, "(1) ",
   .meaning "Computer technology or equipment" .means "computer software (as\n\t\t\t\t\t\tdefined by Section 197(e)(3)(B) of the Internal Revenue Code), computer or peripheral equipment (as defined by Section 168(i)(2)(B) of the Internal Revenue Code), and fiber-optic cable related to computer use", "", by rfl⟩
def clause1567 : Clause snapshot :=
  ⟨(111, 15), "RTC24357.9.20023550", 30, "(g) (1) This section shall not apply to any contribution made during any ",
   .period ⟨false, true, .since, ⟨2000, 1, 1⟩, (some (", and ", ⟨2001, 12, 31⟩))⟩, ".", by rfl⟩
def clause1568 : Clause snapshot :=
  ⟨(111, 15), "RTC24357.9.20023550", 31, "(2) This section shall not apply to any contributions made during any ",
   .period ⟨false, true, .after, ⟨2003, 12, 31⟩, none⟩, ".", by rfl⟩
def clause1569 : Clause snapshot :=
  ⟨(111, 16), "RTC24358.202523196", 8, "(d) Section 170(d)(2) of\n\t\t\t\t\t\tthe Internal Revenue Code, relating to corporations, shall apply with respect to excess contributions made during ",
   .period ⟨true, true, .since, ⟨1996, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1570 : Clause snapshot :=
  ⟨(112, 1), "RTC24365.202523197", 0, "(a) ",
   .irc "174" "research and experimental expenditures" .exceptOtherwise, "", by rfl⟩
def clause1571 : Clause snapshot :=
  ⟨(112, 1), "RTC24365.202523197", 3, "(d) The amendments made by Section 13206(a) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97),\n\t\t\t\t\t\trelating to amortization of research and experimental expenditures, for ",
   .period ⟨true, true, .since, ⟨2022, 1, 1⟩, none⟩, ", shall not apply.", by rfl⟩
def clause1572 : Clause snapshot :=
  ⟨(112, 2), "RTC24368.1.199111771", 0, "(a) ",
   .irc "167(e)" "certain term interests not depreciable" .shall, "", by rfl⟩
def clause1573 : Clause snapshot :=
  ⟨(112, 3), "RTC24369.199387749", 0, "",
   .irc "175" "soil and water conservation expenditures" .exceptOtherwise, "", by rfl⟩
def clause1574 : Clause snapshot :=
  ⟨(112, 4), "RTC24369.4.200569164", 0, "(a) ",
   .irc "198" "expensing of environmental remediation costs" .exceptOtherwise, "", by rfl⟩
def clause1575 : Clause snapshot :=
  ⟨(112, 4), "RTC24369.4.200569164", 7, "(f) ",
   .irc "198(h)" "termination" .shallNot, "", by rfl⟩
def clause1576 : Clause snapshot :=
  ⟨(112, 6), "RTC24372.3.199387751", 0, "(a) ",
   .irc "169" "amortization of pollution control facilities" .exceptOtherwise, "", by rfl⟩
def clause1577 : Clause snapshot :=
  ⟨(112, 7), "RTC24372.5.199761188", 0, "(a) ",
   .irc "194" "amortization of reforestation expenditures" .exceptOtherwise, "", by rfl⟩
def clause1578 : Clause snapshot :=
  ⟨(112, 8), "RTC24373.19891352111", 0, "",
   .irc "178" "the amortization of cost of acquiring a lease" .shall, "", by rfl⟩
def clause1579 : Clause snapshot :=
  ⟨(112, 10), "RTC24379.199387752", 0, "",
   .irc "83" "property transferred in connection with performance of services" .exceptOtherwise, "", by rfl⟩
def clause1580 : Clause snapshot :=
  ⟨(112, 12), "RTC24383.2000862153", 8, "(i) ",
   .window "This section" .yearsAfter ⟨1976, 12, 31⟩, "", by rfl⟩
def clause1581 : Clause snapshot :=
  ⟨(112, 14), "RTC24402.2000862154", 16, "(B) ",
   .irc "1223(4)" "" .shallNot, "", by rfl⟩
def clause1582 : Clause snapshot :=
  ⟨(112, 14), "RTC24402.2000862154", 17, "(4) ",
   .irc "246(c)(4)" "the holding period reduced for periods where risk of loss diminished" .exceptOtherwise, "", by rfl⟩
def clause1583 : Clause snapshot :=
  ⟨(112, 23), "RTC24409.2000862156", 0, "The election provided by Section 24407 may be made for any ",
   .period ⟨false, true, .after, ⟨1960, 12, 31⟩, none⟩, ", but only if made not later than the time prescribed by law for filing the return for that taxable year (including extensions thereof). The period so elected shall be adhered to in computing the income of the corporation for the taxable year for which the election is made and all subsequent taxable years. The election shall apply only with respect to the expenditures paid or incurred on or after June 23, 1961.", by rfl⟩
def clause1584 : Clause snapshot :=
  ⟨(113, 0), "RTC24410.20048682", 2, "(A) Eighty percent for ",
   .period ⟨true, true, .since, ⟨2004, 1, 1⟩, (some (", and ", ⟨2008, 1, 1⟩))⟩, ".", by rfl⟩
def clause1585 : Clause snapshot :=
  ⟨(113, 0), "RTC24410.20048682", 3, "(B) Eighty-five percent for ",
   .period ⟨true, true, .since, ⟨2008, 1, 1⟩, none⟩, ", and thereafter.", by rfl⟩
def clause1586 : Clause snapshot :=
  ⟨(113, 0), "RTC24410.20048682", 4, "(b) (1) For all ",
   .period ⟨true, false, .since, ⟨1997, 12, 1⟩, none⟩, ", and commencing before January 1, 2004, a taxpayer may elect to determine its deduction under this section for dividends received by the taxpayer (or the members of the taxpayer’s commonly controlled group, if any) during each taxable year from a corporation that is an insurer within the\n\t\t\t\t\t\tmeaning of Section 28 of Article XIII of the California Constitution, whether or not the insurer is engaged in business in California, in an amount equal to 80 percent of the qualified dividends received, if at the time of each dividend payment at least 80 percent of each class of stock of the insurer was owned, directly or indirectly, by the corporation receiving the dividend.", by rfl⟩
def clause1587 : Clause snapshot :=
  ⟨(113, 0), "RTC24410.20048682", 5, "(2) A taxpayer shall make the election under this subdivision by timely filing a return for at least one ",
   .period ⟨false, false, .since, ⟨1997, 12, 1⟩, none⟩, ", and commencing before January 1, 2004, expressly electing to be subject to the dividends received deduction in accordance with the percentage set forth in paragraph (1), and reporting and remitting any amounts due pursuant to that election.", by rfl⟩
def clause1588 : Clause snapshot :=
  ⟨(113, 0), "RTC24410.20048682", 8, "(A) To be subject to the dividends received deduction in accordance with the percentage set forth in paragraph (1) for all ",
   .period ⟨true, false, .since, ⟨1997, 12, 1⟩, none⟩, ", and commencing before January 1, 2004, for which the Franchise Tax Board may propose an assessment or allow a claim for refund, or in which the final determination of tax for the taxable year has not been made because of a dispute related to the dividends received deduction or the application of Section 24425 to any expense related to that dividends received deduction.", by rfl⟩
def clause1589 : Clause snapshot :=
  ⟨(113, 0), "RTC24410.20048682", 9, "(B) (i) Except as provided in clause (ii), to file a return (or amended return) and remit any amounts due pursuant to the\n\t\t\t\t\t\telection for all ",
   .period ⟨true, false, .since, ⟨1997, 12, 1⟩, none⟩, ", and commencing before January 1, 2004, for which the Franchise Tax Board may propose an assessment or allow a claim for refund, within 180 days of the effective date of the act adding this section.", by rfl⟩
def clause1590 : Clause snapshot :=
  ⟨(113, 0), "RTC24410.20048682", 12, "(6) The election is irrevocable. With respect to\n\t\t\t\t\t\telecting taxpayers, no refund, credit, or offset may be allowed for a deduction for dividends received from an insurance company in excess of the amounts allowed under this subdivision for ",
   .period ⟨true, false, .since, ⟨1997, 12, 1⟩, none⟩, ", and beginning before January 1, 2004.", by rfl⟩
def clause1591 : Clause snapshot :=
  ⟨(113, 0), "RTC24410.20048682", 21, "(B) For ",
   .period ⟨true, true, .before, ⟨2008, 1, 1⟩, none⟩, ", the applicable percentage shall be 60 percent. For taxable years beginning on or after January 1, 2008, the applicable percentage shall be 70 percent.", by rfl⟩
def clause1592 : Clause snapshot :=
  ⟨(113, 0), "RTC24410.20048682", 21, "(B) For taxable years beginning before January 1, 2008, the applicable percentage shall be 60 percent. For ",
   .period ⟨true, true, .since, ⟨2008, 1, 1⟩, none⟩, ", the applicable percentage shall be 70 percent.", by rfl⟩
def clause1593 : Clause snapshot :=
  ⟨(113, 0), "RTC24410.20048682", 35, "(A) ",
   .meaning "Direct written premiums" .means "amounts written by an insurance company in consideration for insurance and annuity contracts issued to policyholders", "", by rfl⟩
def clause1594 : Clause snapshot :=
  ⟨(113, 0), "RTC24410.20048682", 36, "(B) ",
   .meaning "Premiums from reinsurance assumed" .means "amounts received or accrued by an insurance company in consideration for liabilities it assumes from another insurance company", "", by rfl⟩
def clause1595 : Clause snapshot :=
  ⟨(113, 0), "RTC24410.20048682", 37, "(C) ",
   .meaning "Premiums ceded" .means "insurance premiums paid or accrued by an insurance company to a reinsurer to support the liabilities assumed by the reinsurer", "", by rfl⟩
def clause1596 : Clause snapshot :=
  ⟨(113, 0), "RTC24410.20048682", 38, "(2) ",
   .meaning "Total income" .means "net written premiums plus investment income", "", by rfl⟩
def clause1597 : Clause snapshot :=
  ⟨(113, 0), "RTC24410.20048682", 39, "(3) ",
   .meaning "Investment income" .means "an insurance company’s earnings from its investment portfolio, including interest, dividends, realized gains (or losses), and rent, as would be required to be reported in an insurer’s Statutory Annual Statement in accordance with the Annual Statement Instructions and Accounting Practices and Procedures Manual promulgated by the National Association of Insurance Commissioners, except as otherwise provided", "", by rfl⟩
def clause1598 : Clause snapshot :=
  ⟨(113, 0), "RTC24410.20048682", 43, "(4) For ",
   .period ⟨true, true, .before, ⟨2004, 1, 1⟩, none⟩, ", the “RBC Instructions” as defined in Section 739 of the Insurance Code means the Risk Based Capital Instructions and Report as promulgated by the National Association of Insurance Commissioners, as it read on January 1, 2004. For taxable years beginning on or after January 1, 2004, the “RBC Instructions” as defined in Section 739 of the Insurance Code means the Risk Based Capital Instructions and Report as\n\t\t\t\t\t\tpromulgated by the National Association of Insurance Commissioners, or any substantially equivalent successor instructions and report, as it read on January 1 of the year in which the taxpayer’s taxable year begins.", by rfl⟩
def clause1599 : Clause snapshot :=
  ⟨(113, 0), "RTC24410.20048682", 43, "(4) For taxable years beginning before January 1, 2004, the “RBC Instructions” as defined in Section 739 of the Insurance Code means the Risk Based Capital Instructions and Report as promulgated by the National Association of Insurance Commissioners, as it read on January 1, 2004. For ",
   .period ⟨true, true, .since, ⟨2004, 1, 1⟩, none⟩, ", the “RBC Instructions” as defined in Section 739 of the Insurance Code means the Risk Based Capital Instructions and Report as\n\t\t\t\t\t\tpromulgated by the National Association of Insurance Commissioners, or any substantially equivalent successor instructions and report, as it read on January 1 of the year in which the taxpayer’s taxable year begins.", by rfl⟩
def g1400 := [clause1400, clause1401, clause1402, clause1403, clause1404, clause1405, clause1406, clause1407, clause1408, clause1409, clause1410, clause1411, clause1412, clause1413, clause1414, clause1415, clause1416, clause1417, clause1418, clause1419, clause1420, clause1421, clause1422, clause1423, clause1424, clause1425, clause1426, clause1427, clause1428, clause1429, clause1430, clause1431, clause1432, clause1433, clause1434, clause1435, clause1436, clause1437, clause1438, clause1439, clause1440, clause1441, clause1442, clause1443, clause1444, clause1445, clause1446, clause1447, clause1448, clause1449, clause1450, clause1451, clause1452, clause1453, clause1454, clause1455, clause1456, clause1457, clause1458, clause1459, clause1460, clause1461, clause1462, clause1463, clause1464, clause1465, clause1466, clause1467, clause1468, clause1469, clause1470, clause1471, clause1472, clause1473, clause1474, clause1475, clause1476, clause1477, clause1478, clause1479, clause1480, clause1481, clause1482, clause1483, clause1484, clause1485, clause1486, clause1487, clause1488, clause1489, clause1490, clause1491, clause1492, clause1493, clause1494, clause1495, clause1496, clause1497, clause1498, clause1499, clause1500, clause1501, clause1502, clause1503, clause1504, clause1505, clause1506, clause1507, clause1508, clause1509, clause1510, clause1511, clause1512, clause1513, clause1514, clause1515, clause1516, clause1517, clause1518, clause1519, clause1520, clause1521, clause1522, clause1523, clause1524, clause1525, clause1526, clause1527, clause1528, clause1529, clause1530, clause1531, clause1532, clause1533, clause1534, clause1535, clause1536, clause1537, clause1538, clause1539, clause1540, clause1541, clause1542, clause1543, clause1544, clause1545, clause1546, clause1547, clause1548, clause1549, clause1550, clause1551, clause1552, clause1553, clause1554, clause1555, clause1556, clause1557, clause1558, clause1559, clause1560, clause1561, clause1562, clause1563, clause1564, clause1565, clause1566, clause1567, clause1568, clause1569, clause1570, clause1571, clause1572, clause1573, clause1574, clause1575, clause1576, clause1577, clause1578, clause1579, clause1580, clause1581, clause1582, clause1583, clause1584, clause1585, clause1586, clause1587, clause1588, clause1589, clause1590, clause1591, clause1592, clause1593, clause1594, clause1595, clause1596, clause1597, clause1598, clause1599]
end California.Statute
