import California.Snapshot
import California.Reading

namespace California.Statute
open Code
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def clause1600 : Clause snapshot :=
  ⟨(113, 1), "RTC24411.199760594", 9, "",
   .meaning "Construction project" .excludes "the operation, rental, leasing, or depletion of real property, land, or any improvement thereto", "", by rfl⟩
def clause1601 : Clause snapshot :=
  ⟨(113, 1), "RTC24411.199760594", 10, "(2) ",
   .meaning "Location of which is not subject to the taxpayer’s control" .means "that the place at which the majority of the construction takes place results from the nature or character of the construction project and not as a result of the terms of the contract or agreement governing the construction project", "", by rfl⟩
def clause1602 : Clause snapshot :=
  ⟨(113, 2), "RTC24414.199387817", 0, "(a) ",
   .irc "195" "startup expenditures" .exceptOtherwise, "", by rfl⟩
def clause1603 : Clause snapshot :=
  ⟨(113, 3), "RTC24415.2000862158", 7, "(3) ",
   .meaning "Trust" .means "a trust described in subdivision (a)", "", by rfl⟩
def clause1604 : Clause snapshot :=
  ⟨(113, 5), "RTC24416.202623636", 1, "(a) (1) Net operating losses attributable to ",
   .period ⟨true, true, .before, ⟨1987, 1, 1⟩, none⟩, ", shall not be allowed.", by rfl⟩
def clause1605 : Clause snapshot :=
  ⟨(113, 5), "RTC24416.202623636", 2, "(2) A net operating loss shall not be carried forward to any ",
   .period ⟨false, true, .before, ⟨1987, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1606 : Clause snapshot :=
  ⟨(113, 5), "RTC24416.202623636", 5, "(A) Fifty percent for any ",
   .period ⟨false, true, .before, ⟨2000, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1607 : Clause snapshot :=
  ⟨(113, 5), "RTC24416.202623636", 6, "(B) Fifty-five percent for any ",
   .period ⟨false, true, .since, ⟨2000, 1, 1⟩, (some (", and ", ⟨2002, 1, 1⟩))⟩, ".", by rfl⟩
def clause1608 : Clause snapshot :=
  ⟨(113, 5), "RTC24416.202623636", 7, "(C) Sixty percent for any ",
   .period ⟨false, true, .since, ⟨2002, 1, 1⟩, (some (", and ", ⟨2004, 1, 1⟩))⟩, ".", by rfl⟩
def clause1609 : Clause snapshot :=
  ⟨(113, 5), "RTC24416.202623636", 8, "(D) One hundred percent for any ",
   .period ⟨false, true, .since, ⟨2004, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1610 : Clause snapshot :=
  ⟨(113, 5), "RTC24416.202623636", 9, "(2) ",
   .irc "172(b)(2)(C)" "" .shallNot, "", by rfl⟩
def clause1611 : Clause snapshot :=
  ⟨(113, 5), "RTC24416.202623636", 10, "(3) In the case\n\t\t\t\t\t\tof a taxpayer who has a net operating loss in any ",
   .period ⟨false, true, .since, ⟨1994, 1, 1⟩, none⟩, ", and who operates a new business during that taxable year, each of the\n\t\t\t\t\t\tfollowing shall apply to each loss incurred during the first three taxable years of operating the new business:", by rfl⟩
def clause1612 : Clause snapshot :=
  ⟨(113, 5), "RTC24416.202623636", 16, "(4) In the case of a taxpayer who has a net operating loss in any ",
   .period ⟨false, true, .since, ⟨1994, 1, 1⟩, none⟩, ", and who operates an eligible small business during that taxable year, each of the following apply:", by rfl⟩
def clause1613 : Clause snapshot :=
  ⟨(113, 5), "RTC24416.202623636", 22, "(5) In the case of a taxpayer who has a net operating loss in a ",
   .period ⟨false, true, .since, ⟨1994, 1, 1⟩, none⟩, ", and who operates a business that qualifies as both a new business and an eligible small business under this section, that business shall be treated as a new business for the first three taxable years of the new business.", by rfl⟩
def clause1614 : Clause snapshot :=
  ⟨(113, 5), "RTC24416.202623636", 23, "(6) In the case of a taxpayer who has a net operating loss in a ",
   .period ⟨false, true, .since, ⟨1994, 1, 1⟩, none⟩, ", and who operates more than one business, and more than one of those businesses\n\t\t\t\t\t\tqualifies as either a new business or an eligible small business under this section, paragraph (2) shall be applied first, except that if there is any remaining portion of the net operating loss after application of clause (i) of subparagraph (B) of paragraph (2), paragraph (3) shall be applied to the remaining portion of the net operating loss as though that remaining portion of the net operating loss constituted the entire net operating loss.", by rfl⟩
def clause1615 : Clause snapshot :=
  ⟨(113, 5), "RTC24416.202623636", 27, "(1) Net operating loss carrybacks shall not be allowed for any net operating losses attributable to ",
   .period ⟨true, true, .after, ⟨2018, 12, 31⟩, (some (", and ", ⟨2013, 1, 1⟩))⟩, ".", by rfl⟩
def clause1616 : Clause snapshot :=
  ⟨(113, 5), "RTC24416.202623636", 28, "(2) A net operating loss attributable to ",
   .period ⟨true, true, .since, ⟨2013, 1, 1⟩, none⟩, ", and before\n\t\t\t\t\t\tJanuary 1, 2019, shall be a net operating loss carryback to each of the two taxable years preceding the taxable year of the loss in lieu of the number of years provided therein.", by rfl⟩
def clause1617 : Clause snapshot :=
  ⟨(113, 5), "RTC24416.202623636", 29, "(A) For a net operating loss attributable to a ",
   .period ⟨false, true, .since, ⟨2013, 1, 1⟩, (some (", and ", ⟨2014, 1, 1⟩))⟩, ", the amount of carryback to any taxable year shall not exceed 50 percent of the net operating loss.", by rfl⟩
def clause1618 : Clause snapshot :=
  ⟨(113, 5), "RTC24416.202623636", 30, "(B) For a net operating loss attributable to a ",
   .period ⟨false, true, .since, ⟨2014, 1, 1⟩, (some (", and ", ⟨2015, 1, 1⟩))⟩, ", the amount of carryback to any taxable year shall not exceed 75 percent of the net operating loss.", by rfl⟩
def clause1619 : Clause snapshot :=
  ⟨(113, 5), "RTC24416.202623636", 32, "(3) A net operating loss carryback shall not be carried back to any ",
   .period ⟨false, true, .before, ⟨2011, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1620 : Clause snapshot :=
  ⟨(113, 5), "RTC24416.202623636", 35, "(C) ",
   .irc "172(b)(1)(A)" "" .shallNot, "", by rfl⟩
def clause1621 : Clause snapshot :=
  ⟨(113, 5), "RTC24416.202623636", 36, "(D) ",
   .irc "172(b)(1)(D)" "" .shallNot, "", by rfl⟩
def clause1622 : Clause snapshot :=
  ⟨(113, 5), "RTC24416.202623636", 44, "(4) The net operating loss attributable to ",
   .period ⟨true, true, .since, ⟨1987, 1, 1⟩, (some (", and ", ⟨1994, 1, 1⟩))⟩, ", shall be a net operating loss carryover to each of the 10 taxable years following the year of the loss if it is incurred by a corporation that was either of the following:", by rfl⟩
def clause1623 : Clause snapshot :=
  ⟨(113, 5), "RTC24416.202623636", 48, "(1) ",
   .meaning "Eligible small business" .means "any trade or business that has gross receipts, less returns and allowances, of less than one million dollars ($1,000,000) during the income year", "", by rfl⟩
def clause1624 : Clause snapshot :=
  ⟨(113, 5), "RTC24416.202623636", 61, "(7) (A) For ",
   .period ⟨true, true, .since, ⟨1997, 1, 1⟩, none⟩, ", the term “new business” shall include any taxpayer that is engaged in biopharmaceutical activities or other biotechnology activities that are described in Codes 2833 to 2836, inclusive, of the Standard Industrial Classification (SIC) Manual published by the United States Office of Management and Budget, 1987 edition, and as further amended, and that has not received regulatory approval for any product from the Food and Drug Administration.", by rfl⟩
def clause1625 : Clause snapshot :=
  ⟨(113, 5), "RTC24416.202623636", 64, "(ii) ",
   .meaning "Other biotechnology activities" .means "activities consisting of the application of recombinant DNA technology to produce commercial products, as well as activities regarding pharmaceutical delivery systems designed to provide a measure of control over the rate, duration, and site of pharmaceutical delivery", "", by rfl⟩
def clause1626 : Clause snapshot :=
  ⟨(113, 5), "RTC24416.202623636", 70, "(k) Except as otherwise provided, the amendments made by Chapter 107 of the Statutes of 2000 apply to net operating losses for ",
   .period ⟨true, true, .since, ⟨2000, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1627 : Clause snapshot :=
  ⟨(113, 6), "RTC24416.21.202623641", 0, "(a) Notwithstanding Sections 24416, 24416.1, 24416.4, and 24416.7, Sections 24416.2, 24416.5, and 24416.6, as those sections read on November 30, 2014, and Section 172 of the Internal Revenue Code, relating to net operating loss deduction, no net operating loss deduction shall be allowed for any ",
   .period ⟨false, true, .since, ⟨2008, 1, 1⟩, (some (", and ", ⟨2012, 1, 1⟩))⟩, ".", by rfl⟩
def clause1628 : Clause snapshot :=
  ⟨(113, 6), "RTC24416.21.202623641", 2, "(1) By one year, for losses incurred in ",
   .period ⟨true, true, .since, ⟨2010, 1, 1⟩, (some (", and ", ⟨2011, 1, 1⟩))⟩, ".", by rfl⟩
def clause1629 : Clause snapshot :=
  ⟨(113, 6), "RTC24416.21.202623641", 3, "(2) By two years, for losses incurred in ",
   .period ⟨true, true, .since, ⟨2009, 1, 1⟩, (some (", and ", ⟨2010, 1, 1⟩))⟩, ".", by rfl⟩
def clause1630 : Clause snapshot :=
  ⟨(113, 6), "RTC24416.21.202623641", 4, "(3) By three years, for losses incurred in ",
   .period ⟨true, true, .since, ⟨2008, 1, 1⟩, (some (", and ", ⟨2009, 1, 1⟩))⟩, ".", by rfl⟩
def clause1631 : Clause snapshot :=
  ⟨(113, 6), "RTC24416.21.202623641", 5, "(4) By four years, for losses incurred in ",
   .period ⟨true, true, .before, ⟨2008, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1632 : Clause snapshot :=
  ⟨(113, 6), "RTC24416.21.202623641", 6, "(c) Notwithstanding subdivision (a), a net operating loss deduction shall be allowed for carryback of a net operating loss attributable to a ",
   .period ⟨false, true, .since, ⟨2013, 1, 1⟩, none⟩, ", and before\n\t\t\t\t\t\tJanuary 1, 2019.", by rfl⟩
def clause1633 : Clause snapshot :=
  ⟨(113, 6), "RTC24416.21.202623641", 7, "(d)  The disallowance of any net operating loss deduction for any ",
   .period ⟨false, true, .since, ⟨2008, 1, 1⟩, (some (", and ", ⟨2010, 1, 1⟩))⟩, ", pursuant to subdivision (a) shall not apply to a taxpayer with income subject to tax under this part of less than five hundred thousand dollars ($500,000) for the taxable year.", by rfl⟩
def clause1634 : Clause snapshot :=
  ⟨(113, 6), "RTC24416.21.202623641", 8, "(e) (1) The disallowance of any net operating loss deduction for any ",
   .period ⟨false, true, .since, ⟨2010, 1, 1⟩, (some (", and ", ⟨2012, 1, 1⟩))⟩, ", pursuant to subdivision (a) shall not apply to a taxpayer with preapportioned income of less than three hundred thousand dollars ($300,000) for the taxable year.", by rfl⟩
def clause1635 : Clause snapshot :=
  ⟨(113, 7), "RTC24416.22.202623642", 0, "Notwithstanding Section 24416.1, 24416.4, or 22416.7, or Section 24416.2, 24416.5, or 24416.6, as those sections read on November 30, 2014, to the contrary, a net operating loss attributable to a ",
   .period ⟨false, true, .since, ⟨2008, 1, 1⟩, none⟩, ", shall be a net operating carryover to each of the 20 taxable years following the year of the loss, and a net operating loss attributable to a taxable year beginning on or after January 1, 2013, and before January 1, 2019, shall also be a net operating loss carryback to each of the two taxable years preceding the taxable year of loss.", by rfl⟩
def clause1636 : Clause snapshot :=
  ⟨(113, 7), "RTC24416.22.202623642", 0, "Notwithstanding Section 24416.1, 24416.4, or 22416.7, or Section 24416.2, 24416.5, or 24416.6, as those sections read on November 30, 2014, to the contrary, a net operating loss attributable to a taxable year beginning on or after January 1, 2008, shall be a net operating carryover to each of the 20 taxable years following the year of the loss, and a net operating loss attributable to a ",
   .period ⟨false, true, .since, ⟨2013, 1, 1⟩, (some (", and ", ⟨2019, 1, 1⟩))⟩, ", shall also be a net operating loss carryback to each of the two taxable years preceding the taxable year of loss.", by rfl⟩
def clause1637 : Clause snapshot :=
  ⟨(113, 8), "RTC24416.23.2022321", 0, "(a) Notwithstanding Sections 24416, 24416.1, 24416.4, 24416.7, and 24416.22, former Sections 24416.2, 24416.5, 24416.6, and 24416.20, and Section 172 of the Internal Revenue Code, a net operating loss deduction shall not be allowed for any ",
   .period ⟨false, true, .since, ⟨2020, 1, 1⟩, (some (", and ", ⟨2022, 1, 1⟩))⟩, ".", by rfl⟩
def clause1638 : Clause snapshot :=
  ⟨(113, 8), "RTC24416.23.2022321", 2, "(1) By one year, for losses incurred in ",
   .period ⟨true, true, .since, ⟨2021, 1, 1⟩, (some (", and ", ⟨2022, 1, 1⟩))⟩, ".", by rfl⟩
def clause1639 : Clause snapshot :=
  ⟨(113, 8), "RTC24416.23.2022321", 3, "(2) By two years, for losses incurred in ",
   .period ⟨true, true, .since, ⟨2020, 1, 1⟩, (some (", and ", ⟨2021, 1, 1⟩))⟩, ".", by rfl⟩
def clause1640 : Clause snapshot :=
  ⟨(113, 8), "RTC24416.23.2022321", 4, "(3) By three years, for losses incurred in ",
   .period ⟨true, true, .before, ⟨2020, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1641 : Clause snapshot :=
  ⟨(113, 8), "RTC24416.23.2022321", 5, "(c) The disallowance of any net operating loss deduction for any ",
   .period ⟨false, true, .since, ⟨2020, 1, 1⟩, (some (", and ", ⟨2022, 1, 1⟩))⟩, ", pursuant to subdivision (a) shall not apply to a taxpayer with income subject to tax under this part of less than one million dollars ($1,000,000) for the taxable year.", by rfl⟩
def clause1642 : Clause snapshot :=
  ⟨(113, 8), "RTC24416.23.2022321", 6, "(d) ",
   .window "The amendments made to this section by the act adding this subdivision" .operativeYearsFrom ⟨2022, 1, 1⟩, "", by rfl⟩
def clause1643 : Clause snapshot :=
  ⟨(113, 9), "RTC24416.24.20244213", 0, "(a) Notwithstanding Sections 24416, 24416.1, 24416.4, 24416.7, and 24416.22, former Sections 24416.2, 24416.5, 24416.6, and 24416.20, and Section 172 of the Internal Revenue Code, a net operating loss deduction shall not be allowed for any ",
   .period ⟨false, true, .since, ⟨2024, 1, 1⟩, (some (", and ", ⟨2027, 1, 1⟩))⟩, ".", by rfl⟩
def clause1644 : Clause snapshot :=
  ⟨(113, 9), "RTC24416.24.20244213", 2, "(1) By one year, for losses incurred in ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, (some (", and ", ⟨2026, 1, 1⟩))⟩, ".", by rfl⟩
def clause1645 : Clause snapshot :=
  ⟨(113, 9), "RTC24416.24.20244213", 3, "(2) By two years, for losses incurred in ",
   .period ⟨true, true, .since, ⟨2024, 1, 1⟩, (some (", and ", ⟨2025, 1, 1⟩))⟩, ".", by rfl⟩
def clause1646 : Clause snapshot :=
  ⟨(113, 9), "RTC24416.24.20244213", 4, "(3) By three years, for losses incurred in ",
   .period ⟨true, true, .before, ⟨2024, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1647 : Clause snapshot :=
  ⟨(113, 9), "RTC24416.24.20244213", 5, "(c) The disallowance of any net operating loss deduction for any ",
   .period ⟨false, true, .since, ⟨2024, 1, 1⟩, (some (", and ", ⟨2027, 1, 1⟩))⟩, ", pursuant to subdivision (a) shall not apply to a taxpayer with income subject to tax under this part of less than one million dollars ($1,000,000) for the taxable year.", by rfl⟩
def clause1648 : Clause snapshot :=
  ⟨(113, 9), "RTC24416.24.20244213", 6, "(d) (1) For ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, (some (", and ", ⟨2026, 1, 1⟩))⟩, ", this section shall not apply if, by May\n\t\t\t\t\t\t14, 2025, the Director of Finance determines that General Fund money over the multiyear forecast is sufficient without the revenue impact of the net operating loss suspension and credit limitation, and pursuant to legislation in the annual Budget Act to not apply this section of law.", by rfl⟩
def clause1649 : Clause snapshot :=
  ⟨(113, 9), "RTC24416.24.20244213", 7, "(2) For ",
   .period ⟨true, true, .since, ⟨2026, 1, 1⟩, (some (", and ", ⟨2027, 1, 1⟩))⟩, ", this section shall not apply if, by May 14, 2026, the Director of Finance determines that General Fund money over the multiyear forecast is sufficient without the revenue impact of the net operating loss suspension and credit limitation, and pursuant to legislation in the annual Budget Act to not apply this section of law.", by rfl⟩
def clause1650 : Clause snapshot :=
  ⟨(113, 10), "RTC24416.3.202623638", 0, "(a) Notwithstanding Sections 24416, 24416.1, 24416.4, and 24416.7, or Sections 24416.2, 24416.5, and 24416.6, as those sections read on November 30, 2014, and Section 172 of the Internal Revenue Code, relating to net operating loss deduction, no net operating loss deduction shall be allowed for any ",
   .period ⟨false, true, .since, ⟨2002, 1, 1⟩, (some (", and ", ⟨2004, 1, 1⟩))⟩, ".", by rfl⟩
def clause1651 : Clause snapshot :=
  ⟨(113, 10), "RTC24416.3.202623638", 2, "(1) By one year, for losses incurred in ",
   .period ⟨true, true, .since, ⟨2002, 1, 1⟩, (some (", and ", ⟨2003, 1, 1⟩))⟩, ".", by rfl⟩
def clause1652 : Clause snapshot :=
  ⟨(113, 10), "RTC24416.3.202623638", 3, "(2) By two years, for losses incurred in ",
   .period ⟨true, true, .before, ⟨2002, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1653 : Clause snapshot :=
  ⟨(113, 11), "RTC24416.4.202623639", 2, "(2) In the case of a financial institution to which Section 585, 586, or 593 of the Internal Revenue Code applies, a net operating loss for any ",
   .period ⟨false, true, .since, ⟨1984, 1, 1⟩, none⟩, ", shall be a net operating loss carryover to each of the five years following the taxable year of the loss. Subdivision (b) of Section 24416.1 shall not apply.", by rfl⟩
def clause1654 : Clause snapshot :=
  ⟨(113, 11), "RTC24416.4.202623639", 12, "(7) ",
   .meaning "Los Angeles Revitalization Zone expiration date" .means "the date the Los Angeles Revitalization Zone designation expires, is repealed, or becomes inoperative pursuant to Section 7102, 7103, or 7104 of the Government Code", "", by rfl⟩
def clause1655 : Clause snapshot :=
  ⟨(113, 12), "RTC24416.7.202623640", 18, "(f) This section applies to net operating losses attributable to ",
   .period ⟨true, true, .since, ⟨2001, 1, 1⟩, (some (", and ", ⟨2003, 1, 1⟩))⟩, ".", by rfl⟩
def clause1656 : Clause snapshot :=
  ⟨(113, 15), "RTC24422.3.20193927", 0, "(a) ",
   .irc "263A" "capitalization and inclusion in inventory costs of certain expenses" .exceptOtherwise, "", by rfl⟩
def clause1657 : Clause snapshot :=
  ⟨(113, 15), "RTC24422.3.20193927", 1, "(b) (1) For ",
   .period ⟨true, true, .since, ⟨2019, 1, 1⟩, none⟩, ", the amendments made by Section 13102(b) of the Tax Cuts and Jobs Act (Public Law 115-97) to\n\t\t\t\t\t\tSection 263A of the Internal Revenue Code, relating to capitalization and inclusion in inventory cost of certain expenses, shall apply, except as otherwise provided.", by rfl⟩
def clause1658 : Clause snapshot :=
  ⟨(113, 15), "RTC24422.3.20193927", 4, "(C) Notwithstanding subparagraph (B), a taxpayer may elect to apply the provisions of this subdivision to ",
   .period ⟨true, true, .since, ⟨2018, 1, 1⟩, (some (", and ", ⟨2019, 1, 1⟩))⟩, ".", by rfl⟩
def clause1659 : Clause snapshot :=
  ⟨(113, 16), "RTC24424.20023552", 0, "",
   .irc "264" "certain amounts paid in connection with insurance contracts" .exceptOtherwise, "", by rfl⟩
def clause1660 : Clause snapshot :=
  ⟨(113, 20), "RTC24428.2025231100", 0, "",
   .irc "267A" "certain related party amounts paid or accrued in hybrid transactions or with hybrid entities" .shall, "", by rfl⟩
def clause1661 : Clause snapshot :=
  ⟨(113, 21), "RTC24429.199761189", 0, "",
   .irc "276" "certain indirect contributions to political parties" .exceptOtherwise, "", by rfl⟩
def clause1662 : Clause snapshot :=
  ⟨(114, 3), "RTC24437.199387758", 0, "",
   .irc "277" "deductions incurred by certain membership organizations in transactions with members" .exceptOtherwise, "", by rfl⟩
def clause1663 : Clause snapshot :=
  ⟨(114, 6), "RTC24440.2025231102", 0, "(a) ",
   .irc "280C(b)" "credit for qualified clinical testing expenses for certain drugs" .exceptOtherwise, "", by rfl⟩
def clause1664 : Clause snapshot :=
  ⟨(114, 6), "RTC24440.2025231102", 1, "(b) (1) ",
   .irc "280C(c)" "credit for increasing research activities" .exceptOtherwise, "", by rfl⟩
def clause1665 : Clause snapshot :=
  ⟨(114, 9), "RTC24442.5.2000862170", 0, "Section 280H of the Internal Revenue Code, relating to limitation on certain amounts paid to employee-owners by personal service corporations electing alternative taxable years, shall apply to ",
   .period ⟨true, true, .since, ⟨1989, 1, 1⟩, none⟩, ", except as otherwise provided.", by rfl⟩
def clause1666 : Clause snapshot :=
  ⟨(114, 13), "RTC24449.200248812", 0, "(a) ",
   .irc "291" "special rules relating to corporate preference items" .exceptOtherwise, "", by rfl⟩
def clause1667 : Clause snapshot :=
  ⟨(114, 20), "RTC24455.201376190", 2, "(2) The ratio of the five-year average net written premiums to the five-year average total income of all insurers in the commonly controlled group is equal to or less than 0.10 (or, for ",
   .period ⟨true, true, .since, ⟨2008, 1, 1⟩, none⟩, ", 0.15).", by rfl⟩
def clause1668 : Clause snapshot :=
  ⟨(114, 21), "RTC24456.199111782", 0, "",
   .irc "306(f)" "source of gain" .shallNot, "", by rfl⟩
def clause1669 : Clause snapshot :=
  ⟨(114, 22), "RTC24457.2025231104", 0, "",
   .irc "312(k)(3)(B)(ii)" "special rule for real estate investment trusts" .shallNot, "", by rfl⟩
def clause1670 : Clause snapshot :=
  ⟨(115, 0), "RTC24459.2025231105", 0, "(a) ",
   .irc "382(n)" "special rule for certain ownership changes" .shallNot, "", by rfl⟩
def clause1671 : Clause snapshot :=
  ⟨(115, 0), "RTC24459.2025231105", 1, "(b) ",
   .irc "382(d)(3)" "application to carryforward of disallowed interest" .shallNot, "", by rfl⟩
def clause1672 : Clause snapshot :=
  ⟨(115, 4), "RTC24471.5.2025231108", 0, "",
   .irc "381(c)(20)" "carryforward of disallowed business interest" .shallNot, "", by rfl⟩
def clause1673 : Clause snapshot :=
  ⟨(115, 5), "RTC24472.200154339", 0, "The amendments to Section 382 of the Internal Revenue Code made by Section 13226 of the Revenue Reconciliation Act of 1993 (P.L. 103-66), relating to modifications of discharge of indebtedness provisions, shall apply to discharges occurring on or after January 1, 1996, in ",
   .period ⟨true, true, .since, ⟨1996, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1674 : Clause snapshot :=
  ⟨(115, 10), "RTC24611.2000862173", 0, "(a) Section 404(k) of the Internal Revenue Code, relating to dividends paid deduction, shall apply to ",
   .period ⟨true, true, .since, ⟨1995, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1675 : Clause snapshot :=
  ⟨(115, 10), "RTC24611.2000862173", 1, "(b) For ",
   .period ⟨true, true, .since, ⟨1998, 1, 1⟩, none⟩, ", Section 404(a)(9) of the Internal Revenue Code, relating to certain contributions to employee ownership plans, is modified to provide that Section 404(a)(9) of the Internal Revenue Code shall not apply to an “S corporation.”", by rfl⟩
def clause1676 : Clause snapshot :=
  ⟨(115, 12), "RTC24631.2000862174", 1, "(2) For ",
   .period ⟨true, true, .since, ⟨2000, 1, 1⟩, none⟩, " (other than the first taxable year beginning on or after that date), income shall be\n\t\t\t\t\t\tcomputed on the basis of the taxpayer’s taxable year.", by rfl⟩
def clause1677 : Clause snapshot :=
  ⟨(115, 12), "RTC24631.2000862174", 2, "(3) As provided in paragraph (1) of subdivision (f) of Section 23151, paragraph (1) of subdivision (f) of Section 23181, and paragraph (1) of subdivision (c) of Section 23183, for the first ",
   .period ⟨false, true, .since, ⟨2000, 1, 1⟩, none⟩, ", income shall be computed on the basis of both the preceding income year and the current taxable year.", by rfl⟩
def clause1678 : Clause snapshot :=
  ⟨(115, 12), "RTC24631.2000862174", 13, "may (in accordance with the regulations prescribed under paragraph (3)) elect to compute its income for purposes of this part on the basis of such annual period. ",
   .window "This paragraph" .yearsEndingAfter ⟨1954, 12, 31⟩, "", by rfl⟩
def clause1679 : Clause snapshot :=
  ⟨(115, 15), "RTC24633.5.2000862177", 1, "(b) With respect to any beneficiary, partner, or shareholder which\n\t\t\t\t\t\tis required to include the items from more than one taxable year of the trust, partnership, or corporation in any one taxable year, any income in excess of expenses for the short taxable year resulting from the change described in subdivision (a) or subdivision (a) of Section 17551.5 shall be taken into account ratably in each of the first four ",
   .period ⟨true, true, .after, ⟨1986, 12, 31⟩, none⟩, ", unless the beneficiary, partner, or shareholder elects to include all that income in the beneficiary’s, partner’s, or shareholder’s taxable year with or within which the trust’s, partnership’s, or corporation’s short taxable year ends.", by rfl⟩
def clause1680 : Clause snapshot :=
  ⟨(115, 15), "RTC24633.5.2000862177", 3, "(d) For ",
   .period ⟨true, true, .since, ⟨1987, 1, 1⟩, none⟩, ", each of the following shall\n\t\t\t\t\t\tapply:", by rfl⟩
def clause1681 : Clause snapshot :=
  ⟨(115, 18), "RTC24637.2000862180", 0, "For ",
   .period ⟨true, true, .since, ⟨1987, 1, 1⟩, none⟩, ", Section 444 of the Internal Revenue Code, relating to election of taxable year other than required taxable year, shall be applicable, except that Section 444(c)(1), relating to effect of election, shall not apply.", by rfl⟩
def clause1682 : Clause snapshot :=
  ⟨(115, 20), "RTC24652.20193929", 0, "(a) ",
   .irc "447" "method of accounting for corporations engaged in farming" .exceptOtherwise, "", by rfl⟩
def clause1683 : Clause snapshot :=
  ⟨(115, 20), "RTC24652.20193929", 1, "(b) (1) For ",
   .period ⟨true, true, .since, ⟨2019, 1, 1⟩, none⟩, ", the amendments made by Section 13102(a) of the Tax Cuts and Jobs Act (Public Law 115-97) to Section 447 of\n\t\t\t\t\t\tthe Internal Revenue Code, relating to method of accounting for corporations engaged in farming, shall apply, except as otherwise provided.", by rfl⟩
def clause1684 : Clause snapshot :=
  ⟨(115, 20), "RTC24652.20193929", 4, "(C) Notwithstanding subparagraph (B), a taxpayer may elect to apply the provisions of this subdivision to ",
   .period ⟨true, true, .since, ⟨2018, 1, 1⟩, (some (", and ", ⟨2019, 1, 1⟩))⟩, ".", by rfl⟩
def clause1685 : Clause snapshot :=
  ⟨(115, 21), "RTC24652.5.199832289", 0, "(a) (1) ",
   .irc "447(i)(3)" "reduction in account if farming business contracts" .shallNot, "", by rfl⟩
def clause1686 : Clause snapshot :=
  ⟨(115, 21), "RTC24652.5.199832289", 1, "(2) ",
   .irc "447(i)(4)" "income inclusions" .shallNot, "", by rfl⟩
def clause1687 : Clause snapshot :=
  ⟨(115, 22), "RTC24652.6.20193930", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2019, 1, 1⟩, none⟩, ", amendments made by Section 13102(e)(2) of the Tax Cuts and Jobs Act (Public Law 115-97), relating to preservation of suspense account rules with respect to any existing suspense accounts, shall apply to any suspense account existing as of the effective date of the act adding this subdivision that was not otherwise precluded by Section 24652.5.", by rfl⟩
def clause1688 : Clause snapshot :=
  ⟨(115, 23), "RTC24654.20193931", 0, "(a) ",
   .irc "448" "limitation on use of cash method of accounting" .exceptOtherwise, "", by rfl⟩
def clause1689 : Clause snapshot :=
  ⟨(115, 23), "RTC24654.20193931", 1, "(b) For purposes of applying Section 448 of the Internal Revenue Code, Sections 801(d)(2), 801(d)(3), and 801(d)(5) of the Tax Reform Act of 1986 (Public Law 99-514), as modified by Section 1008(a) of\n\t\t\t\t\t\tPublic Law 100-647, shall apply to each ",
   .period ⟨false, true, .since, ⟨1987, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1690 : Clause snapshot :=
  ⟨(115, 23), "RTC24654.20193931", 2, "(c) (1) For ",
   .period ⟨true, true, .since, ⟨2019, 1, 1⟩, none⟩, ", the amendments made by Section 13102(a) of the Tax Cuts and Jobs Act (Public Law 115-97) to Section 448 of the Internal Revenue Code, relating to limitation on use of cash method of accounting, shall apply, except as otherwise provided.", by rfl⟩
def clause1691 : Clause snapshot :=
  ⟨(115, 23), "RTC24654.20193931", 5, "(C) Notwithstanding subparagraph (B), a taxpayer may elect to apply the provisions of this subdivision to ",
   .period ⟨true, true, .since, ⟨2018, 1, 1⟩, (some (", and ", ⟨2019, 1, 1⟩))⟩, ".", by rfl⟩
def clause1692 : Clause snapshot :=
  ⟨(116, 0), "RTC24661.1994124366", 0, "",
   .irc "451" "the general rule for taxable year of inclusion" .exceptOtherwise, "", by rfl⟩
def clause1693 : Clause snapshot :=
  ⟨(116, 1), "RTC24661.3.20023554", 1, "(2) In order to provide farmers with the same tax treatment for all payments in years beginning before January 1, 2002, with respect to production flexibility contract payments as provided under federal law as modified by Public Law 105-277, this subdivision shall apply to ",
   .period ⟨true, false, .after, ⟨1995, 12, 31⟩, none⟩, ".", by rfl⟩
def clause1694 : Clause snapshot :=
  ⟨(116, 4), "RTC24661.6.2025231112", 0, "",
   .irc "451(k)" "special rule for sales or dispositions to implement Federal Energy Regulatory Commission or state electric restructuring policy" .shallNot, "", by rfl⟩
def clause1695 : Clause snapshot :=
  ⟨(116, 5), "RTC24667.200280719", 1, "(2) Sections 811(c)(4), 811(c)(6), and 811(c)(7) of Public Law 99-514, as modified by Section 1008(f) of Public Law 100-647, shall apply to each ",
   .period ⟨false, true, .since, ⟨1988, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1696 : Clause snapshot :=
  ⟨(116, 5), "RTC24667.200280719", 2, "(3) Section 812 of Public Law 99-514, relating to the disallowance of use of the installment method for certain obligations, as modified by Section 1008(g) of Public Law 100-647, shall apply to each ",
   .period ⟨false, true, .since, ⟨1988, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1697 : Clause snapshot :=
  ⟨(116, 5), "RTC24667.200280719", 4, "(c) In the case of any taxpayer who made sales under a revolving credit plan and was on the installment method under former Section 24667 or 24668 for the taxpayer’s last ",
   .period ⟨false, true, .before, ⟨1988, 1, 1⟩, none⟩, ", the provisions of this section shall be treated as a change in method of accounting for the first taxable year beginning after\n\t\t\t\t\t\tDecember 31, 1987, and all of the following shall apply:", by rfl⟩
def clause1698 : Clause snapshot :=
  ⟨(116, 5), "RTC24667.200280719", 8, "(d) The repeal of Section 453C of the Internal Revenue Code by Section 10202(a) of Public Law 100-203, relating to repeal of the proportionate disallowance of the installment method, shall apply to dispositions on or after January 1, 1990, in ",
   .period ⟨true, true, .since, ⟨1990, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1699 : Clause snapshot :=
  ⟨(116, 5), "RTC24667.200280719", 11, "(A) Section 10202 shall apply to dispositions in ",
   .period ⟨true, true, .since, ⟨1990, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1700 : Clause snapshot :=
  ⟨(116, 5), "RTC24667.200280719", 12, "(B) Section 10204 shall apply to costs incurred in ",
   .period ⟨true, true, .since, ⟨1990, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1701 : Clause snapshot :=
  ⟨(116, 5), "RTC24667.200280719", 14, "(i) Fifty percent in the first ",
   .period ⟨false, true, .since, ⟨1990, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1702 : Clause snapshot :=
  ⟨(116, 5), "RTC24667.200280719", 15, "(ii) Fifty percent in the second ",
   .period ⟨false, true, .since, ⟨1990, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1703 : Clause snapshot :=
  ⟨(116, 5), "RTC24667.200280719", 16, "(f) (1) The amendments to Section 453A of the Internal Revenue Code made by Section 2004 of Public Law 100-647, relating to special rules for nondealers, shall apply to each ",
   .period ⟨false, true, .since, ⟨1990, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1704 : Clause snapshot :=
  ⟨(116, 10), "RTC24673.2.2025231114", 0, "(a) ",
   .irc "460" "special rules for long-term contracts" .exceptOtherwise, "", by rfl⟩
def clause1705 : Clause snapshot :=
  ⟨(116, 10), "RTC24673.2.2025231114", 1, "(b) (1) Section 804(d) of Public Law 99-514, relating to the effective date of modifications in the method of accounting for long-term contracts, shall apply to ",
   .period ⟨true, true, .since, ⟨1987, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1706 : Clause snapshot :=
  ⟨(116, 10), "RTC24673.2.2025231114", 2, "(2) In the case of a contract entered into after February 28, 1986, during a ",
   .period ⟨false, true, .before, ⟨1987, 1, 1⟩, none⟩, ", an adjustment to income shall be made upon completion of the contract, if necessary, to correct any underreporting or overreporting\n\t\t\t\t\t\tof income, for purposes of this part, resulting from differences between state and federal law for the taxable year in which the contract began.", by rfl⟩
def clause1707 : Clause snapshot :=
  ⟨(116, 10), "RTC24673.2.2025231114", 3, "(c) (1) The amendments to Section 460 of the Internal Revenue Code made by Section 10203 of Public Law 100-203, relating to a reduction in the percentage of items taken into account under the completed contract method, shall apply to each ",
   .period ⟨false, true, .since, ⟨1990, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1708 : Clause snapshot :=
  ⟨(116, 10), "RTC24673.2.2025231114", 4, "(2) In the case of a contract entered into after October 13, 1987, during a ",
   .period ⟨false, true, .before, ⟨1990, 1, 1⟩, none⟩, ", an adjustment to income shall be made upon completion of the contract, if necessary, to correct any underreporting or overreporting of income, for purposes of this part, resulting from differences between\n\t\t\t\t\t\tstate and federal law for each taxable year beginning prior to January 1, 1990.", by rfl⟩
def clause1709 : Clause snapshot :=
  ⟨(116, 10), "RTC24673.2.2025231114", 5, "(d) (1) The amendments to Section 460 of the Internal Revenue Code made by Section 5041 of Public Law 100-647, relating to a reduction in the percentage of items taken into account under the completed contract method, shall apply to each ",
   .period ⟨false, true, .since, ⟨1990, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1710 : Clause snapshot :=
  ⟨(116, 10), "RTC24673.2.2025231114", 6, "(2) In the case of a contract entered into after June 20, 1988, during a ",
   .period ⟨false, true, .before, ⟨1990, 1, 1⟩, none⟩, ", an adjustment to income shall be made upon completion of the contract, if necessary, to correct any underreporting or overreporting of income, for purposes of this part, resulting from differences between state and federal law for each taxable year beginning prior to\n\t\t\t\t\t\tJanuary 1, 1990.", by rfl⟩
def clause1711 : Clause snapshot :=
  ⟨(116, 10), "RTC24673.2.2025231114", 7, "(e) (1) The amendments to Section 460 of the Internal Revenue Code made by Section 7621 of Public Law 101-239, relating to the repeal of the completed contract method of accounting for\n\t\t\t\t\t\tlong-term contracts, shall apply to each ",
   .period ⟨false, true, .since, ⟨1990, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1712 : Clause snapshot :=
  ⟨(116, 10), "RTC24673.2.2025231114", 14, "(C) Notwithstanding subparagraph (B), a taxpayer may elect to apply the provisions of this subdivision, where otherwise allowed, to contracts entered into on or after January 1, 2018, in ",
   .period ⟨true, false, .after, ⟨2018, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1713 : Clause snapshot :=
  ⟨(116, 14), "RTC24676.5.2000862187", 39, "(6) ",
   .window "The amendments to this section made by the 1979–80 Regular Session of the Legislature" .yearsFrom ⟨1979, 10, 1⟩, "", by rfl⟩
def clause1714 : Clause snapshot :=
  ⟨(116, 16), "RTC24678.2000862189", 1, "(b) This section shall apply to ",
   .period ⟨true, false, .after, ⟨1961, 6, 23⟩, none⟩, ", but only with respect to amounts received or accrued after that date as a result of awards or settlements made after that date.", by rfl⟩
def clause1715 : Clause snapshot :=
  ⟨(116, 18), "RTC24681.199387768", 0, "",
   .irc "461" "the general rule for taxable year of deduction" .exceptOtherwise, "", by rfl⟩
def clause1716 : Clause snapshot :=
  ⟨(116, 19), "RTC24682.199387769", 0, "",
   .irc "464" "limitations on deductions for certain farming expenses" .exceptOtherwise, "", by rfl⟩
def clause1717 : Clause snapshot :=
  ⟨(116, 20), "RTC24685.2000862190", 4, "(A) Shall be reduced by the balance in the suspense account, under former Section 24685 as of the close of the last ",
   .period ⟨false, true, .before, ⟨1990, 1, 1⟩, none⟩, ", and", by rfl⟩
def clause1718 : Clause snapshot :=
  ⟨(116, 21), "RTC24685.5.20023556", 0, "(a) ",
   .window "The amendment made by Section 7001(a) of the Internal Revenue Service Restructuring and Reform Act of 1998 (Public Law 105-206) to Section 404(a)(11) of the Internal Revenue Code, regarding determinations relating to deferred compensation," .yearsFrom ⟨2002, 1, 1⟩, "", by rfl⟩
def clause1719 : Clause snapshot :=
  ⟨(116, 21), "RTC24685.5.20023556", 4, "(3) The net amount of the adjustments required to be taken into account by the taxpayer under Chapter 13 (commencing with Section 24631) shall be taken into account ratably over the three taxable year period beginning with that taxpayer’s first ",
   .period ⟨false, true, .since, ⟨2002, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1720 : Clause snapshot :=
  ⟨(116, 22), "RTC24688.199387770", 0, "",
   .irc "467" "certain payments for the use of property or services" .exceptOtherwise, "", by rfl⟩
def clause1721 : Clause snapshot :=
  ⟨(116, 23), "RTC24689.199387771", 0, "",
   .irc "468" "special rules for mining and solid waste reclamation and closing costs" .exceptOtherwise, "", by rfl⟩
def clause1722 : Clause snapshot :=
  ⟨(117, 1), "RTC24691.19881178", 0, "",
   .irc "465" "limitations of deductions to the amount at risk" .shall, "", by rfl⟩
def clause1723 : Clause snapshot :=
  ⟨(117, 2), "RTC24692.201915927", 0, "(a) ",
   .irc "469" "passive activity losses and credits limited" .exceptOtherwise, "", by rfl⟩
def clause1724 : Clause snapshot :=
  ⟨(117, 2), "RTC24692.201915927", 1, "(b) ",
   .irc "469(c)(7)" "special rules for taxpayers in real property business" .shallNot, "", by rfl⟩
def clause1725 : Clause snapshot :=
  ⟨(117, 2), "RTC24692.201915927", 13, "(2) The amendments made to this subdivision by the act adding this paragraph shall apply to each ",
   .period ⟨false, true, .since, ⟨2020, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1726 : Clause snapshot :=
  ⟨(117, 2), "RTC24692.201915927", 15, "(g) For each ",
   .period ⟨false, true, .since, ⟨1987, 1, 1⟩, none⟩, ", Section 10212 of Public Law 100-203, relating to treatment of publicly traded partnerships under Section 469 of the Internal Revenue Code, shall apply, except as otherwise provided.", by rfl⟩
def clause1727 : Clause snapshot :=
  ⟨(117, 2), "RTC24692.201915927", 16, "(h) The amendments to Section 469(k) of the Internal Revenue Code made by Section 2004 of Public Law 100-647, relating to separate application of section in case of publicly\n\t\t\t\t\t\ttraded partnerships, shall apply to each ",
   .period ⟨false, true, .since, ⟨1990, 1, 1⟩, none⟩, ", except as otherwise provided.", by rfl⟩
def clause1728 : Clause snapshot :=
  ⟨(117, 3), "RTC24693.199387773", 0, "(a) ",
   .irc "468B" "special rules for designated settlement funds" .exceptOtherwise, "", by rfl⟩
def clause1729 : Clause snapshot :=
  ⟨(117, 4), "RTC24694.200569171", 0, "",
   .irc "470" "limitation on deductions allocable to property used by governments or other tax-exempt entities" .exceptOtherwise, "", by rfl⟩
def clause1730 : Clause snapshot :=
  ⟨(117, 5), "RTC24701.20193933", 0, "(a) ",
   .irc "471" "the general rule for inventories" .exceptOtherwise, "", by rfl⟩
def clause1731 : Clause snapshot :=
  ⟨(117, 5), "RTC24701.20193933", 1, "(b) (1) For ",
   .period ⟨true, true, .since, ⟨2019, 1, 1⟩, none⟩, ", amendments made by Section 13102(c) of the Tax Cuts and Jobs Act (Public Law 115-97) to Section 471 of the Internal Revenue Code,\n\t\t\t\t\t\trelating to the general rule for inventories, shall apply, except as otherwise provided.", by rfl⟩
def clause1732 : Clause snapshot :=
  ⟨(117, 5), "RTC24701.20193933", 4, "(C) Notwithstanding subparagraph (B), a taxpayer may elect to apply the provisions of this subdivision to ",
   .period ⟨true, true, .since, ⟨2018, 1, 1⟩, (some (", and ", ⟨2019, 1, 1⟩))⟩, ".", by rfl⟩
def clause1733 : Clause snapshot :=
  ⟨(117, 6), "RTC24708.199387775", 0, "",
   .irc "474" "simplified dollar-value LIFO method for certain small businesses" .exceptOtherwise, "", by rfl⟩
def clause1734 : Clause snapshot :=
  ⟨(117, 7), "RTC24710.20023557", 0, "(a) For each ",
   .period ⟨false, true, .since, ⟨1997, 1, 1⟩, none⟩, ", Section 475 of the Internal Revenue Code, relating to mark to market accounting method for securities dealers, shall apply, except as otherwise provided.", by rfl⟩
def clause1735 : Clause snapshot :=
  ⟨(117, 7), "RTC24710.20023557", 1, "(b) Section 13233(c)(2)(C) of the Revenue Reconciliation Act of 1993 (Public Law 103-66), relating to the effective date for changes in the mark to market accounting method for securities dealers, is modified to provide that the amount taken into account\n\t\t\t\t\t\tunder Section 481 of the Internal Revenue Code of 1986 shall be taken into account ratably over the five-taxable-year period beginning with the first ",
   .period ⟨false, true, .since, ⟨1997, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1736 : Clause snapshot :=
  ⟨(117, 7), "RTC24710.20023557", 8, "(f) (1) An election under Section 475(e) or (f) of the Internal Revenue Code made for federal purposes with respect to a ",
   .period ⟨false, true, .before, ⟨1998, 1, 1⟩, none⟩, ", shall be treated as having been made for state purposes with respect to the first taxable year beginning on or after January 1, 1998.", by rfl⟩
def clause1737 : Clause snapshot :=
  ⟨(117, 7), "RTC24710.20023557", 8, "(f) (1) An election under Section 475(e) or (f) of the Internal Revenue Code made for federal purposes with respect to a taxable year beginning before January 1, 1998, shall be treated as having been made for state purposes with respect to the first ",
   .period ⟨false, true, .since, ⟨1998, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1738 : Clause snapshot :=
  ⟨(117, 7), "RTC24710.20023557", 9, "(2) Section 1001(d)(4)(B) of the Taxpayer Relief Act of 1997\n\t\t\t\t\t\t(Public Law 105-34), relating to the effective date for election of mark to market by securities traders and traders and dealers in commodities, is modified to provide that the requirement for timely identification shall be treated as timely made for state purposes if that identification is treated as timely made for federal purposes, and the amount taken into account under Section 481 of the Internal Revenue Code of 1986 shall be taken into account ratably over the four-taxable-year period beginning with the first ",
   .period ⟨false, true, .since, ⟨1998, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1739 : Clause snapshot :=
  ⟨(117, 7), "RTC24710.20023557", 13, "(3) The taxpayer shall not be required to change its method of accounting until the first ",
   .period ⟨false, true, .since, ⟨2002, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1740 : Clause snapshot :=
  ⟨(117, 7), "RTC24710.20023557", 14, "(4) The net amount of the adjustments required to be taken into account by the taxpayer under Chapter 13 (commencing with Section 24631) shall be taken into account ratably over the three taxable year period beginning with that taxpayer’s first ",
   .period ⟨false, true, .since, ⟨2002, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1741 : Clause snapshot :=
  ⟨(117, 8), "RTC24721.2025231115", 0, "(a) ",
   .irc "481" "adjustments required by changes in method of accounting" .exceptOtherwise, "", by rfl⟩
def clause1742 : Clause snapshot :=
  ⟨(117, 8), "RTC24721.2025231115", 1, "(b) ",
   .irc "481(d)" "adjustments attributable to conversion from “S” corporation to\n\t\t\t\t\t\t“C” corporation" .shallNot, "", by rfl⟩
def clause1743 : Clause snapshot :=
  ⟨(117, 10), "RTC24726.199387777", 0, "",
   .irc "483" "interest on certain deferred payments" .exceptOtherwise, "", by rfl⟩
def clause1744 : Clause snapshot :=
  ⟨(117, 11), "RTC24831.20243438", 1, "(b) For ",
   .period ⟨true, true, .since, ⟨2024, 1, 1⟩, none⟩, ", Section 613(b)(2)(B) of the Internal Revenue Code, in the case of oil shale, shall not apply.", by rfl⟩
def clause1745 : Clause snapshot :=
  ⟨(117, 11), "RTC24831.20243438", 2, "(c) For ",
   .period ⟨true, true, .since, ⟨2024, 1, 1⟩, none⟩, ", Section 613(b)(4) of the Internal Revenue Code, relating to 10 percent, in the case of coal, shall not apply.", by rfl⟩
def clause1746 : Clause snapshot :=
  ⟨(117, 11), "RTC24831.20243438", 3, "(d) For ",
   .period ⟨true, true, .since, ⟨2024, 1, 1⟩, none⟩, ", Section 613A of the Internal Revenue Code, relating to limitations on percentage depletion in the case of oil and gas wells, shall not apply.", by rfl⟩
def clause1747 : Clause snapshot :=
  ⟨(117, 13), "RTC24871.201535938", 0, "(a) (1) ",
   .irc "852(b)(1)" "imposition of tax on regulated investment companies" .shallNot, "", by rfl⟩
def clause1748 : Clause snapshot :=
  ⟨(117, 13), "RTC24871.201535938", 5, "(D) ",
   .irc "851(i)(2)" "imposition of tax on failures" .shallNot, "", by rfl⟩
def clause1749 : Clause snapshot :=
  ⟨(117, 13), "RTC24871.201535938", 7, "(1) ",
   .irc "852(b)(2)(A)" "an exclusion for net capital gain" .doesNot, "", by rfl⟩
def clause1750 : Clause snapshot :=
  ⟨(117, 13), "RTC24871.201535938", 11, "(c) ",
   .irc "852(b)(3)(A)" "imposition of tax" .shallNot, "", by rfl⟩
def clause1751 : Clause snapshot :=
  ⟨(117, 13), "RTC24871.201535938", 14, "(3) ",
   .irc "852(b)(5)(B)" "treatment of exempt-interest dividends by shareholders" .shallNot, "", by rfl⟩
def clause1752 : Clause snapshot :=
  ⟨(117, 14), "RTC24872.200569173", 1, "(b) (1) ",
   .irc "857(b)(1)" "imposition of tax on real estate investment trusts" .shallNot, "", by rfl⟩
def clause1753 : Clause snapshot :=
  ⟨(117, 14), "RTC24872.200569173", 5, "(2) ",
   .irc "857(b)(2)(D)" "an exclusion for an amount equal to the net income from\n\t\t\t\t\t foreclosure property" .shallNot, "", by rfl⟩
def clause1754 : Clause snapshot :=
  ⟨(117, 14), "RTC24872.200569173", 6, "(3) ",
   .irc "857(b)(2)(E)" "a deduction for an amount equal to the tax imposed in the case of failure to meet certain requirements for the taxable year" .shallNot, "", by rfl⟩
def clause1755 : Clause snapshot :=
  ⟨(117, 14), "RTC24872.200569173", 7, "(4) ",
   .irc "857(b)(2)(F)" "an exclusion for an amount equal to any net income derived from prohibited transactions" .shallNot, "", by rfl⟩
def clause1756 : Clause snapshot :=
  ⟨(117, 14), "RTC24872.200569173", 8, "(d) ",
   .irc "857(b)(3)" "an alternative tax in case of capital gains" .shallNot, "", by rfl⟩
def clause1757 : Clause snapshot :=
  ⟨(117, 14), "RTC24872.200569173", 9, "(e) ",
   .irc "857(b)(4)(A)" "the imposition of tax on income from foreclosure property" .shallNot, "", by rfl⟩
def clause1758 : Clause snapshot :=
  ⟨(117, 14), "RTC24872.200569173", 10, "(f) ",
   .irc "857(b)(5)" "the imposition of tax in case of failure to meet certain requirements" .shallNot, "", by rfl⟩
def clause1759 : Clause snapshot :=
  ⟨(117, 14), "RTC24872.200569173", 11, "(g) ",
   .irc "857(b)(6)(A)" "the imposition of tax on income from prohibited transactions" .shallNot, "", by rfl⟩
def clause1760 : Clause snapshot :=
  ⟨(117, 14), "RTC24872.200569173", 14, "(j) ",
   .window "The amendments to this\n\t\t\t\t\t section by Chapter 878 of the Statutes of 1993 are clarifications of legislative intent and" .yearsFrom ⟨1987, 1, 1⟩, "", by rfl⟩
def clause1761 : Clause snapshot :=
  ⟨(117, 16), "RTC24872.6.20171764", 4, "(B) ",
   .irc "856(g)(5)(C)" "" .shallNot, "", by rfl⟩
def clause1762 : Clause snapshot :=
  ⟨(117, 16), "RTC24872.6.20171764", 5, "(3) (A) Except as provided in subparagraph (B), this subdivision shall apply to any election to be a real estate investment trust that is effective for federal purposes for ",
   .period ⟨true, true, .since, ⟨2001, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1763 : Clause snapshot :=
  ⟨(117, 16), "RTC24872.6.20171764", 6, "(B) Subparagraph (B) of paragraph (2) shall apply to ",
   .period ⟨true, true, .since, ⟨2005, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1764 : Clause snapshot :=
  ⟨(117, 17), "RTC24872.7.2000862198", 4, "(b) ",
   .window "This section" .yearsAfter ⟨1997, 8, 5⟩, "", by rfl⟩
def clause1765 : Clause snapshot :=
  ⟨(117, 17), "RTC24872.7.2000862198", 5, "(c) ",
   .window "The amendments made to this section by the act adding this subdivision" .yearsFrom ⟨1998, 1, 1⟩, "", by rfl⟩
def clause1766 : Clause snapshot :=
  ⟨(117, 18), "RTC24873.199269826", 0, "",
   .irc "860F(a)" "the 100 percent tax on prohibited transactions" .shallNot, "", by rfl⟩
def clause1767 : Clause snapshot :=
  ⟨(118, 0), "RTC24905.199387779", 0, "(a) ",
   .irc "988" "treatment of certain foreign currency transactions" .exceptOtherwise, "", by rfl⟩
def clause1768 : Clause snapshot :=
  ⟨(118, 0), "RTC24905.199387779", 1, "(b) ",
   .irc "988(a)(3)" "source" .shallNot, "", by rfl⟩
def clause1769 : Clause snapshot :=
  ⟨(118, 1), "RTC24905.5.2000862199", 0, "For each ",
   .period ⟨false, true, .since, ⟨1997, 1, 1⟩, none⟩, ", the amendments made to Section 988 of the Internal Revenue Code by Section 13223 of the Revenue Reconciliation Act of 1993 (P.L. 103-66), relating to mark to market accounting method for securities dealers, shall apply.", by rfl⟩
def clause1770 : Clause snapshot :=
  ⟨(118, 10), "RTC24918.2000862201", 0, "(a) ",
   .irc "1017" "discharge of indebtedness" .exceptOtherwise, " References to affiliated groups which file a consolidated return under Section 1501 of the Internal Revenue Code shall be treated as meaning members of the same unitary group which file a combined report under Article 1 (commencing with Section 25101) of Chapter 17.", by rfl⟩
def clause1771 : Clause snapshot :=
  ⟨(118, 10), "RTC24918.2000862201", 1, "(b) The amendments to Section 1017 of the Internal Revenue Code made by Section\n\t\t\t\t\t\t13150 of the Revenue and Reconciliation Act of 1993 (Public Law 103-66), relating to modifications of discharge of indebtedness provisions, shall apply to discharges occurring on or after January 1, 1996, in ",
   .period ⟨true, true, .since, ⟨1996, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1772 : Clause snapshot :=
  ⟨(118, 11), "RTC24919.1955938", 0, "Neither the basis nor the adjusted basis of any portion of real property shall, in the case of the lessor of such property, be increased or diminished on account of income derived by the lessor in respect of such property and excludable from gross income under Section 24309 (relating to improvements by lessee on lessor’s property). If an amount representing any part of the value of real property attributable to buildings erected or other improvements made by a lessee in respect of such property was included in gross income of the lessor for any ",
   .period ⟨false, true, .before, ⟨1942, 1, 1⟩, none⟩, ", the basis of each portion of such property shall be properly adjusted for the\n\t\t\t\t\t\tamount so included in gross income.", by rfl⟩
def clause1773 : Clause snapshot :=
  ⟨(118, 12), "RTC24941.199387781", 0, "",
   .irc "1031" "exchange of property held for productive use or investment" .exceptOtherwise, "", by rfl⟩
def clause1774 : Clause snapshot :=
  ⟨(118, 19), "RTC24947.199761198", 0, "(a) ",
   .irc "1033(b)" "basis of property acquired through involuntary conversion" .exceptOtherwise, "", by rfl⟩
def clause1775 : Clause snapshot :=
  ⟨(119, 2), "RTC24950.199387782", 0, "",
   .irc "1035" "certain exchanges of insurance policies" .exceptOtherwise, "", by rfl⟩
def clause1776 : Clause snapshot :=
  ⟨(119, 4), "RTC24951.199387783", 0, "",
   .irc "1036" "stock for stock of same corporation" .exceptOtherwise, "", by rfl⟩
def clause1777 : Clause snapshot :=
  ⟨(119, 5), "RTC24952.2000862207", 7, "(2) The amount of gain determined under paragraph (1) resulting from a reacquisition during any ",
   .period ⟨false, true, .after, ⟨1964, 12, 31⟩, none⟩, ", shall not exceed the amount by which the price at which the real property was sold exceeded its adjusted basis, reduced by the sum of—", by rfl⟩
def clause1778 : Clause snapshot :=
  ⟨(119, 6), "RTC24953.2013265", 3, "(d) This section shall apply to exchanges of property that occur in ",
   .period ⟨true, true, .since, ⟨2014, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1779 : Clause snapshot :=
  ⟨(119, 7), "RTC24954.1.1998322101", 0, "",
   .irc "1042(g)" "application of section to sales of stock in agricultural refiners and processors to eligible farm cooperatives" .shallNot, "", by rfl⟩
def clause1780 : Clause snapshot :=
  ⟨(119, 8), "RTC24954.2000862208", 0, "For ",
   .period ⟨true, true, .since, ⟨1995, 1, 1⟩, none⟩, ", Section 1042 of the Internal Revenue Code, relating to sales of stock to employee stock ownership plans or certain cooperatives, shall apply, except as otherwise provided.", by rfl⟩
def clause1781 : Clause snapshot :=
  ⟨(119, 9), "RTC24955.2000862209", 7, "(3) ",
   .meaning "Nonprofit organization" .means "a not-for-profit corporation organized pursuant to Division 2 (commencing with Section 5000) of Title 1 of the Corporations Code, which has as its principal purpose the ownership, development, or management of housing or community development projects for persons and families of lower income and very low income, and which has a broadly representative board, a majority of whose members are community-based and has a proven track record of community service", "", by rfl⟩
def clause1782 : Clause snapshot :=
  ⟨(119, 9), "RTC24955.2000862209", 8, "(4) ",
   .meaning "Public agency" .means "a housing authority, redevelopment agency, or any other agency of a city, county, or city and county, whether general law or chartered, which is authorized to own, develop, or manage housing or community development projects for persons and families of lower income and very low income", "", by rfl⟩
def clause1783 : Clause snapshot :=
  ⟨(119, 9), "RTC24955.2000862209", 9, "(5) ",
   .meaning "Regional or national organization" .means "a not-for-profit, charitable corporation organized on a multicounty, state, or multistate basis which has as its principal purpose the ownership, development, or management of housing or community development projects for persons and families of lower income and very low income", "", by rfl⟩
def clause1784 : Clause snapshot :=
  ⟨(119, 9), "RTC24955.2000862209", 10, "(6) ",
   .meaning "Regional or national agency" .means "a multicounty, state, or multistate agency which is authorized to own, develop, or manage housing or community development projects for persons and families of lower income and very low income", "", by rfl⟩
def clause1785 : Clause snapshot :=
  ⟨(119, 9), "RTC24955.2000862209", 11, "(7) ",
   .meaning "Profit-motivated organization or individual" .means "an individual or two or more persons organized pursuant to Division 1 (commencing with Section 100) of Title 1 of, Division 3 (commencing with Section 1200) of Title 1 of, or Division 1 (commencing with Section\n\t\t\t\t\t\t15001) of Title 2 of, the Corporations Code, which carries on as a business for profit", "", by rfl⟩
def clause1786 : Clause snapshot :=
  ⟨(119, 9), "RTC24955.2000862209", 13, "(9) ",
   .meaning "Very low income" .means "those residents having an income as defined by Section 50105 of the Health and Safety Code", "", by rfl⟩
def clause1787 : Clause snapshot :=
  ⟨(119, 9), "RTC24955.2000862209", 15, "(11) ",
   .meaning "Condominium" .means "the interest in real property defined in Section 783 of the Civil Code", "", by rfl⟩
def clause1788 : Clause snapshot :=
  ⟨(119, 15), "RTC24966.1.199387785", 0, "",
   .irc "1059A" "limitation on taxpayer’s basis or inventory cost in property imported from related persons" .exceptOtherwise, "", by rfl⟩
def clause1789 : Clause snapshot :=
  ⟨(119, 17), "RTC24966.2.199387786", 0, "",
   .irc "1060" "special allocation rules for certain asset acquisitions" .exceptOtherwise, "", by rfl⟩
def clause1790 : Clause snapshot :=
  ⟨(119, 21), "RTC24990.4.2000862211", 0, "For ",
   .period ⟨true, true, .since, ⟨1997, 1, 1⟩, none⟩, ":", by rfl⟩
def clause1791 : Clause snapshot :=
  ⟨(119, 22), "RTC24990.5.2025231118", 1, "(a) ",
   .irc "1212(a)(1)(A)" "capital loss carrybacks" .shallNot, "", by rfl⟩
def clause1792 : Clause snapshot :=
  ⟨(119, 22), "RTC24990.5.2025231118", 2, "(b) ",
   .irc "1212(a)(4)" "special rules on carrybacks" .shallNot, "", by rfl⟩
def clause1793 : Clause snapshot :=
  ⟨(120, 0), "RTC24990.7.2000862212", 0, "The provisions of Section 1248 of the Internal Revenue Code, relating to gain from certain sales or exchanges of stock in certain foreign corporations, shall not apply to transactions occurring after August 20, 1990, in ",
   .period ⟨true, true, .since, ⟨1990, 1, 1⟩, none⟩, ".", by rfl⟩
def clause1794 : Clause snapshot :=
  ⟨(120, 1), "RTC24990.8.20101484", 0, "For ",
   .period ⟨true, true, .since, ⟨2010, 1, 1⟩, none⟩, ", specific reference to Section 1223(4) to (16), inclusive, of the Internal Revenue Code in this part shall instead be treated as a reference to Section 1223(3) to (15), inclusive, of the Internal Revenue Code, respectively.", by rfl⟩
def clause1795 : Clause snapshot :=
  ⟨(120, 4), "RTC24993.20101485", 0, "(a) ",
   .irc "7872" "the treatment of loans with below market interest rates" .exceptOtherwise, "", by rfl⟩
def clause1796 : Clause snapshot :=
  ⟨(121, 5), "RTC25105.2000862215", 25, "(2) ",
   .meaning "Person" .means "an individual, a trust, an estate, a qualified employee benefit plan, a limited partnership, or a corporation", "", by rfl⟩
def clause1797 : Clause snapshot :=
  ⟨(121, 5), "RTC25105.2000862215", 26, "(3) ",
   .meaning "Voting power" .means "the power of all classes of stock entitled to vote that possess the power to elect the membership of the board of directors of the corporation", "", by rfl⟩
def clause1798 : Clause snapshot :=
  ⟨(121, 5), "RTC25105.2000862215", 27, "(4) ",
   .meaning "More than 50 percent of the voting power" .means "voting power sufficient to elect a majority of the membership of the board of directors of the\n\t\t\t\t\t\tcorporation", "", by rfl⟩
def clause1799 : Clause snapshot :=
  ⟨(121, 5), "RTC25105.2000862215", 38, "(h) ",
   .window "This section" .yearsFrom ⟨1995, 1, 1⟩, "", by rfl⟩
def g1600 := [clause1600, clause1601, clause1602, clause1603, clause1604, clause1605, clause1606, clause1607, clause1608, clause1609, clause1610, clause1611, clause1612, clause1613, clause1614, clause1615, clause1616, clause1617, clause1618, clause1619, clause1620, clause1621, clause1622, clause1623, clause1624, clause1625, clause1626, clause1627, clause1628, clause1629, clause1630, clause1631, clause1632, clause1633, clause1634, clause1635, clause1636, clause1637, clause1638, clause1639, clause1640, clause1641, clause1642, clause1643, clause1644, clause1645, clause1646, clause1647, clause1648, clause1649, clause1650, clause1651, clause1652, clause1653, clause1654, clause1655, clause1656, clause1657, clause1658, clause1659, clause1660, clause1661, clause1662, clause1663, clause1664, clause1665, clause1666, clause1667, clause1668, clause1669, clause1670, clause1671, clause1672, clause1673, clause1674, clause1675, clause1676, clause1677, clause1678, clause1679, clause1680, clause1681, clause1682, clause1683, clause1684, clause1685, clause1686, clause1687, clause1688, clause1689, clause1690, clause1691, clause1692, clause1693, clause1694, clause1695, clause1696, clause1697, clause1698, clause1699, clause1700, clause1701, clause1702, clause1703, clause1704, clause1705, clause1706, clause1707, clause1708, clause1709, clause1710, clause1711, clause1712, clause1713, clause1714, clause1715, clause1716, clause1717, clause1718, clause1719, clause1720, clause1721, clause1722, clause1723, clause1724, clause1725, clause1726, clause1727, clause1728, clause1729, clause1730, clause1731, clause1732, clause1733, clause1734, clause1735, clause1736, clause1737, clause1738, clause1739, clause1740, clause1741, clause1742, clause1743, clause1744, clause1745, clause1746, clause1747, clause1748, clause1749, clause1750, clause1751, clause1752, clause1753, clause1754, clause1755, clause1756, clause1757, clause1758, clause1759, clause1760, clause1761, clause1762, clause1763, clause1764, clause1765, clause1766, clause1767, clause1768, clause1769, clause1770, clause1771, clause1772, clause1773, clause1774, clause1775, clause1776, clause1777, clause1778, clause1779, clause1780, clause1781, clause1782, clause1783, clause1784, clause1785, clause1786, clause1787, clause1788, clause1789, clause1790, clause1791, clause1792, clause1793, clause1794, clause1795, clause1796, clause1797, clause1798, clause1799]
end California.Statute
