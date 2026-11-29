import California.Snapshot
import California.Reading

namespace California.Statute
open Code
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def clause200 : Clause snapshot :=
  ⟨(33, 1), "RTC17052.1.202567179", 0, "(a) (1) For each ",
   .period ⟨false, true, .since, ⟨2019, 1, 1⟩, none⟩, ", there shall be allowed against the “net tax,” as defined by Section 17039, a young child tax credit to a qualified taxpayer, in an amount as determined under paragraph (2).", by rfl⟩
def clause201 : Clause snapshot :=
  ⟨(33, 1), "RTC17052.1.202567179", 5, "(ii) (I) For each ",
   .period ⟨false, true, .since, ⟨2022, 1, 1⟩, (some (", and ", ⟨2023, 1, 1⟩))⟩, ", the twenty dollars ($20) in clause (i) shall be recomputed annually\n\t\t\t\t  in the same manner as the recomputation of income tax brackets under subdivision (h) of Section 17041, except that the resulting products shall be rounded off to the nearest cent.", by rfl⟩
def clause202 : Clause snapshot :=
  ⟨(33, 1), "RTC17052.1.202567179", 16, "(2) For each ",
   .period ⟨false, true, .since, ⟨2022, 1, 1⟩, none⟩, ", the amounts specified under clauses (ii) and (iii) of subparagraph (B) shall be recomputed annually in the same manner as the recomputation of income tax brackets under subdivision (h) of Section 17041.", by rfl⟩
def clause203 : Clause snapshot :=
  ⟨(33, 1), "RTC17052.1.202567179", 29, "(i) The amendments made to this section by the act adding this subdivision shall apply for ",
   .period ⟨true, true, .since, ⟨2022, 1, 1⟩, none⟩, ", except as provided in subparagraph (C) of paragraph (2) of subdivision (a).", by rfl⟩
def clause204 : Clause snapshot :=
  ⟨(33, 2), "RTC17052.10.2025177", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2021, 1, 1⟩, (some (", and ", ⟨2026, 1, 1⟩))⟩, ", there shall be allowed to a qualified taxpayer a credit against the “net tax,” as defined in Section 17039, in an amount equal to the qualified amount.", by rfl⟩
def clause205 : Clause snapshot :=
  ⟨(33, 2), "RTC17052.10.2025177", 6, "(B) ",
   .meaning "Qualified taxpayer" .excludes "a business entity that is disregarded for federal tax purposes, as described in Section 23038, or its partners or members", "", by rfl⟩
def clause206 : Clause snapshot :=
  ⟨(33, 2), "RTC17052.10.2025177", 11, "(d) Notwithstanding subdivision (a), a qualified taxpayer that is a partner, shareholder, or member of an electing qualified entity that makes the election under Section 19900 for their ",
   .period ⟨false, true, .since, ⟨2025, 1, 1⟩, (some (", and ", ⟨2026, 1, 1⟩))⟩, ", and files its return on a fiscal year basis pursuant to Section 18566, shall be allowed the credit pursuant to this section in the qualified taxpayer’s taxable year beginning on or after January 1, 2026, and before January 1, 2027.", by rfl⟩
def clause207 : Clause snapshot :=
  ⟨(33, 2), "RTC17052.10.2025177", 11, "(d) Notwithstanding subdivision (a), a qualified taxpayer that is a partner, shareholder, or member of an electing qualified entity that makes the election under Section 19900 for their taxable year beginning on or after January 1, 2025, and before January 1, 2026, and files its return on a fiscal year basis pursuant to Section 18566, shall be allowed the credit pursuant to this section in the qualified taxpayer’s ",
   .period ⟨false, true, .since, ⟨2026, 1, 1⟩, (some (", and ", ⟨2027, 1, 1⟩))⟩, ".", by rfl⟩
def clause208 : Clause snapshot :=
  ⟨(33, 2), "RTC17052.10.2025177", 18, "(2) This subdivision shall apply for ",
   .period ⟨true, true, .since, ⟨2022, 1, 1⟩, (some (", and ", ⟨2027, 1, 1⟩))⟩, ".", by rfl⟩
def clause209 : Clause snapshot :=
  ⟨(33, 2), "RTC17052.10.2025177", 23, "(i) The amendments made to this section by Chapter 3 of the Statutes of 2022 shall apply for ",
   .period ⟨true, true, .since, ⟨2021, 1, 1⟩, (some (", and ", ⟨2027, 1, 1⟩))⟩, ".", by rfl⟩
def clause210 : Clause snapshot :=
  ⟨(33, 2), "RTC17052.10.2025177", 24, "(j) The amendments made to this section by the act adding this subdivision shall apply for ",
   .period ⟨true, true, .since, ⟨2026, 1, 1⟩, (some (", and ", ⟨2027, 1, 1⟩))⟩, ".", by rfl⟩
def clause211 : Clause snapshot :=
  ⟨(33, 2), "RTC17052.10.2025177", 25, "(k) ",
   .window "This section" .ends ⟨2027, 12, 1⟩, "", by rfl⟩
def clause212 : Clause snapshot :=
  ⟨(33, 3), "RTC17052.11.2025178", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2026, 1, 1⟩, (some (", and ", ⟨2031, 1, 1⟩))⟩, ", there shall be allowed to a qualified taxpayer a credit against the “net tax,” as defined in Section 17039, in an amount equal to the qualified amount.", by rfl⟩
def clause213 : Clause snapshot :=
  ⟨(33, 3), "RTC17052.11.2025178", 7, "(B) ",
   .meaning "Qualified taxpayer" .excludes "a business entity that is disregarded for federal tax purposes, as described in Section 23038, or its partners or members", "", by rfl⟩
def clause214 : Clause snapshot :=
  ⟨(33, 3), "RTC17052.11.2025178", 12, "(d) Notwithstanding subdivision (a), a qualified taxpayer that is a partner, shareholder, or member of an electing qualified entity that makes the election under\n\t\t\t\t\t\tSection 19910 for their ",
   .period ⟨false, true, .since, ⟨2030, 1, 1⟩, (some (", and ", ⟨2031, 1, 1⟩))⟩, ", and files its return on a fiscal year basis pursuant to Section 18566, shall be allowed the credit pursuant to this section in the qualified taxpayer’s taxable year beginning on or after January 1, 2031, and before January 1, 2032.", by rfl⟩
def clause215 : Clause snapshot :=
  ⟨(33, 3), "RTC17052.11.2025178", 12, "(d) Notwithstanding subdivision (a), a qualified taxpayer that is a partner, shareholder, or member of an electing qualified entity that makes the election under\n\t\t\t\t\t\tSection 19910 for their taxable year beginning on or after January 1, 2030, and before January 1, 2031, and files its return on a fiscal year basis pursuant to Section 18566, shall be allowed the credit pursuant to this section in the qualified taxpayer’s ",
   .period ⟨false, true, .since, ⟨2031, 1, 1⟩, (some (", and ", ⟨2032, 1, 1⟩))⟩, ".", by rfl⟩
def clause216 : Clause snapshot :=
  ⟨(33, 3), "RTC17052.11.2025178", 23, "(i) ",
   .window "This section" .ends ⟨2032, 12, 1⟩, "", by rfl⟩
def clause217 : Clause snapshot :=
  ⟨(33, 4), "RTC17052.12.20252313", 0, "For each ",
   .period ⟨false, true, .since, ⟨1987, 1, 1⟩, none⟩, ", there shall be allowed as a credit against the “net tax,” as defined in Section 17039, for the taxable year an amount determined in accordance with Section 41 of the Internal Revenue Code, relating to credit for increasing research activities, except as follows:", by rfl⟩
def clause218 : Clause snapshot :=
  ⟨(33, 4), "RTC17052.12.20252313", 1, "(a) For each ",
   .period ⟨false, true, .before, ⟨1997, 1, 1⟩, none⟩, ", the reference to “20 percent” in Section 41(a)(1) of the Internal\n\t\t\t\t\t\tRevenue Code is modified to read “8 percent.”", by rfl⟩
def clause219 : Clause snapshot :=
  ⟨(33, 4), "RTC17052.12.20252313", 2, "(b) (1) For each ",
   .period ⟨false, true, .since, ⟨1997, 1, 1⟩, (some (", and ", ⟨1999, 1, 1⟩))⟩, ", the reference to “20 percent” in Section 41(a)(1) of the Internal Revenue Code is modified to read “11 percent.”", by rfl⟩
def clause220 : Clause snapshot :=
  ⟨(33, 4), "RTC17052.12.20252313", 3, "(2) For each ",
   .period ⟨false, true, .since, ⟨1999, 1, 1⟩, (some (", and ", ⟨2000, 1, 1⟩))⟩, ", the reference to “20 percent” in Section 41(a)(1) of the Internal Revenue Code is modified to read “12 percent.”", by rfl⟩
def clause221 : Clause snapshot :=
  ⟨(33, 4), "RTC17052.12.20252313", 4, "(3) For each ",
   .period ⟨false, true, .since, ⟨2000, 1, 1⟩, none⟩, ", the reference to “20 percent” in Section 41(a)(1) of the Internal Revenue Code is modified to read “15 percent.”", by rfl⟩
def clause222 : Clause snapshot :=
  ⟨(33, 4), "RTC17052.12.20252313", 5, "(c) ",
   .irc "41(a)(2)" "" .shallNot, "", by rfl⟩
def clause223 : Clause snapshot :=
  ⟨(33, 4), "RTC17052.12.20252313", 9, "(2) For each ",
   .period ⟨false, true, .since, ⟨1998, 1, 1⟩, none⟩, ", the reference to “Section 501(a)” in Section 41(b)(3)(C)(ii)(I) of the Internal Revenue Code, relating to qualified research consortium, is modified to read “this part or Part 11 (commencing with Section 23001).”", by rfl⟩
def clause224 : Clause snapshot :=
  ⟨(33, 4), "RTC17052.12.20252313", 10, "(g) (1) (A) For each ",
   .period ⟨false, true, .since, ⟨2000, 1, 1⟩, (some (", and ", ⟨2025, 1, 1⟩))⟩, ", the election of alternative incremental credit under Section 41(c)(4) of the Internal Revenue Code, as applicable for state purposes, shall apply as that section was in effect on January 1, 2015, and as modified as follows:", by rfl⟩
def clause225 : Clause snapshot :=
  ⟨(33, 4), "RTC17052.12.20252313", 14, "(B) Section 41(c)(4)(B) shall not apply and in lieu thereof an election under Section 41(c)(4)(A) of the Internal Revenue Code may be made for any taxable year of the taxpayer beginning on or after January 1, 1998, and before January 1, 2025. That election shall apply to the taxable year for which made and all succeeding ",
   .period ⟨true, true, .before, ⟨2025, 1, 1⟩, none⟩, ", unless revoked with the consent of the Franchise Tax Board.", by rfl⟩
def clause226 : Clause snapshot :=
  ⟨(33, 4), "RTC17052.12.20252313", 15, "(2) (A) For ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", Section 41(c)(4) of the Internal Revenue Code, relating to election of alternative simplified credit, shall apply, and is modified as follows:", by rfl⟩
def clause227 : Clause snapshot :=
  ⟨(33, 5), "RTC17052.2.20243417", 0, "(a) (1) For each ",
   .period ⟨false, true, .since, ⟨2022, 1, 1⟩, none⟩, ", there shall be allowed against the “net tax,” as defined by Section 17039, a foster youth tax credit to a qualified taxpayer, in an amount as determined under paragraph (2).", by rfl⟩
def clause228 : Clause snapshot :=
  ⟨(33, 5), "RTC17052.2.20243417", 2, "(B) For ",
   .period ⟨true, true, .since, ⟨2022, 1, 1⟩, none⟩, ", the amount in subparagraph (A) shall be recomputed annually in the same manner as the recomputation of income tax brackets\n\t\t\t\t  under subdivision (h) of Section 17041.", by rfl⟩
def clause229 : Clause snapshot :=
  ⟨(33, 5), "RTC17052.2.20243417", 4, "(ii) (I) For ",
   .period ⟨true, true, .since, ⟨2022, 1, 1⟩, (some (", and ", ⟨2023, 1, 1⟩))⟩, ", the twenty dollars ($20) in clause (i) shall be recomputed in the same manner as the recomputation of income tax brackets under subdivision (h) of Section 17041, except that for purposes of this clause, subparagraph (B) of paragraph (2) of subdivision (h) of Section 17041 shall be modified by substituting “nearest cent” for “nearest one dollar ($1).”", by rfl⟩
def clause230 : Clause snapshot :=
  ⟨(33, 5), "RTC17052.2.20243417", 6, "(III) The Franchise Tax Board shall calculate a graduated reduction amount in such a manner that, for a qualified taxpayer with earned income of one dollar ($1) or more in excess of the maximum earned income that results in a credit amount greater than zero dollars ($0) pursuant to Section 17052, the amount of the credit under this section is equal to zero. For ",
   .period ⟨true, true, .since, ⟨2024, 1, 1⟩, none⟩, ", the graduated reduction amount calculated pursuant to this\n\t\t\t\t  subclause shall be substituted for the twenty dollars ($20) in clause (i).", by rfl⟩
def clause231 : Clause snapshot :=
  ⟨(33, 6), "RTC17052.20262362", 0, "(a) (1) For each ",
   .period ⟨false, true, .since, ⟨2015, 1, 1⟩, none⟩, ", there shall be allowed against the “net tax,” as defined by Section 17039, an earned income tax credit in an amount equal to an amount determined in accordance with Section 32 of the Internal Revenue Code, relating to earned income, as applicable for federal income tax purposes for the taxable year, except as otherwise provided in this section.", by rfl⟩
def clause232 : Clause snapshot :=
  ⟨(33, 6), "RTC17052.20262362", 2, "(B) Unless otherwise specified in the annual Budget Act, the earned income tax credit adjustment factor for a ",
   .period ⟨false, true, .since, ⟨2015, 1, 1⟩, none⟩, ", shall be 0 percent.", by rfl⟩
def clause233 : Clause snapshot :=
  ⟨(33, 6), "RTC17052.20262362", 8, "(B) ",
   .irc "32(b)(2)(B)" "joint returns" .shallNot, "", by rfl⟩
def clause234 : Clause snapshot :=
  ⟨(33, 6), "RTC17052.20262362", 10, "(2) For each ",
   .period ⟨false, true, .since, ⟨2018, 1, 1⟩, none⟩, ", Section 32(c)(1)(A)(ii)(II) of the Internal Revenue Code is modified by deleting “25 but not attained age 65” and inserting in lieu thereof the following: “18.”", by rfl⟩
def clause235 : Clause snapshot :=
  ⟨(33, 6), "RTC17052.20262362", 14, "(4) For ",
   .period ⟨true, true, .since, ⟨2017, 1, 1⟩, none⟩, ", paragraph (3) shall not apply and in lieu thereof Section 32(c)(2)(A) of the Internal Revenue Code is modified as follows:", by rfl⟩
def clause236 : Clause snapshot :=
  ⟨(33, 6), "RTC17052.20262362", 16, "(B) ",
   .irc "32(c)(2)(A)(ii)" "" .shall, "", by rfl⟩
def clause237 : Clause snapshot :=
  ⟨(33, 6), "RTC17052.20262362", 19, "(e) (1) In lieu of Section 32(j) of the Internal Revenue Code, relating to inflation adjustments, for ",
   .period ⟨true, true, .since, ⟨2016, 1, 1⟩, none⟩, ", the amounts specified in paragraph (2) of subdivision (b) and in subdivision (d) shall be recomputed annually in the same manner as the recomputation of income tax brackets under subdivision (h) of Section 17041.", by rfl⟩
def clause238 : Clause snapshot :=
  ⟨(33, 6), "RTC17052.20262362", 20, "(2) For each ",
   .period ⟨false, true, .since, ⟨2018, 1, 1⟩, (some (", and ", ⟨2019, 1, 1⟩))⟩, ", when recomputing the amounts referenced\n\t\t\t\t\t\tin paragraph (1), the percentage change in the California Consumer Price Index shall be deemed to be the greater of 3.1 percent or the percentage change in the California Consumer Price Index as calculated under subdivision (h) of Section 17041 for that taxable year.", by rfl⟩
def clause239 : Clause snapshot :=
  ⟨(33, 6), "RTC17052.20262362", 21, "(3) For each ",
   .period ⟨false, true, .since, ⟨2019, 1, 1⟩, (some (", and ", ⟨2020, 1, 1⟩))⟩, ", when recomputing the amounts referenced in paragraph (1), the percentage change in the California Consumer Price Index shall be deemed to be the greater of 3.5 percent or the percentage change in the California Consumer Price Index as calculated under subdivision (h) of Section 17041 for that taxable year.", by rfl⟩
def clause240 : Clause snapshot :=
  ⟨(33, 6), "RTC17052.20262362", 41, "(l) ",
   .window "The amendments made to this section by Chapter 722 of the Statutes of 2016" .yearsFrom ⟨2016, 1, 1⟩, "", by rfl⟩
def clause241 : Clause snapshot :=
  ⟨(33, 6), "RTC17052.20262362", 42, "(m) (1) For each ",
   .period ⟨false, true, .since, ⟨2017, 1, 1⟩, (some (", and ", ⟨2018, 1, 1⟩))⟩, ", if the amount of credit computed pursuant to subdivisions (a) and (b) is less than or equal to one hundred dollars ($100) multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with no qualifying children, or less than or equal to two hundred fifty dollars ($250) multiplied by the ratio of the earned income tax credit\n\t\t\t\t\t\tadjustment factor for that taxable year divided by 0.85 for an eligible individual with one or more qualifying children, and the earned income amount is greater than or equal to the corresponding amount in the table set forth in paragraph (2) below, then in lieu of the table prescribed in paragraph (1) of subdivision (b), the credit percentage and the phaseout percentage shall be determined as follows:", by rfl⟩
def clause242 : Clause snapshot :=
  ⟨(33, 6), "RTC17052.20262362", 44, "(2) For each ",
   .period ⟨false, true, .since, ⟨2017, 1, 1⟩, (some (", and ", ⟨2018, 1, 1⟩))⟩, ", if the amount of credit computed pursuant to subdivisions (a) and (b) is less than or equal to one hundred dollars ($100) multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with no\n\t\t\t\t\t\tqualifying children, or less than or equal to two hundred fifty dollars ($250) multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with one or more qualifying children, then in lieu of the table prescribed in subparagraph (A) of paragraph (2) of subdivision (b), the earned income amount and the phaseout amount shall be determined as follows:", by rfl⟩
def clause243 : Clause snapshot :=
  ⟨(33, 6), "RTC17052.20262362", 46, "(n) (1) For each ",
   .period ⟨false, true, .since, ⟨2018, 1, 1⟩, (some (", and ", ⟨2019, 1, 1⟩))⟩, ", if the amount of credit computed pursuant to subdivisions (a) and (b) is less than or equal to one hundred three dollars ($103) multiplied by the ratio of the earned income tax credit adjustment factor for that\n\t\t\t\t\t\ttaxable year divided by 0.85 for an eligible individual with no qualifying children, or less than or equal to two hundred fifty-eight dollars ($258) multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with one or more qualifying children, and the earned income amount is greater than or equal to the corresponding amount in the table set forth in paragraph (2) below, then in lieu of the table prescribed in paragraph (1) of subdivision (b), the credit percentage and the phaseout percentage shall be determined as follows:", by rfl⟩
def clause244 : Clause snapshot :=
  ⟨(33, 6), "RTC17052.20262362", 48, "(2) For each ",
   .period ⟨false, true, .since, ⟨2018, 1, 1⟩, (some (", and ", ⟨2019, 1, 1⟩))⟩, ", if the amount of credit computed pursuant to\n\t\t\t\t\t\tsubdivisions (a) and (b) is less than or equal to one hundred three dollars ($103) multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with no qualifying children, or less than or equal to two hundred fifty-eight dollars ($258) multiplied by the ratio of the earned income tax credit adjustment\n\t\t\t\t\t\tfactor for that taxable year divided by 0.85 for an eligible individual with one or more qualifying children, then in lieu of the table prescribed in subparagraph (A) of paragraph (2) of subdivision (b), the earned income amount and the phaseout amount shall be determined as follows:", by rfl⟩
def clause245 : Clause snapshot :=
  ⟨(33, 6), "RTC17052.20262362", 50, "(o) (1) For each ",
   .period ⟨false, true, .since, ⟨2019, 1, 1⟩, none⟩, ", if the amount of credit computed pursuant to subdivisions (a) and (b) is less than or equal to two hundred dollars ($200) multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with no qualifying children, or less than or equal to five hundred five dollars ($505) multiplied by the ratio of\n\t\t\t\t\t\tthe earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with one or more qualifying children, and the earned income amount is greater than or equal to the corresponding amount in the table set forth in paragraph (2) below, then in lieu of the table prescribed in paragraph (1) of subdivision (b), the credit percentage and the phaseout percentage shall be determined as follows:", by rfl⟩
def clause246 : Clause snapshot :=
  ⟨(33, 6), "RTC17052.20262362", 52, "(2) For each ",
   .period ⟨false, true, .since, ⟨2019, 1, 1⟩, none⟩, ", if the amount of credit computed pursuant to subdivisions (a) and (b) is less than or equal to two hundred dollars ($200) multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with no qualifying children, or less\n\t\t\t\t\t\tthan or equal to five hundred five dollars ($505) multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with one or more qualifying children, then in lieu of the table prescribed in subparagraph (A) of paragraph (2) of subdivision (b), the earned income amount and the phaseout amount shall be determined as follows:", by rfl⟩
def clause247 : Clause snapshot :=
  ⟨(33, 6), "RTC17052.20262362", 54, "(3) For ",
   .period ⟨true, true, .since, ⟨2020, 1, 1⟩, none⟩, ", and until and including the taxable year in which the minimum wage, as defined in paragraph (1) of subdivision (b) of Section 1182.12 of the Labor Code, is set at fifteen dollars ($15) per hour, both of the following shall occur:", by rfl⟩
def clause248 : Clause snapshot :=
  ⟨(33, 6), "RTC17052.20262362", 59, "(p) For each ",
   .period ⟨false, true, .since, ⟨2020, 1, 1⟩, none⟩, ", Section 32(m) of the Internal Revenue Code, relating to identification numbers, is modified as follows:", by rfl⟩
def clause249 : Clause snapshot :=
  ⟨(33, 7), "RTC17052.25.19983229", 0, "(a) For each ",
   .period ⟨false, true, .since, ⟨1994, 1, 1⟩, none⟩, ", there shall be allowed as a credit against the “net tax,” as defined in Section 17039, an amount equal to 50 percent of the costs paid or incurred by a taxpayer for the adoption of any minor child who is a citizen or legal resident of the United States and was in the custody of a public agency of either this state or a political subdivision of this state. The credit shall not exceed two thousand five hundred dollars ($2,500) per minor child.", by rfl⟩
def clause250 : Clause snapshot :=
  ⟨(33, 8), "RTC17052.6.20252312", 0, "(a) (1) For each ",
   .period ⟨false, true, .since, ⟨2000, 1, 1⟩, none⟩, ", there shall be allowed as a credit against the “net tax,” as defined in Section 17039, an amount determined in accordance with Section 21 of the Internal Revenue Code, relating to expense for household and dependent care services necessary for gainful employment, as applicable for federal income tax purposes for the taxable year, except as otherwise provided in this section.", by rfl⟩
def clause251 : Clause snapshot :=
  ⟨(33, 8), "RTC17052.6.20252312", 3, "(1) For ",
   .period ⟨true, true, .before, ⟨2003, 1, 1⟩, none⟩, ":", by rfl⟩
def clause252 : Clause snapshot :=
  ⟨(33, 8), "RTC17052.6.20252312", 5, "(2) For ",
   .period ⟨true, true, .since, ⟨2003, 1, 1⟩, none⟩, ":", by rfl⟩
def clause253 : Clause snapshot :=
  ⟨(33, 9), "RTC17053.12.19969549", 0, "(a) In the case of a taxpayer who transports any agricultural product donated in accordance with Chapter 5 (commencing with Section 58501) of Part 1 of Division 21 of the Food and Agricultural Code, for ",
   .period ⟨true, true, .since, ⟨1996, 1, 1⟩, none⟩, ", there shall be allowed as a credit against the “net tax” (as defined by Section 17039), an amount equal to 50 percent of the transportation costs paid or incurred by the taxpayer in connection with the transportation of that donated agricultural product.", by rfl⟩
def clause254 : Clause snapshot :=
  ⟨(33, 11), "RTC17053.40.20262589", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2026, 1, 1⟩, (some (", and ", ⟨2036, 1, 1⟩))⟩, ", there shall be allowed to qualified taxpayer, a credit against the “net tax,” as defined in Section 17039, in an amount equal to 20 percent of the qualified expenditures paid or incurred by the qualified taxpayer during the taxable year, not to exceed twenty million dollars ($20,000,000) per qualified taxpayer per taxable year.", by rfl⟩
def clause255 : Clause snapshot :=
  ⟨(33, 11), "RTC17053.40.20262589", 4, "(3) ",
   .meaning "Qualified expenditures" .means "costs paid or incurred for planning, design, engineering, permitting, construction, and equipment directly related to the eligible transmission project or qualified wages paid or incurred to employees of a qualified taxpayer that perform services directly related to the eligible transmission project", "", by rfl⟩
def clause256 : Clause snapshot :=
  ⟨(33, 11), "RTC17053.40.20262589", 6, "(5) ",
   .meaning "Qualified wages" .means "wages subject to withholding under Division 6 (commencing with Section 13000) of the Unemployment Insurance Code", "", by rfl⟩
def clause257 : Clause snapshot :=
  ⟨(33, 11), "RTC17053.40.20262589", 13, "(i) ",
   .window "This section" .ends ⟨2036, 12, 1⟩, "", by rfl⟩
def clause258 : Clause snapshot :=
  ⟨(33, 12), "RTC17053.42.199695411", 0, "(a) For each ",
   .period ⟨false, true, .since, ⟨1996, 1, 1⟩, none⟩, ", there shall be allowed as a credit against the “net tax,” as defined in Section 17039, the amount paid or incurred for eligible access expenditures. The credit shall be allowed in accordance with Section 44 of the Internal Revenue Code, relating to expenditures to provide access to disabled individuals, except that the credit amount specified in subdivision (b) shall be substituted for the credit amount specified in Section 44(a) of the Internal Revenue Code.", by rfl⟩
def clause259 : Clause snapshot :=
  ⟨(33, 13), "RTC17053.5.20252265", 2, "(i) For ",
   .period ⟨true, true, .before, ⟨2026, 1, 1⟩, none⟩, ", one hundred twenty dollars ($120).", by rfl⟩
def clause260 : Clause snapshot :=
  ⟨(33, 13), "RTC17053.5.20252265", 3, "(ii) Except as otherwise provided in subdivision (k), for ",
   .period ⟨true, true, .since, ⟨2026, 1, 1⟩, none⟩, ":", by rfl⟩
def clause261 : Clause snapshot :=
  ⟨(33, 13), "RTC17053.5.20252265", 7, "(i) For ",
   .period ⟨true, true, .before, ⟨2026, 1, 1⟩, none⟩, ", sixty dollars ($60).", by rfl⟩
def clause262 : Clause snapshot :=
  ⟨(33, 13), "RTC17053.5.20252265", 8, "(ii) Except as otherwise provided in subdivision (k), for ",
   .period ⟨true, true, .since, ⟨2026, 1, 1⟩, none⟩, ":", by rfl⟩
def clause263 : Clause snapshot :=
  ⟨(33, 13), "RTC17053.5.20252265", 26, "(i) This section shall become operative on January 1, 1998, and applies to any ",
   .period ⟨false, true, .since, ⟨1998, 1, 1⟩, none⟩, ".", by rfl⟩
def clause264 : Clause snapshot :=
  ⟨(33, 13), "RTC17053.5.20252265", 27, "(j) For each ",
   .period ⟨false, true, .since, ⟨1999, 1, 1⟩, none⟩, ", the Franchise Tax Board shall recompute the adjusted gross income amounts set forth in subdivision (a).\n\t\t\t\t  The computation shall be made as follows:", by rfl⟩
def clause265 : Clause snapshot :=
  ⟨(33, 13), "RTC17053.5.20252265", 32, "(k) (1) Unless otherwise specified annually in any bill providing for appropriations related to the Budget Act, for ",
   .period ⟨true, true, .since, ⟨2026, 1, 1⟩, none⟩, ", the amount of credit under clause (ii) of subparagraph (A) of, and clause (ii) of subparagraph (B) of, paragraph (1) of subdivision (a) shall be zero dollars ($0).", by rfl⟩
def clause266 : Clause snapshot :=
  ⟨(33, 15), "RTC17053.64.20225614", 0, "(a) (1) For each ",
   .period ⟨false, true, .since, ⟨2023, 1, 1⟩, (some (", and ", ⟨2028, 1, 1⟩))⟩, ", there shall be allowed a credit against the “net tax,” as defined in Section 17039, to a qualified taxpayer equal to 25 percent of the total amount of the qualified taxpayer’s qualified expenditures in the taxable year, subject to paragraph (2).", by rfl⟩
def clause267 : Clause snapshot :=
  ⟨(33, 15), "RTC17053.64.20225614", 7, "(2) ",
   .meaning "Minimum wage" .means "the wage established pursuant to Chapter 1 (commencing with Section 1171) of Part 4 of Division 2 of the Labor Code", "", by rfl⟩
def clause268 : Clause snapshot :=
  ⟨(33, 17), "RTC17053.71.20227372", 0, "(a) (1) For each ",
   .period ⟨false, true, .since, ⟨2021, 1, 1⟩, (some (", and ", ⟨2022, 1, 1⟩))⟩, ", there shall be allowed a small business hiring credit against the “net tax,” as defined in Section 17039, to a qualified small business employer that receives a tentative credit reservation under Section 6902.10, in an amount calculated pursuant to paragraph (2).", by rfl⟩
def clause269 : Clause snapshot :=
  ⟨(33, 17), "RTC17053.71.20227372", 10, "(2) (A) ",
   .meaning "Qualified employee" .means "an employee who is paid qualified wages by a qualified small business employer", "", by rfl⟩
def clause270 : Clause snapshot :=
  ⟨(33, 17), "RTC17053.71.20227372", 19, "(4) ",
   .meaning "Qualified wages" .means "wages subject to withholding under Division 6 (commencing with Section 13000) of the Unemployment Insurance Code", "", by rfl⟩
def clause271 : Clause snapshot :=
  ⟨(33, 17), "RTC17053.71.20227372", 20, "(5) ",
   .meaning "Time base" .means "the fraction of full-time employment that the qualified employee is employed", "", by rfl⟩
def clause272 : Clause snapshot :=
  ⟨(33, 17), "RTC17053.71.20227372", 37, "(k) The amendments made to this section by Chapter 55 of the Statutes of 2022 shall apply for ",
   .period ⟨true, true, .since, ⟨2021, 1, 1⟩, (some (", and ", ⟨2022, 1, 1⟩))⟩, ".", by rfl⟩
def clause273 : Clause snapshot :=
  ⟨(33, 17), "RTC17053.71.20227372", 38, "(l) ",
   .window "This section" .ends ⟨2026, 12, 1⟩, "", by rfl⟩
def clause274 : Clause snapshot :=
  ⟨(33, 18), "RTC17053.73.2023553", 0, "(a) (1) For each ",
   .period ⟨false, true, .since, ⟨2014, 1, 1⟩, (some (", and ", ⟨2026, 1, 1⟩))⟩, ", there shall be allowed to a qualified taxpayer that hires a qualified full-time employee and pays or incurs qualified wages attributable to work performed by the qualified full-time employee in a designated census tract or economic development area, and that receives a tentative credit reservation for that qualified full-time employee, a credit against the “net tax,” as defined in Section 17039, in an amount calculated under this section.", by rfl⟩
def clause275 : Clause snapshot :=
  ⟨(33, 18), "RTC17053.73.2023553", 1, "(2) For each ",
   .period ⟨false, true, .since, ⟨2023, 1, 1⟩, (some (", and ", ⟨2026, 1, 1⟩))⟩, ", the designated census tract or economic development area requirements shall not apply to a qualified taxpayer\n\t\t\t\t  described in clause (ii), (iii), (iv), or (v) of subparagraph (A) of paragraph (14) of subdivision (b).", by rfl⟩
def clause276 : Clause snapshot :=
  ⟨(33, 18), "RTC17053.73.2023553", 11, "(4) ",
   .meaning "Base year" .means "the 2013 taxable year, except in the case of a qualified taxpayer who first hires a qualified full-time employee in a taxable year beginning on or after January 1, 2015, the base year means the taxable year immediately preceding the taxable year in which a qualified full-time employee was first hired by the qualified taxpayer", "", by rfl⟩
def clause277 : Clause snapshot :=
  ⟨(33, 18), "RTC17053.73.2023553", 11, "(4) “Base year” means the 2013 taxable year, except in the case of a qualified taxpayer who first hires a qualified full-time employee in a ",
   .period ⟨false, true, .since, ⟨2015, 1, 1⟩, none⟩, ", the base year means the taxable year immediately preceding the taxable year in which a qualified full-time employee was first hired by the qualified taxpayer.", by rfl⟩
def clause278 : Clause snapshot :=
  ⟨(33, 18), "RTC17053.73.2023553", 12, "(5) ",
   .meaning "Acquired" .includes "any gift, inheritance, transfer incident to divorce, or any other transfer, whether or not for consideration", "", by rfl⟩
def clause279 : Clause snapshot :=
  ⟨(33, 18), "RTC17053.73.2023553", 20, "(9) ",
   .meaning "Electric airplane manufacturing" .means "manufacturing of electric airplanes that would be classified under Code 3364 of the North American Industry Classification System (NAICS) published by the United States Office of Management and Budget, 2022 edition", "", by rfl⟩
def clause280 : Clause snapshot :=
  ⟨(33, 18), "RTC17053.73.2023553", 21, "(10) ",
   .meaning "Lithium production" .means "lithium mining and manufacturing described in Codes 212390 or 325180 of the North American Industry Classification System (NAICS) published by the United States Office of Management and Budget, 2022 edition", "", by rfl⟩
def clause281 : Clause snapshot :=
  ⟨(33, 18), "RTC17053.73.2023553", 22, "(11) ",
   .meaning "Manufacturing of lithium batteries" .means "the manufacturing described in Code 335910 of the North American Industry Classification System (NAICS) published by the United States Office of Management and Budget, 2022 edition", "", by rfl⟩
def clause282 : Clause snapshot :=
  ⟨(33, 18), "RTC17053.73.2023553", 23, "(12) ",
   .meaning "Minimum wage" .means "the wage established pursuant to Chapter 1 (commencing with Section 1171) of Part 4 of Division 2 of the Labor Code", "", by rfl⟩
def clause283 : Clause snapshot :=
  ⟨(33, 18), "RTC17053.73.2023553", 55, "(ia) ",
   .meaning "Sexually oriented business" .means "a nightclub, bar, restaurant, or similar commercial enterprise that provides for an audience of two or more individuals live nude entertainment or live nude performances where the nudity is a function of everyday business operations and where nudity is a planned and intentional part of the entertainment or performance", "", by rfl⟩
def clause284 : Clause snapshot :=
  ⟨(33, 18), "RTC17053.73.2023553", 56, "(ib) ",
   .meaning "Nude" .means "clothed in a manner that leaves uncovered or visible, through less than fully opaque clothing, any portion of the genitals or, in the case of a female, any portion of the breasts below the top of the areola of the breasts", "", by rfl⟩
def clause285 : Clause snapshot :=
  ⟨(33, 18), "RTC17053.73.2023553", 62, "(ia) ",
   .meaning "Designated pilot area" .means "an area designated as a designated pilot area by the Governor’s Office of Business and Economic Development", "", by rfl⟩
def clause286 : Clause snapshot :=
  ⟨(33, 18), "RTC17053.73.2023553", 70, "(16) ",
   .meaning "Seasonal employment" .means "employment by a qualified taxpayer that has regular and predictable substantial reductions in trade or business operations", "", by rfl⟩
def clause287 : Clause snapshot :=
  ⟨(33, 18), "RTC17053.73.2023553", 71, "(17) ",
   .meaning "Semiconductor manufacturing or semiconductor research and development" .means "manufacturing described in Code 3344 of the North American\n\t\t\t\t  Industry Classification System (NAICS) published by the United States Office of Management and Budget, 2022 edition", "", by rfl⟩
def clause288 : Clause snapshot :=
  ⟨(33, 18), "RTC17053.73.2023553", 72, "(18) (A) ",
   .meaning "Small business" .means "a trade or business that has aggregate gross receipts, less returns and allowances reportable to this state, of less than two million dollars ($2,000,000) during the previous taxable year", "", by rfl⟩
def clause289 : Clause snapshot :=
  ⟨(33, 18), "RTC17053.73.2023553", 77, "(I) ",
   .meaning "Sexually oriented business" .means "a nightclub, bar, restaurant, or similar commercial enterprise that provides for an audience of two or more individuals live nude entertainment or live nude performances where the nudity is a function of everyday business operations and where nudity is a planned and intentional part of the entertainment or performance", "", by rfl⟩
def clause290 : Clause snapshot :=
  ⟨(33, 18), "RTC17053.73.2023553", 78, "(II) ",
   .meaning "Nude" .means "clothed in a manner that leaves uncovered or visible, through less than fully opaque clothing, any\n\t\t\t\t  portion of the genitals or, in the case of a female, any portion of the breasts below the top of the areola of the breasts", "", by rfl⟩
def clause291 : Clause snapshot :=
  ⟨(33, 18), "RTC17053.73.2023553", 92, "(B) For ",
   .period ⟨true, true, .since, ⟨2023, 1, 1⟩, (some (", and ", ⟨2024, 1, 1⟩))⟩, ", to be eligible for the credit allowed by this section, a qualified taxpayer described in clause (ii), (iii), (iv), or (v) of subparagraph (A) of paragraph (14) of subdivision (b) shall, upon hiring a qualified full-time employee, request a tentative credit reservation from the Franchise Tax Board on or before the last day of the month following the close of the taxable year for which the credit is claimed, in the form and manner prescribed by the Franchise Tax Board.", by rfl⟩
def clause292 : Clause snapshot :=
  ⟨(33, 18), "RTC17053.73.2023553", 103, "(4) Notwithstanding Section 19542, provide as a searchable database on its internet website, for each ",
   .period ⟨false, true, .since, ⟨2014, 1, 1⟩, (some (", and ", ⟨2026, 1, 1⟩))⟩, ", the employer names, amounts of tax credit claimed, and number of new jobs created for each taxable year pursuant to this section and Section 23626.", by rfl⟩
def clause293 : Clause snapshot :=
  ⟨(33, 18), "RTC17053.73.2023553", 130, "(n) (1) ",
   .window "This section" .ends ⟨2029, 12, 1⟩, "", by rfl⟩
def clause294 : Clause snapshot :=
  ⟨(33, 18), "RTC17053.73.2023553", 131, "(2) Notwithstanding paragraph (1) of subdivision (a), this section shall continue to be operative for ",
   .period ⟨true, true, .since, ⟨2026, 1, 1⟩, none⟩, ", but only with respect to qualified full-time employees who commenced employment with a qualified taxpayer in a designated census tract or economic development area in a\n\t\t\t\t  taxable year beginning before January 1, 2026.", by rfl⟩
def clause295 : Clause snapshot :=
  ⟨(33, 18), "RTC17053.73.2023553", 131, "(2) Notwithstanding paragraph (1) of subdivision (a), this section shall continue to be operative for taxable years beginning on or after January 1, 2026, but only with respect to qualified full-time employees who commenced employment with a qualified taxpayer in a designated census tract or economic development area in a\n\t\t\t\t  ",
   .period ⟨false, true, .before, ⟨2026, 1, 1⟩, none⟩, ".", by rfl⟩
def clause296 : Clause snapshot :=
  ⟨(33, 18), "RTC17053.73.2023553", 136, "(p) ",
   .window "The amendments made to this section by the act adding this subdivision" .operativeYearsFrom ⟨2023, 1, 1⟩, "", by rfl⟩
def clause297 : Clause snapshot :=
  ⟨(33, 19), "RTC17053.75.20227373", 0, "(a) For ",
   .period ⟨true, true, .since, ⟨2024, 1, 1⟩, none⟩, ", and except as provided in subdivision (b), there shall be allowed to a qualified taxpayer a credit against the “net tax,” as defined in Section 17039, in an amount equal to the greater of the following:", by rfl⟩
def clause298 : Clause snapshot :=
  ⟨(33, 19), "RTC17053.75.20227373", 11, "(2) ",
   .meaning "Dues" .means "the amount paid or incurred during the taxable year by a taxpayer for dues or dues equivalents paid to a bona fide\n\t\t\t\t\t\tlabor organization", "", by rfl⟩
def clause299 : Clause snapshot :=
  ⟨(33, 20), "RTC17053.80.2023131208", 0, "(a) (1) For each ",
   .period ⟨false, true, .since, ⟨2022, 1, 1⟩, (some (", and ", ⟨2027, 1, 1⟩))⟩, ", there shall be allowed to a qualified taxpayer that employs an eligible individual a credit against the “net tax,” as defined in Section 17039, an amount as determined pursuant to paragraph (2), not to exceed thirty thousand dollars ($30,000) per taxpayer per taxable year.", by rfl⟩
def clause300 : Clause snapshot :=
  ⟨(33, 20), "RTC17053.80.2023131208", 18, "(7) ",
   .meaning "Minimum wage" .means "the wage established pursuant to Chapter 1 (commencing with Section 1171) of Part 4 of Division 2 of the Labor Code", "", by rfl⟩
def clause301 : Clause snapshot :=
  ⟨(33, 20), "RTC17053.80.2023131208", 19, "(8) ",
   .meaning "Qualified taxpayer" .means "an eligible employer that pays wages subject to withholding under Division 6 (commencing with Section 13000) of the Unemployment\n\t\t\t\t  Insurance Code to an eligible individual", "", by rfl⟩
def clause302 : Clause snapshot :=
  ⟨(33, 21), "RTC17053.82.20225615", 0, "(a) For each ",
   .period ⟨false, true, .since, ⟨2023, 1, 1⟩, (some (", and ", ⟨2028, 1, 1⟩))⟩, ", there shall be allowed a credit against the “net tax,” as defined in Section 17039, to a qualified taxpayer in an amount equal to ten thousand dollars ($10,000).", by rfl⟩
def clause303 : Clause snapshot :=
  ⟨(33, 21), "RTC17053.82.20225615", 6, "(g) ",
   .window "This section" .ends ⟨2028, 12, 1⟩, "", by rfl⟩
def clause304 : Clause snapshot :=
  ⟨(33, 22), "RTC17053.85.20128412", 0, "(a) (1) For ",
   .period ⟨true, true, .since, ⟨2011, 1, 1⟩, none⟩, ", there shall be allowed to a qualified taxpayer a credit against the “net tax,” as defined in Section 17039, in an amount equal to the applicable percentage, as specified in paragraph (4), of the qualified expenditures for the production of a qualified motion picture in California.", by rfl⟩
def clause305 : Clause snapshot :=
  ⟨(33, 22), "RTC17053.85.20128412", 7, "(1) ",
   .meaning "Ancillary product" .means "any article for sale to the public that contains a portion of, or any element of, the qualified motion picture", "", by rfl⟩
def clause306 : Clause snapshot :=
  ⟨(33, 22), "RTC17053.85.20128412", 9, "(3) ",
   .meaning "Clip use" .means "a use of any portion of a motion picture, other than the\n\t\t\t\t\t qualified motion picture, used in the qualified motion picture", "", by rfl⟩
def clause307 : Clause snapshot :=
  ⟨(33, 22), "RTC17053.85.20128412", 10, "(4) ",
   .meaning "Credit certificate" .means "the certificate issued by the California Film Commission pursuant to subparagraph (C) of paragraph (2) of subdivision (g)", "", by rfl⟩
def clause308 : Clause snapshot :=
  ⟨(33, 22), "RTC17053.85.20128412", 16, "(6) ",
   .meaning "Independent film" .means "a motion picture with a minimum budget of one million dollars ($1,000,000) and a maximum budget of ten million dollars ($10,000,000) that is produced by a company that is not publicly traded and publicly traded companies do not own, directly or indirectly, more than 25 percent of the producing company", "", by rfl⟩
def clause309 : Clause snapshot :=
  ⟨(33, 22), "RTC17053.85.20128412", 17, "(7) ",
   .meaning "Licensing" .means "any grant of rights to distribute the qualified motion picture, in whole or in part", "", by rfl⟩
def clause310 : Clause snapshot :=
  ⟨(33, 22), "RTC17053.85.20128412", 18, "(8) ",
   .meaning "New use" .means "any use of a motion\n\t\t\t\t\t picture in a medium other than the medium for which it was initially created", "", by rfl⟩
def clause311 : Clause snapshot :=
  ⟨(33, 22), "RTC17053.85.20128412", 19, "(9) (A) ",
   .meaning "Postproduction" .means "the final activities in a qualified motion picture’s production, including editing, foley recording, automatic dialogue replacement, sound editing, scoring and music editing, beginning and end credits, negative cutting, negative processing and duplication, the addition of sound and visual effects, soundmixing, film-to-tape transfers, encoding, and color correction", "", by rfl⟩
def clause312 : Clause snapshot :=
  ⟨(33, 22), "RTC17053.85.20128412", 20, "(B) ",
   .meaning "Postproduction" .excludes "the manufacture or shipping of release prints", "", by rfl⟩
def clause313 : Clause snapshot :=
  ⟨(33, 22), "RTC17053.85.20128412", 21, "(10) ",
   .meaning "Preproduction" .means "the process of preparation for actual physical production which begins after a qualified motion picture has received a firm agreement of financial commitment, or is greenlit, with, for example, the establishment of a\n\t\t\t\t\t dedicated production office, the hiring of key crew members, and includes, but is not limited to, activities that include location scouting and execution of contracts with vendors of equipment and stage space", "", by rfl⟩
def clause314 : Clause snapshot :=
  ⟨(33, 22), "RTC17053.85.20128412", 22, "(11) ",
   .meaning "Principal photography" .means "the phase of production during which the motion picture is actually shot, as distinguished from preproduction and postproduction", "", by rfl⟩
def clause315 : Clause snapshot :=
  ⟨(33, 22), "RTC17053.85.20128412", 23, "(12) ",
   .meaning "Production period" .means "the period beginning with preproduction and ending upon completion of postproduction", "", by rfl⟩
def clause316 : Clause snapshot :=
  ⟨(33, 22), "RTC17053.85.20128412", 24, "(13) ",
   .meaning "Qualified entity" .means "a personal service corporation as defined in Section 269A(b)(1) of the Internal Revenue Code, a payroll services corporation, or any entity receiving qualified wages with respect to services performed by a qualified individual", "", by rfl⟩
def clause317 : Clause snapshot :=
  ⟨(33, 22), "RTC17053.85.20128412", 25, "(14) (A) ",
   .meaning "Qualified individual" .means "any individual who performs services during the production period in an activity related to the production of a qualified motion picture", "", by rfl⟩
def clause318 : Clause snapshot :=
  ⟨(33, 22), "RTC17053.85.20128412", 42, "(16) ",
   .meaning "Qualified expenditures" .means "amounts paid or incurred to purchase or lease tangible personal property used within this state in the production of a qualified motion picture and payments, including qualified wages, for services performed within this state in the production of a qualified motion picture", "", by rfl⟩
def clause319 : Clause snapshot :=
  ⟨(33, 22), "RTC17053.85.20128412", 43, "(17) (A) ",
   .meaning "Qualified taxpayer" .means "a taxpayer who has paid or incurred qualified expenditures and has been issued a credit certificate by the California Film Commission pursuant to subdivision (g)", "", by rfl⟩
def clause320 : Clause snapshot :=
  ⟨(33, 22), "RTC17053.85.20128412", 55, "(19) ",
   .meaning "Residual compensation" .means "supplemental compensation paid at the time that a motion picture is exhibited through new use,\n\t\t\t\t\t reuse, clip use, or in secondary markets, as distinguished from payments made during production", "", by rfl⟩
def clause321 : Clause snapshot :=
  ⟨(33, 22), "RTC17053.85.20128412", 56, "(20) ",
   .meaning "Reuse" .means "any use of a qualified motion picture in the same medium for which it was created, following the initial use in that medium", "", by rfl⟩
def clause322 : Clause snapshot :=
  ⟨(33, 22), "RTC17053.85.20128412", 57, "(21) ",
   .meaning "Secondary markets" .means "media in which a qualified motion picture is exhibited following the initial media in which it is exhibited", "", by rfl⟩
def clause323 : Clause snapshot :=
  ⟨(33, 22), "RTC17053.85.20128412", 58, "(22) ",
   .meaning "Television series that relocated to California" .means "a television series, without regard to episode length or initial media exhibition, that filmed all of its prior season or seasons outside of California and for which the taxpayer certifies that the credit provided pursuant to this section is the primary reason for relocating to California", "", by rfl⟩
def clause324 : Clause snapshot :=
  ⟨(33, 23), "RTC17053.87.20232784", 0, "(a) For the ",
   .period ⟨true, true, .since, ⟨2017, 1, 1⟩, (some (", and ", ⟨2028, 1, 1⟩))⟩, ", there shall be allowed as a credit against the “net tax,” as defined in Section 17039, an amount equal to 50 percent of the amount contributed by the taxpayer for the taxable year to the College Access Tax Credit Fund, as allocated and certified by the California Educational Facilities Authority.", by rfl⟩
def clause325 : Clause snapshot :=
  ⟨(33, 23), "RTC17053.87.20232784", 16, "(e) ",
   .window "This section" .ends ⟨2028, 12, 1⟩, "", by rfl⟩
def clause326 : Clause snapshot :=
  ⟨(34, 0), "RTC17053.88.5.20266572", 0, "(a) In the case of a qualified taxpayer who donates qualified donation items to a food bank located in California under Chapter 5 (commencing with Section 58501) of Part 1 of Division 21 of the Food and Agricultural Code, for ",
   .period ⟨true, true, .since, ⟨2017, 1, 1⟩, (some (", and ", ⟨2032, 1, 1⟩))⟩, ", there shall be allowed as a credit against the “net tax,” defined by Section 17039, an amount equal to 15 percent of the qualified value of those qualified donation items.", by rfl⟩
def clause327 : Clause snapshot :=
  ⟨(34, 0), "RTC17053.88.5.20266572", 19, "(2) (A) ",
   .meaning "Qualified taxpayer" .means "the person responsible for planting a crop, managing the crop, and harvesting the crop from the land", "", by rfl⟩
def clause328 : Clause snapshot :=
  ⟨(34, 0), "RTC17053.88.5.20266572", 31, "(i) ",
   .window "This section" .repealed ⟨2032, 12, 1⟩, "", by rfl⟩
def clause329 : Clause snapshot :=
  ⟨(34, 0), "RTC17053.88.5.20266572", 32, "(j) ",
   .window "The amendments made to this section by Chapter 431 of the Statutes of 2019" .yearsFrom ⟨2020, 1, 1⟩, "", by rfl⟩
def clause330 : Clause snapshot :=
  ⟨(34, 1), "RTC17053.91.20265151", 0, "For each ",
   .period ⟨false, true, .since, ⟨2021, 1, 1⟩, (some (", and ", ⟨2027, 1, 1⟩))⟩, ", there shall be allowed to a taxpayer that receives a tax credit allocation a credit against the “net tax,” as defined in Section 17039, in an amount determined in accordance with Section 47 of the Internal Revenue Code, except as otherwise provided in this section.", by rfl⟩
def clause331 : Clause snapshot :=
  ⟨(34, 1), "RTC17053.91.20265151", 9, "(B) ",
   .irc "47(c)(1)(B)(ii)" "special rule for phased rehabilitation" .shallNot, "", by rfl⟩
def clause332 : Clause snapshot :=
  ⟨(34, 1), "RTC17053.91.20265151", 60, "(2) To assist the Legislature in determining whether the credits fulfil the\n\t\t\t\t\t\tgoal and purpose stated in subparagraph (A) of paragraph (1), the Legislative Analyst’s Office shall collaborate with the State Office of Historic Preservation and the California Tax Credit Allocation Committee to review the effectiveness of the tax credits for ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, (some (", and ", ⟨2027, 1, 1⟩))⟩, ", using the indicators described in subparagraph (B) of paragraph (1) and shall submit the review to the Legislature on or before July 1, 2028, in compliance with Section 9795 of the Government Code.", by rfl⟩
def clause333 : Clause snapshot :=
  ⟨(34, 1), "RTC17053.91.20265151", 61, "(p) (1) ",
   .window "This section" .ends ⟨2028, 12, 1⟩, "", by rfl⟩
def clause334 : Clause snapshot :=
  ⟨(34, 1), "RTC17053.91.20265151", 62, "(2) Unless otherwise\n\t\t\t\t\t\tspecified in any bill providing for appropriations related to the Budget Act, for ",
   .period ⟨true, true, .since, ⟨2021, 1, 1⟩, (some (", and ", ⟨2027, 1, 1⟩))⟩, ", the amount of credit allowed pursuant to this section shall be zero dollars ($0).", by rfl⟩
def clause335 : Clause snapshot :=
  ⟨(34, 2), "RTC17053.92.20265152", 0, "For each ",
   .period ⟨false, true, .since, ⟨2027, 1, 1⟩, (some (", and ", ⟨2032, 1, 1⟩))⟩, ", there shall be allowed to a taxpayer that receives a tax credit allocation a credit against the “net tax,” as defined in Section 17039, in an amount determined in accordance with Section 47 of the Internal Revenue Code, except as otherwise provided in this section.", by rfl⟩
def clause336 : Clause snapshot :=
  ⟨(34, 2), "RTC17053.92.20265152", 5, "(2) ",
   .meaning "Housing unit" .means "one or more habitable rooms that are\n\t\t\t\t\t\toccupied or that are intended or designed to be occupied by one family with facilities for living, sleeping, cooking, and eating", "", by rfl⟩
def clause337 : Clause snapshot :=
  ⟨(34, 2), "RTC17053.92.20265152", 39, "(I) ",
   .meaning "Northern California" .means "the Counties of Alameda, Contra Costa, Del Norte, Humboldt, Lake, Marin, Mendocino, Monterey, Napa, Trinity, San Francisco, San Mateo, Santa Clara, Santa Cruz, Solano, and Sonoma", "", by rfl⟩
def clause338 : Clause snapshot :=
  ⟨(34, 2), "RTC17053.92.20265152", 40, "(II) ",
   .meaning "Southern California" .means "the Counties of Imperial, Kern, Los Angeles, Orange, Riverside, San Bernardino, San Diego, San Luis Obispo, Santa Barbara, and Ventura", "", by rfl⟩
def clause339 : Clause snapshot :=
  ⟨(34, 2), "RTC17053.92.20265152", 41, "(III) ",
   .meaning "Central California" .means "any county not included in northern California or southern California", "", by rfl⟩
def clause340 : Clause snapshot :=
  ⟨(34, 3), "RTC17053.95.20263443", 0, "(a) (1) For ",
   .period ⟨true, true, .since, ⟨2016, 1, 1⟩, none⟩, ", there shall be allowed to a qualified taxpayer a credit against the “net tax,” as defined in Section 17039, subject to a computation and ranking by the California Film Commission in subdivision (g) and the allocation amount categories described in subdivision (i), in an amount equal to 20 percent or 25 percent, whichever is the applicable credit percentage described in paragraph (4), of the qualified expenditures for the production of a qualified motion picture in California. A credit shall not be allowed under this section for any qualified expenditures for the production of a motion picture in California if a credit has been claimed for those same expenditures under Section 17053.85.", by rfl⟩
def clause341 : Clause snapshot :=
  ⟨(34, 3), "RTC17053.95.20263443", 12, "(ic) ",
   .meaning "Original photography" .includes "principal photography and reshooting original footage", "", by rfl⟩
def clause342 : Clause snapshot :=
  ⟨(34, 3), "RTC17053.95.20263443", 13, "(id) ",
   .meaning "Qualified expenditures relating to original photography outside the Los Angeles zone" .means "amounts paid or incurred during the applicable period for tangible personal property purchased or leased and used or consumed outside the Los Angeles zone and relating to original photography outside the Los Angeles zone and qualified wages paid for services performed outside the Los Angeles zone and relating to original\n\t\t\t\t\t\tphotography outside the Los Angeles zone", "", by rfl⟩
def clause343 : Clause snapshot :=
  ⟨(34, 3), "RTC17053.95.20263443", 17, "(1) ",
   .meaning "Ancillary product" .means "any article for sale to the public that contains a portion of, or any element of, the qualified motion picture", "", by rfl⟩
def clause344 : Clause snapshot :=
  ⟨(34, 3), "RTC17053.95.20263443", 19, "(3) ",
   .meaning "Clip use" .means "a use of any portion of a motion picture, other than the qualified motion picture, used in the qualified motion picture", "", by rfl⟩
def clause345 : Clause snapshot :=
  ⟨(34, 3), "RTC17053.95.20263443", 20, "(4) ",
   .meaning "Credit certificate" .means "the certificate issued by the California Film Commission pursuant to subparagraph (C) of paragraph (3) of subdivision (g)", "", by rfl⟩
def clause346 : Clause snapshot :=
  ⟨(34, 3), "RTC17053.95.20263443", 26, "(6) ",
   .meaning "Independent film" .means "a motion picture with a minimum budget of one million dollars ($1,000,000) that is produced by a company that is not publicly traded and publicly traded companies do not own, directly or indirectly, more than 25 percent of the producing company", "", by rfl⟩
def clause347 : Clause snapshot :=
  ⟨(34, 3), "RTC17053.95.20263443", 27, "(7) ",
   .meaning "Jobs ratio" .means "the amount of\n\t\t\t\t\t\tqualified wages paid to qualified individuals divided by the amount of tax credit, not including any additional credit allowed pursuant to subparagraph (D) of paragraph (4) of subdivision (a), as computed by the California Film Commission", "", by rfl⟩
def clause348 : Clause snapshot :=
  ⟨(34, 3), "RTC17053.95.20263443", 28, "(8) ",
   .meaning "Licensing" .means "any grant of rights to distribute the qualified motion picture, in whole or in part", "", by rfl⟩
def clause349 : Clause snapshot :=
  ⟨(34, 3), "RTC17053.95.20263443", 29, "(9) ",
   .meaning "New use" .means "any use of a motion picture in a medium other than the medium for which it was initially created", "", by rfl⟩
def clause350 : Clause snapshot :=
  ⟨(34, 3), "RTC17053.95.20263443", 30, "(10) ",
   .meaning "Pilot for a new television series" .means "the initial episode produced for a proposed television series", "", by rfl⟩
def clause351 : Clause snapshot :=
  ⟨(34, 3), "RTC17053.95.20263443", 31, "(11) (A) ",
   .meaning "Postproduction" .means "the final activities in a qualified motion picture’s production, including editing, foley recording, automatic dialogue replacement,\n\t\t\t\t\t\tsound editing, scoring, music track recording by musicians and music editing, beginning and end credits, negative cutting, negative processing and duplication, the addition of sound and visual effects, sound mixing, film-to-tape transfers, encoding, and color correction", "", by rfl⟩
def clause352 : Clause snapshot :=
  ⟨(34, 3), "RTC17053.95.20263443", 32, "(B) ",
   .meaning "Postproduction" .excludes "the manufacture or shipping of release prints or their equivalent", "", by rfl⟩
def clause353 : Clause snapshot :=
  ⟨(34, 3), "RTC17053.95.20263443", 33, "(12) ",
   .meaning "Preproduction" .means "the process of preparation for actual physical production which begins after a qualified motion picture has received a firm agreement of financial commitment, or is greenlit, with, for example, the establishment of a dedicated production office, the hiring of key crew members, and includes, but is not limited to, activities that include location scouting and execution of contracts with vendors of equipment and stage space", "", by rfl⟩
def clause354 : Clause snapshot :=
  ⟨(34, 3), "RTC17053.95.20263443", 34, "(13) ",
   .meaning "Principal photography" .means "the phase of production during which the motion picture is actually shot, as distinguished from preproduction and postproduction", "", by rfl⟩
def clause355 : Clause snapshot :=
  ⟨(34, 3), "RTC17053.95.20263443", 35, "(14) ",
   .meaning "Production period" .means "the period beginning with preproduction and ending upon completion of postproduction", "", by rfl⟩
def clause356 : Clause snapshot :=
  ⟨(34, 3), "RTC17053.95.20263443", 36, "(15) ",
   .meaning "Qualified entity" .means "a personal service corporation as defined in Section 269A(b)(1) of the Internal Revenue Code, a payroll services corporation, or any entity receiving qualified wages with respect to services performed by a qualified individual", "", by rfl⟩
def clause357 : Clause snapshot :=
  ⟨(34, 3), "RTC17053.95.20263443", 37, "(16) ",
   .meaning "Qualified expenditures" .means "amounts paid or incurred for tangible personal property purchased or leased, and used, within this state in the production of a qualified motion picture and payments, including qualified wages, for services performed within this state in\n\t\t\t\t\t\tthe production of a qualified motion picture", "", by rfl⟩
def clause358 : Clause snapshot :=
  ⟨(34, 3), "RTC17053.95.20263443", 38, "(17) (A) ",
   .meaning "Qualified individual" .means "any individual who performs services during the production period in an activity related to the production of a qualified motion picture", "", by rfl⟩
def clause359 : Clause snapshot :=
  ⟨(34, 3), "RTC17053.95.20263443", 56, "(19) (A) ",
   .meaning "Qualified taxpayer" .means "a taxpayer who has paid or incurred qualified expenditures, participated in the Career Readiness requirement, and has been issued a credit certificate by the California Film Commission pursuant to subdivision (g)", "", by rfl⟩
def clause360 : Clause snapshot :=
  ⟨(34, 3), "RTC17053.95.20263443", 58, "(20) ",
   .meaning "Qualified visual\n\t\t\t\t\t\teffects" .means "visual effects where at least 75 percent or a minimum of ten million dollars ($10,000,000) of the qualified expenditures for the visual effects is paid or incurred in California", "", by rfl⟩
def clause361 : Clause snapshot :=
  ⟨(34, 3), "RTC17053.95.20263443", 69, "(22) ",
   .meaning "Residual compensation" .means "supplemental compensation paid at the time that a motion picture is exhibited through new use, reuse, clip use, or in secondary markets, as distinguished from payments made during production", "", by rfl⟩
def clause362 : Clause snapshot :=
  ⟨(34, 3), "RTC17053.95.20263443", 70, "(23) ",
   .meaning "Reuse" .means "any use of a qualified motion picture in the same medium for which it was\n\t\t\t\t\t\tcreated, following the initial use in that medium", "", by rfl⟩
def clause363 : Clause snapshot :=
  ⟨(34, 3), "RTC17053.95.20263443", 71, "(24) ",
   .meaning "Secondary markets" .means "media in which a qualified motion picture is exhibited following the initial media in which it is exhibited", "", by rfl⟩
def clause364 : Clause snapshot :=
  ⟨(34, 3), "RTC17053.95.20263443", 72, "(25) ",
   .meaning "Television series that relocated to California" .means "a television series, without regard to episode length or initial media exhibition, with a minimum production budget of one million dollars ($1,000,000) per episode, that filmed its most recent season outside of California or has filmed all seasons outside of California and for which the taxpayer certifies that the credit provided pursuant to this section is the primary reason for relocating to California", "", by rfl⟩
def clause365 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 0, "(a) (1) For ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", there shall be allowed to a qualified taxpayer a credit against the “net tax,” as defined in Section 17039, subject to a computation and ranking by the California Film Commission in subdivision (g) and the allocation amount categories described in subdivision (i), in an amount equal to 35 or 40 percent, whichever is the applicable credit percentage described in paragraph (4), of the qualified expenditures for the production of a qualified motion picture in California. A credit shall not be allowed under this section for any qualified expenditures for the production of a motion picture in California if a credit has been claimed for those same expenditures under Section 17053.85, 17053.95, or 17053.98.", by rfl⟩
def clause366 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 17, "(ic) ",
   .meaning "Original photography" .includes "principal photography and reshooting original footage", "", by rfl⟩
def clause367 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 18, "(id) ",
   .meaning "Qualified expenditures relating to original photography outside the Los Angeles zone" .means "amounts paid or incurred during the applicable period for tangible personal property purchased or leased and used or consumed outside the Los Angeles zone and relating to original photography\n\t\t\t\t\t\toutside the Los Angeles zone and qualified wages paid for services performed outside the Los Angeles zone and relating to original photography outside the Los Angeles zone", "", by rfl⟩
def clause368 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 23, "(1) ",
   .meaning "Ancillary product" .means "any article for sale to the public that contains a portion of, or any element of, the qualified motion picture", "", by rfl⟩
def clause369 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 25, "(3) ",
   .meaning "Clip use" .means "a use of any portion of a motion picture, other than the qualified motion picture, used in the qualified motion picture", "", by rfl⟩
def clause370 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 26, "(4) ",
   .meaning "Credit certificate" .means "the certificate issued by the California Film Commission pursuant to subparagraph (D) of paragraph (3) of subdivision (g)", "", by rfl⟩
def clause371 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 27, "(5) ",
   .meaning "Diversity workplan checklist" .means "a checklist developed by regulation by the California Film Commission that may include consideration of inclusive hiring above the line, inclusive hiring below the line, equity education, industry capacity building and supplier diversity as part of any diversity workplan", "", by rfl⟩
def clause372 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 33, "(7) ",
   .meaning "Independent film" .means "a motion picture with a minimum budget of one million dollars ($1,000,000) that is\n\t\t\t\t\t\tproduced by a company that is not publicly traded and publicly traded companies do not own, directly or indirectly, more than 30 percent of the producing company", "", by rfl⟩
def clause373 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 35, "(9) ",
   .meaning "Licensing" .means "any grant of rights to distribute the qualified motion picture, in whole or in part", "", by rfl⟩
def clause374 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 36, "(10) ",
   .meaning "New use" .means "any\n\t\t\t\t\t\tuse of a motion picture in a medium other than the medium for which it was initially created", "", by rfl⟩
def clause375 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 37, "(11) ",
   .meaning "Pilot for a new television series" .means "the initial episode produced for a proposed television series", "", by rfl⟩
def clause376 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 38, "(12) (A) ",
   .meaning "Postproduction" .means "the final activities in a qualified motion picture’s production, including editing, foley recording, automatic dialogue replacement, sound editing, scoring, music track recording by musicians and music editing, beginning and end credits, negative cutting, negative processing and duplication, the addition of sound and visual effects, sound mixing, film-to-tape transfers, encoding, and color correction", "", by rfl⟩
def clause377 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 39, "(B) ",
   .meaning "Postproduction" .excludes "the manufacture or shipping of release prints or their equivalent", "", by rfl⟩
def clause378 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 40, "(13) ",
   .meaning "Preproduction" .means "the process of preparation for actual physical production which begins after a qualified motion picture has received a firm agreement of financial commitment, or is greenlit, with, for example, the establishment of a dedicated production office, the hiring of key crew members, and includes, but is not limited to, activities that include location scouting and execution of contracts with vendors of equipment and stage space", "", by rfl⟩
def clause379 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 41, "(14) ",
   .meaning "Principal photography" .means "the phase of production during which the motion picture is actually shot, as distinguished from preproduction and postproduction", "", by rfl⟩
def clause380 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 42, "(15) ",
   .meaning "Production period" .means "the period beginning with preproduction and ending upon completion of postproduction", "", by rfl⟩
def clause381 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 43, "(16) ",
   .meaning "Qualified entity" .means "a personal service corporation as defined in\n\t\t\t\t\t\tSection 269A(b)(1) of the Internal Revenue Code, a payroll services corporation, or any entity receiving qualified wages with respect to services performed by a qualified individual", "", by rfl⟩
def clause382 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 44, "(17) ",
   .meaning "Qualified expenditures" .means "amounts paid or incurred for tangible personal property purchased or leased, and used, within this state in the production of a qualified motion picture and payments, including qualified wages, for services performed within this state in the production of a qualified motion picture", "", by rfl⟩
def clause383 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 45, "(18) (A) ",
   .meaning "Qualified individual" .means "any individual who performs services during the production period in an activity related to the production of a qualified motion picture", "", by rfl⟩
def clause384 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 72, "(21) ",
   .meaning "Qualified visual effects" .means "visual effects where at least 75 percent or a minimum of ten million dollars ($10,000,000) of the qualified expenditures for the visual effects are paid or incurred in California", "", by rfl⟩
def clause385 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 88, "(i) ",
   .meaning "Base year allocation" .means "the amount received by the recurring television series in its fiscal year 2025–26 Credit Allocation Letter or Letters, or if no amounts were reserved in fiscal year 2025–26, in\n\t\t\t\t\t\tthe next fiscal year in which a Credit Allocation Letter or Letters were received", "", by rfl⟩
def clause386 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 89, "(ii) ",
   .meaning "The number of subsequent years" .means "the number of full or partial fiscal years that have elapsed since the fiscal year in which the base year allocation was made", "", by rfl⟩
def clause387 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 90, "(24) ",
   .meaning "Recurring television series" .means "any television series that was previously approved and issued a credit allocation letter under this section", "", by rfl⟩
def clause388 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 91, "(25) ",
   .meaning "Residual compensation" .means "supplemental compensation paid at the time that a motion picture is exhibited through new use, reuse, clip use, or in secondary markets, as distinguished from payments made during production", "", by rfl⟩
def clause389 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 92, "(26) ",
   .meaning "Reuse" .means "any use of a qualified motion picture in the same medium for which it was created, following the initial use in\n\t\t\t\t\t\tthat medium", "", by rfl⟩
def clause390 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 93, "(27) ",
   .meaning "Secondary markets" .means "media in which a qualified motion picture is exhibited following the initial media in which it is exhibited", "", by rfl⟩
def clause391 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 94, "(28) ",
   .meaning "Television series that relocated to California" .means "a television series, without regard to episode length or initial media exhibition, with a minimum production budget of one million dollars ($1,000,000) per episode, that filmed at least 75 percent of principal photography days in its most recent season outside of California or has filmed all seasons outside of California and for which the taxpayer certifies that the credit provided pursuant to this section is the primary reason for relocating to California", "", by rfl⟩
def clause392 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 242, "(A) ",
   .meaning "Annual refundable amount" .means "50 percent, rounded to the nearest cent, of the total refundable amount", "", by rfl⟩
def clause393 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 243, "(B) (i) ",
   .meaning "Credit amount" .means "the credit amount specified in the credit certificate issued to the qualified taxpayer by the California Film Commission pursuant to subdivision (g)", "", by rfl⟩
def clause394 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 246, "(C) ",
   .meaning "Refundable period" .means "the first taxable year that the credit certificate is issued to the qualified taxpayer by the California Film Commission pursuant to subdivision (g), and the succeeding taxable year", "", by rfl⟩
def clause395 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 0, "(a) (1) For ",
   .period ⟨true, true, .since, ⟨2020, 1, 1⟩, none⟩, ", there shall be allowed to a qualified taxpayer a credit against the “net tax,” as defined in Section 17039, subject to a computation and ranking by the California Film Commission in subdivision (g) and the allocation amount categories described in subdivision (i), in an amount equal to 20 percent or 25 percent, whichever is the applicable credit percentage described in paragraph (4), of the qualified expenditures for the production of a qualified motion picture in California. A credit shall not be allowed under this section for any qualified expenditures for the production of a motion picture in California if a credit has been claimed for those same expenditures under Section 17053.85 or 17053.95.", by rfl⟩
def clause396 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 5, "(II) Notwithstanding subclause (I), for ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", and only for purposes of the credit allowed in subdivision (k), in the case of a feature, up to one hundred twenty million dollars ($120,000,000).", by rfl⟩
def clause397 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 7, "(II) Notwithstanding subclause (I), for ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", and only for purposes of the credit allowed in\n\t\t\t\t\t\tsubdivision (k), in the case of a miniseries described in clause (ii) of subparagraph (A) of paragraph (18) of subdivision (b), up to one hundred twenty million dollars ($120,000,000).", by rfl⟩
def clause398 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 9, "(II) Notwithstanding subclause (I), for ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", and only for purposes of the credit allowed in subdivision (k), in the case of a television series described in clause (iii) or clause (v) of subparagraph (A) of paragraph (18) of subdivision (b), up to one hundred twenty million dollars ($120,000,000).", by rfl⟩
def clause399 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 20, "(ic) ",
   .meaning "Original photography" .includes "principal photography and reshooting original footage", "", by rfl⟩
def g200 := [clause200, clause201, clause202, clause203, clause204, clause205, clause206, clause207, clause208, clause209, clause210, clause211, clause212, clause213, clause214, clause215, clause216, clause217, clause218, clause219, clause220, clause221, clause222, clause223, clause224, clause225, clause226, clause227, clause228, clause229, clause230, clause231, clause232, clause233, clause234, clause235, clause236, clause237, clause238, clause239, clause240, clause241, clause242, clause243, clause244, clause245, clause246, clause247, clause248, clause249, clause250, clause251, clause252, clause253, clause254, clause255, clause256, clause257, clause258, clause259, clause260, clause261, clause262, clause263, clause264, clause265, clause266, clause267, clause268, clause269, clause270, clause271, clause272, clause273, clause274, clause275, clause276, clause277, clause278, clause279, clause280, clause281, clause282, clause283, clause284, clause285, clause286, clause287, clause288, clause289, clause290, clause291, clause292, clause293, clause294, clause295, clause296, clause297, clause298, clause299, clause300, clause301, clause302, clause303, clause304, clause305, clause306, clause307, clause308, clause309, clause310, clause311, clause312, clause313, clause314, clause315, clause316, clause317, clause318, clause319, clause320, clause321, clause322, clause323, clause324, clause325, clause326, clause327, clause328, clause329, clause330, clause331, clause332, clause333, clause334, clause335, clause336, clause337, clause338, clause339, clause340, clause341, clause342, clause343, clause344, clause345, clause346, clause347, clause348, clause349, clause350, clause351, clause352, clause353, clause354, clause355, clause356, clause357, clause358, clause359, clause360, clause361, clause362, clause363, clause364, clause365, clause366, clause367, clause368, clause369, clause370, clause371, clause372, clause373, clause374, clause375, clause376, clause377, clause378, clause379, clause380, clause381, clause382, clause383, clause384, clause385, clause386, clause387, clause388, clause389, clause390, clause391, clause392, clause393, clause394, clause395, clause396, clause397, clause398, clause399]
end California.Statute
