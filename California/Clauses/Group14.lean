import California.Snapshot
import California.Reading

namespace California.Statute
open Code
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def clause2800 : Clause snapshot :=
  ⟨(34, 2), "RTC17053.92.20265152", 2, "(2) The maximum credit allowed pursuant to this section shall ",
   .amount "not exceed" 5000000, " per taxpayer.", by rfl⟩
def clause2801 : Clause snapshot :=
  ⟨(34, 2), "RTC17053.92.20265152", 42, "(C) A taxpayer shall be allocated a tax credit pursuant to the taxpayer’s tax credit allocation upon receipt by the California Tax Credit Allocation Committee of a cost certification for the qualified rehabilitation expenditures. For projects with qualified rehabilitation expenditures ",
   .amount "in excess of" 250000, ", the cost certification shall be issued by a licensed certified public accountant.", by rfl⟩
def clause2802 : Clause snapshot :=
  ⟨(34, 3), "RTC17053.95.20263443", 4, "(A) Twenty percent of the qualified expenditures\n\t\t\t\t\t\tattributable to the production of a qualified motion picture in California, including, but not limited to, a feature, ",
   .amount "up to" 100000000, " in qualified expenditures, or a television series that relocated to California that is in its second or subsequent years of receiving a tax credit allocation pursuant to this section or Section 17053.85.", by rfl⟩
def clause2803 : Clause snapshot :=
  ⟨(34, 3), "RTC17053.95.20263443", 6, "(C) Twenty-five percent of the qualified expenditures, ",
   .amount "up to" 10000000, ", attributable to the production of a qualified motion picture that is an independent film.", by rfl⟩
def clause2804 : Clause snapshot :=
  ⟨(34, 3), "RTC17053.95.20263443", 163, "(B) ",
   .deadline true 60, " the allocation period, any unused amount within a category or categories shall be first reallocated to the category described in clause (iv) of subparagraph (A) and, if any unused amount remains, reallocated to another category or categories with a higher demand as determined by the California Film Commission.", by rfl⟩
def clause2805 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 4, "(i) In the case of a feature, ",
   .amount "up to" 120000000, ".", by rfl⟩
def clause2806 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 5, "(ii) In the case of a miniseries or limited series described in clause (ii) of subparagraph (A) of paragraph (19) of subdivision (b), ",
   .amount "up to" 120000000, ".", by rfl⟩
def clause2807 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 6, "(iii) In the case of a television series described in clause (iii) or clause (v) of subparagraph (A) of paragraph (19) of subdivision (b), ",
   .amount "up to" 120000000, " per season.", by rfl⟩
def clause2808 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 7, "(iv) In the case of an independent film, ",
   .amount "up to" 20000000, ".", by rfl⟩
def clause2809 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 62, "(iv) (I) Except as provided in subclause (II), principal photography of the qualified motion picture commences after the date on which the application is approved by the California Film Commission, but no later than 180 days after the date of that approval if the qualified motion picture has a budget with qualified expenditures of ",
   .amount "less than" 100000000, ", and no later than 240 days after the date of that approval in the case of a qualified\n\t\t\t\t\t\tmotion picture with a budget of qualified expenditures with at least one hundred million dollars ($100,000,000), unless death, disability, or disfigurement of the director or of a principal cast member; an act of God, including, but not limited to, fire, flood, earthquake, storm, hurricane, or other natural disaster; terrorist activities; or government sanction has directly prevented a production’s ability to begin principal photography within the prescribed 180- or 240-day commencement period.", by rfl⟩
def clause2810 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 62, "(iv) (I) Except as provided in subclause (II), principal photography of the qualified motion picture commences after the date on which the application is approved by the California Film Commission, but no later than 180 days after the date of that approval if the qualified motion picture has a budget with qualified expenditures of less than one hundred million dollars ($100,000,000), and no later than 240 days after the date of that approval in the case of a qualified\n\t\t\t\t\t\tmotion picture with a budget of qualified expenditures with ",
   .amount "at least" 100000000, ", unless death, disability, or disfigurement of the director or of a principal cast member; an act of God, including, but not limited to, fire, flood, earthquake, storm, hurricane, or other natural disaster; terrorist activities; or government sanction has directly prevented a production’s ability to begin principal photography within the prescribed 180- or 240-day commencement period.", by rfl⟩
def clause2811 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 171, "(I) A diversity workplan ",
   .deadline false 30, " receiving a credit allocation letter. The workplan shall be consistent with the diversity workplan checklist to address diversity and be broadly reflective of California’s population in terms of race, ethnicity, gender, disability status, and veteran status, and shall include all of the following:", by rfl⟩
def clause2812 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 180, "(v) This subparagraph shall not apply to an independent film with qualified expenditures of ",
   .amount "or less" 10000000, ".", by rfl⟩
def clause2813 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 231, "(i) Independent films with qualified expenditures of ",
   .amount "or less" 10000000, " shall be allocated 5 percent of the amount specified\n\t\t\t\t\t\tin paragraph (1). Independent films with qualified expenditures in excess of ten million dollars ($10,000,000) shall be allocated 5 percent of the amount specified in paragraph (1). These amounts shall be in addition to any unused allocation credit amount, if any, for the preceding fiscal year as described in subparagraph (B) of paragraph (1).", by rfl⟩
def clause2814 : Clause snapshot :=
  ⟨(34, 4), "RTC17053.98.1.20263445", 231, "(i) Independent films with qualified expenditures of ten million dollars ($10,000,000) or less shall be allocated 5 percent of the amount specified\n\t\t\t\t\t\tin paragraph (1). Independent films with qualified expenditures ",
   .amount "in excess of" 10000000, " shall be allocated 5 percent of the amount specified in paragraph (1). These amounts shall be in addition to any unused allocation credit amount, if any, for the preceding fiscal year as described in subparagraph (B) of paragraph (1).", by rfl⟩
def clause2815 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 4, "(i) (I) In the case of a feature, ",
   .amount "up to" 100000000, ".", by rfl⟩
def clause2816 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 5, "(II) Notwithstanding subclause (I), for taxable years beginning on or after January 1, 2025, and only for purposes of the credit allowed in subdivision (k), in the case of a feature, ",
   .amount "up to" 120000000, ".", by rfl⟩
def clause2817 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 6, "(ii) (I) In the case of a miniseries described in clause (ii) of subparagraph (A) of paragraph (18) of subdivision (b), ",
   .amount "up to" 100000000, ".", by rfl⟩
def clause2818 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 7, "(II) Notwithstanding subclause (I), for taxable years beginning on or after January 1, 2025, and only for purposes of the credit allowed in\n\t\t\t\t\t\tsubdivision (k), in the case of a miniseries described in clause (ii) of subparagraph (A) of paragraph (18) of subdivision (b), ",
   .amount "up to" 120000000, ".", by rfl⟩
def clause2819 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 8, "(iii) (I) In the case of a television series described in clause (iii) or clause (v) of subparagraph (A) of paragraph (18) of subdivision (b), ",
   .amount "up to" 100000000, " per season.", by rfl⟩
def clause2820 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 9, "(II) Notwithstanding subclause (I), for taxable years beginning on or after January 1, 2025, and only for purposes of the credit allowed in subdivision (k), in the case of a television series described in clause (iii) or clause (v) of subparagraph (A) of paragraph (18) of subdivision (b), ",
   .amount "up to" 120000000, ".", by rfl⟩
def clause2821 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 67, "(iv) Principal photography of the qualified motion picture\n\t\t\t\t\t\tcommences after the date on which the application is approved by the California Film Commission, but no later than 180 days after the date of that approval if the qualified motion picture has a budget with qualified expenditures of ",
   .amount "less than" 100000000, ", and no later than 240 days after the date of that approval in the case of a qualified motion picture with a budget of qualified expenditures with at least one hundred million dollars ($100,000,000), unless death, disability, or disfigurement of the director or of a principal cast member; an act of God, including, but not limited to, fire, flood, earthquake, storm, hurricane, or other natural disaster; terrorist activities; or government sanction has directly prevented a production’s ability to begin principal photography within the prescribed 180- or 240-day commencement period.", by rfl⟩
def clause2822 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 67, "(iv) Principal photography of the qualified motion picture\n\t\t\t\t\t\tcommences after the date on which the application is approved by the California Film Commission, but no later than 180 days after the date of that approval if the qualified motion picture has a budget with qualified expenditures of less than one hundred million dollars ($100,000,000), and no later than 240 days after the date of that approval in the case of a qualified motion picture with a budget of qualified expenditures with ",
   .amount "at least" 100000000, ", unless death, disability, or disfigurement of the director or of a principal cast member; an act of God, including, but not limited to, fire, flood, earthquake, storm, hurricane, or other natural disaster; terrorist activities; or government sanction has directly prevented a production’s ability to begin principal photography within the prescribed 180- or 240-day commencement period.", by rfl⟩
def clause2823 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 197, "(i) Independent films with qualified expenditures of ",
   .amount "or less" 10000000, " shall be allocated 4.8 percent of the amount specified in paragraph (1). Independent films with qualified expenditures in excess of ten million dollars ($10,000,000) shall be allocated 3.2 percent of the amount specified in paragraph (1). These amounts shall be in addition to any unused allocation credit amount, if any, for the preceding fiscal year as described in subparagraph (B) of paragraph (1).", by rfl⟩
def clause2824 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 197, "(i) Independent films with qualified expenditures of ten million dollars ($10,000,000) or less shall be allocated 4.8 percent of the amount specified in paragraph (1). Independent films with qualified expenditures ",
   .amount "in excess of" 10000000, " shall be allocated 3.2 percent of the amount specified in paragraph (1). These amounts shall be in addition to any unused allocation credit amount, if any, for the preceding fiscal year as described in subparagraph (B) of paragraph (1).", by rfl⟩
def clause2825 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 212, "(ii) Actual construction or renovation expenditures are ",
   .amount "not less than" 25000000, " of actual construction or renovation expenditures made over not more than five continuous calendar years.", by rfl⟩
def clause2826 : Clause snapshot :=
  ⟨(34, 5), "RTC17053.98.20263444", 218, "(ii) During the production period, the qualified motion picture pays or incurs ",
   .amount "at least" 5000000, " in qualified wages for filming on a soundstage or soundstages certified as a certified studio construction project.", by rfl⟩
def clause2827 : Clause snapshot :=
  ⟨(34, 10), "RTC17054.5.19999876.5", 5, "(4) The amount of the credit under this section shall ",
   .amount "not exceed" 200, " for any taxable year.", by rfl⟩
def clause2828 : Clause snapshot :=
  ⟨(34, 11), "RTC17054.7.199387712", 8, "(3) Whose adjusted gross income for the taxable year does ",
   .amount "not exceed" 37500, ".", by rfl⟩
def clause2829 : Clause snapshot :=
  ⟨(34, 15), "RTC17058.20269313", 92, "(B) Five hundred million dollars ($500,000,000) for the 2020 calendar year, and ",
   .amount "up to" 500000000, " for the 2021 calendar year and every year thereafter. Allocations shall only be available pursuant to this subparagraph in the 2021 calendar year and thereafter if the annual Budget Act, or if any bill providing for appropriations related to the Budget Act, specifies an amount to be available for allocation in that calendar year by the California Tax Credit Allocation Committee, and after the California Tax Credit Allocation Committee and the California Debt Limit Allocation Committee have adopted regulations, rules, or guidelines to align the programs of both committees with the objective of increasing production and containing costs as described in clause (iii). The California Tax Credit Allocation\n\t\t\t\t\t\tCommittee shall accept applications for the 2021 calendar year not sooner than 30 days after these regulations, rules, or guidelines have been adopted. The California Debt Limit Allocation Committee shall not accept applications for the 2021 calendar year for bond allocations for an eligible project under this section prior to issuing, reviewing, and publishing a new tax-exempt private activity bond demand survey. A housing sponsor receiving a nonfederally subsidized allocation under subdivision (c) shall not be eligible for receipt of the housing credit allocated from the increased amount under this subparagraph. Except as provided in clause (vi), a housing sponsor receiving a nonfederally subsidized allocation under subdivision (c) shall remain eligible for receipt of the housing credit allocated from the credit ceiling amount under subparagraph (A).", by rfl⟩
def clause2830 : Clause snapshot :=
  ⟨(34, 15), "RTC17058.20269313", 104, "(iv) Of the amount available pursuant to this subparagraph, and notwithstanding any other requirement of this section, the California Tax Credit Allocation Committee may allocate ",
   .amount "up to" 200000000, " for housing financed by the California Housing Finance Agency\n\t\t\t\t\t\tunder its Mixed-Income Program.", by rfl⟩
def clause2831 : Clause snapshot :=
  ⟨(34, 16), "RTC17058.20269313.5", 88, "(B) Five hundred million dollars ($500,000,000) for the 2020 calendar year, and ",
   .amount "up to" 500000000, " for the 2021 calendar year and every year thereafter. Allocations shall only be available pursuant to this subparagraph in the 2021 calendar year and thereafter if the annual Budget Act, or if any bill providing for appropriations related to the Budget Act, specifies an amount to be available for allocation in that calendar year by the California Tax Credit Allocation Committee, and after the California Tax Credit Allocation Committee and the California Debt Limit Allocation Committee have adopted regulations, rules, or guidelines to align the programs of both committees with the objective of increasing production and containing costs as described in clause (iii). The California Tax Credit Allocation Committee shall accept applications for\n\t\t\t\t\t\tthe 2021 calendar year not sooner than 30 days after these regulations, rules, or guidelines have been adopted. The California Debt Limit Allocation Committee shall not accept applications for the 2021 calendar year for bond allocations for an eligible project under this section prior to issuing, reviewing, and publishing a new tax-exempt private activity bond demand survey. A housing sponsor receiving a nonfederally subsidized allocation under subdivision (c) shall not be eligible for receipt of the housing credit allocated from the increased amount under this subparagraph. Except as provided in clause (vi), a housing sponsor receiving a nonfederally subsidized allocation under subdivision (c) shall remain eligible for receipt of the housing credit allocated from the credit ceiling amount under subparagraph (A).", by rfl⟩
def clause2832 : Clause snapshot :=
  ⟨(34, 16), "RTC17058.20269313.5", 100, "(iv) Of the amount available pursuant to this subparagraph, and notwithstanding any other requirement of this section, the California Tax Credit Allocation Committee may allocate ",
   .amount "up to" 200000000, " for housing financed by the California Housing Finance Agency\n\t\t\t\t\t\tunder its Mixed-Income Program.", by rfl⟩
def clause2833 : Clause snapshot :=
  ⟨(34, 17), "RTC17059.2.2026852", 63, "(D) The amount estimated by the Director of Finance, in consultation with the Franchise Tax Board and the California Department of Tax and Fee Administration, to be necessary to limit the aggregation of the estimated amount of exemptions claimed pursuant to Section 6377.1 and of the amounts estimated to be claimed pursuant to this section and Sections 17053.73, 23626, and 23689 to ",
   .amount "no more than" 750000000, " for either the current fiscal year\n\t\t\t\t\t\tor the next fiscal year.", by rfl⟩
def clause2834 : Clause snapshot :=
  ⟨(34, 17), "RTC17059.2.2026852", 65, "(ii) In no event shall the amount estimated in this subparagraph be ",
   .amount "less than" 0, ".", by rfl⟩
def clause2835 : Clause snapshot :=
  ⟨(34, 17), "RTC17059.2.2026852", 69, "(2) (A) In addition to the other amounts determined pursuant to paragraph (1), the Director of Finance may increase the aggregate amount of credit that may be allocated pursuant to this section and Section 23689 by ",
   .amount "up to" 25000000, " per fiscal year through the 2032–33 fiscal year. The amount of any increase made pursuant to this paragraph, when combined with any increase made pursuant to paragraph (2) of subdivision (g) of Section 23689, shall not exceed twenty-five million dollars ($25,000,000) per fiscal year through the 2032–33 fiscal year.", by rfl⟩
def clause2836 : Clause snapshot :=
  ⟨(34, 17), "RTC17059.2.2026852", 69, "(2) (A) In addition to the other amounts determined pursuant to paragraph (1), the Director of Finance may increase the aggregate amount of credit that may be allocated pursuant to this section and Section 23689 by up to twenty-five million dollars ($25,000,000) per fiscal year through the 2032–33 fiscal year. The amount of any increase made pursuant to this paragraph, when combined with any increase made pursuant to paragraph (2) of subdivision (g) of Section 23689, shall ",
   .amount "not exceed" 25000000, " per fiscal year through the 2032–33 fiscal year.", by rfl⟩
def clause2837 : Clause snapshot :=
  ⟨(34, 20), "RTC17062.20252315", 19, "(ii) Has aggregate gross receipts, less returns and allowances, of ",
   .amount "less than" 1000000, " during the taxable year from all trades or businesses of which the taxpayer is the owner or has an ownership interest, in the amount of that taxpayer’s proportionate interest in each trade or business.", by rfl⟩
def clause2838 : Clause snapshot :=
  ⟨(35, 6), "RTC17076.202523111", 1, "(b) A deduction allowable under this part that ",
   .amount "exceeds" 3000, " and is described in Section 17049, relating to computation of tax where the taxpayer restores a substantial amount held under claim of right, may not be treated as a miscellaneous itemized deduction under Section 67 of the Internal Revenue Code, as applicable for purposes of this part.", by rfl⟩
def clause2839 : Clause snapshot :=
  ⟨(36, 0), "RTC171.5.20255302", 1, "(b) For purposes of this section, “qualified real property” shall mean real property impacted by the 2025 Palisades Fire, Eaton Fire, Hurst Fire, Lidia Fire, Sunset Fire, or Woodley Fire, for which the Governor proclaimed a state of emergency, if the sum of the full cash values of the land, improvements, and personality before\n\t\t\t\t  the damage or destruction exceeds the sum of the values after the damage by ",
   .amount "or more" 10000, ", and if the property is not eligible for relief under Section 170.", by rfl⟩
def clause2840 : Clause snapshot :=
  ⟨(37, 0), "RTC17132.10.20251713", 0, "(a) For taxable years beginning on or after January 1, 2025, and before January 1, 2030, gross income shall not include annuity payments received by a qualified taxpayer during the taxable year, ",
   .amount "not to exceed" 20000, ", pursuant to a United States Department of Defense Survivor Benefit Plan.", by rfl⟩
def clause2841 : Clause snapshot :=
  ⟨(37, 0), "RTC17132.10.20251713", 3, "(A) In the case of a surviving spouse or spouses filing a joint return, adjusted gross income, as required\n\t\t\t\t\t\tto be shown on the federal tax return for the same taxable year, does ",
   .amount "not exceed" 250000, ".", by rfl⟩
def clause2842 : Clause snapshot :=
  ⟨(37, 0), "RTC17132.10.20251713", 4, "(B) In the case of any other individual, adjusted gross income, as required to be shown on the federal tax return for the same taxable year, does ",
   .amount "not exceed" 125000, ".", by rfl⟩
def clause2843 : Clause snapshot :=
  ⟨(37, 7), "RTC17132.9.20251712", 0, "(a) For taxable years beginning on or after January 1, 2025, and before January 1, 2030, gross income shall not include retirement pay received by a qualified taxpayer during the taxable year, ",
   .amount "not to exceed" 20000, ", from the federal government for service in the uniformed services.", by rfl⟩
def clause2844 : Clause snapshot :=
  ⟨(37, 7), "RTC17132.9.20251712", 3, "(A) In the case of a surviving spouse or spouses filing a joint return, adjusted gross income, as required to be shown on the federal tax return for the same\n\t\t\t\t\t\ttaxable year, does ",
   .amount "not exceed" 250000, ".", by rfl⟩
def clause2845 : Clause snapshot :=
  ⟨(37, 7), "RTC17132.9.20251712", 4, "(B) In the case of any other individual, adjusted gross income, as required to be shown on the federal tax return for the same taxable year, does ",
   .amount "not exceed" 125000, ".", by rfl⟩
def clause2846 : Clause snapshot :=
  ⟨(38, 14), "RTC17144.5.202523121", 0, "(a) (1) Section 108(a)(1)(E) of the Internal Revenue Code is modified to provide that the amount excluded from gross income shall ",
   .amount "not exceed" 500000, " (two hundred fifty thousand dollars ($250,000) in the case of a married individual filing a separate return).", by rfl⟩
def clause2847 : Clause snapshot :=
  ⟨(41, 20), "RTC17255.202523139", 0, "(a) Section 179(b)(1) of the Internal Revenue Code, relating to dollar limitation, shall not apply and in lieu thereof, the aggregate cost which may be taken into account under Section 179(a) of the Internal Revenue Code for any taxable year shall ",
   .amount "not exceed" 25000, ".", by rfl⟩
def clause2848 : Clause snapshot :=
  ⟨(41, 20), "RTC17255.202523139", 1, "(b) Section 179(b)(2) of the Internal Revenue Code, relating to reduction in limitation, does not apply and in lieu thereof, the limitation under subdivision (a) for any taxable year shall be reduced, but not to below zero, by the amount by which the cost of Section 179 property, as defined in Section 179(d)(1) of the Internal Revenue Code, except as otherwise provided, placed in service\n\t\t\t\t\t\tduring the taxable year ",
   .amount "exceeds" 200000, ".", by rfl⟩
def clause2849 : Clause snapshot :=
  ⟨(42, 13), "RTC17276.202623614", 45, "(1) “Eligible small business” means any trade or business that has gross receipts, less returns and allowances, of ",
   .amount "less than" 1000000, " during the taxable year.", by rfl⟩
def clause2850 : Clause snapshot :=
  ⟨(42, 14), "RTC17276.21.202623619", 8, "(1) For a taxable year beginning on or after January 1, 2008, and before January 1, 2010, this section does not apply to a taxpayer with net business income of ",
   .amount "less than" 500000, " for the taxable year. For purposes of this paragraph, business income means:", by rfl⟩
def clause2851 : Clause snapshot :=
  ⟨(42, 14), "RTC17276.21.202623619", 12, "(2) For a taxable year beginning on or after January 1, 2010, and before January 1, 2012, this section does not apply to a taxpayer with modified adjusted gross income of ",
   .amount "less than" 300000, " for the taxable year. For purposes of this paragraph, “modified adjusted gross income” means the amount described in paragraph (2) of subdivision (h) of Section 17024.5, determined without regard to the deduction allowed under Section 172 of the Internal Revenue Code, relating to net operating loss deduction.", by rfl⟩
def clause2852 : Clause snapshot :=
  ⟨(42, 16), "RTC17276.23.2022313", 6, "(1) For a taxable year beginning on or after January 1, 2020, and before January 1, 2022, this section shall not apply to a taxpayer with a net business income of ",
   .amount "less than" 1000000, " for the taxable year.", by rfl⟩
def clause2853 : Clause snapshot :=
  ⟨(42, 16), "RTC17276.23.2022313", 7, "(2) For a taxable year beginning on or after January 1, 2020, and before January 1, 2022, this section shall not apply to a taxpayer with a modified adjusted gross income of ",
   .amount "less than" 1000000, "\n\t\t\t\t  for the taxable year.", by rfl⟩
def clause2854 : Clause snapshot :=
  ⟨(42, 17), "RTC17276.24.202623621", 6, "(1) Net business income of ",
   .amount "less than" 1000000, " for the taxable year.", by rfl⟩
def clause2855 : Clause snapshot :=
  ⟨(42, 17), "RTC17276.24.202623621", 7, "(2) Modified adjusted gross income of ",
   .amount "less than" 1000000, " for the taxable year.", by rfl⟩
def clause2856 : Clause snapshot :=
  ⟨(44, 3), "RTC17502.19976047", 0, "(a) In addition to the application of Part II (commencing with Section 421) of Subchapter D of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to certain stock options, paragraphs (1), (2), and (3) of Section 421(a) of the Internal Revenue Code shall also apply to any California qualified stock option that is granted to an individual whose earned income from the corporation granting the California qualified stock option for the taxable year in which that option is exercised does ",
   .amount "not exceed" 40000, ".\n\t\t\t\t\t In the event that the option does not meet the necessary qualifications, the option shall be treated as a nonqualified stock option.", by rfl⟩
def clause2857 : Clause snapshot :=
  ⟨(44, 3), "RTC17502.19976047", 2, "(c) (1) This section shall apply only to those stock options that are issued on or after January 1, 1997, and before January 1, 2002, by a corporation to its employee and are exercised by the employee, while employed by the corporation that issued those stock options (or within three months thereof, or within one year thereof if permanently and totally disabled as defined in Section 22(e)(3) of the Internal Revenue Code), during the taxable year with\n\t\t\t\t\t respect to any class of shares, or combination thereof, issued by the corporation, to the extent that the number of shares transferable by the exercise of the options does not exceed a total of 1,000 and have a combined fair market value of ",
   .amount "less than" 100000, ". The combined fair market value of any stock shall be determined as of the time the option with respect to that stock is granted.", by rfl⟩
def clause2858 : Clause snapshot :=
  ⟨(47, 13), "RTC17935.20262325", 7, "(B) This subdivision shall become operative only for a taxable year in which any budget measure appropriates ",
   .amount "or more" 1, " to the Franchise Tax Board for the costs associated with administration of this subdivision.", by rfl⟩
def clause2859 : Clause snapshot :=
  ⟨(47, 16), "RTC17941.2026857", 13, "(C) “Small business” means a limited liability company with total income from all sources derived from, or\n\t\t\t\t\t\tattributable to, the state of ",
   .amount "or less" 250000, ".", by rfl⟩
def clause2860 : Clause snapshot :=
  ⟨(47, 16), "RTC17941.2026857", 16, "(B) This subdivision shall become operative only for a taxable year in which any budget measure appropriates ",
   .amount "or more" 1, " to the Franchise Tax Board for the costs associated with administration of this subdivision.", by rfl⟩
def clause2861 : Clause snapshot :=
  ⟨(47, 17), "RTC17942.20087636", 1, "(1) Nine hundred dollars ($900), if the total income from all sources derived from or attributable to this state for the taxable year is ",
   .amount "or more" 250000, ", but less than five hundred thousand\n\t\t\t\t\t dollars ($500,000).", by rfl⟩
def clause2862 : Clause snapshot :=
  ⟨(47, 17), "RTC17942.20087636", 2, "(2) Two thousand five hundred dollars ($2,500), if the total income from all sources derived from or attributable to this state for the taxable year is ",
   .amount "or more" 500000, ", but less than one million dollars ($1,000,000).", by rfl⟩
def clause2863 : Clause snapshot :=
  ⟨(47, 17), "RTC17942.20087636", 2, "(2) Two thousand five hundred dollars ($2,500), if the total income from all sources derived from or attributable to this state for the taxable year is five hundred thousand dollars ($500,000) or more, but ",
   .amount "less than" 1000000, ".", by rfl⟩
def clause2864 : Clause snapshot :=
  ⟨(47, 17), "RTC17942.20087636", 3, "(3) Six thousand dollars ($6,000), if the total income from all sources derived from or attributable to this state for the taxable year is ",
   .amount "or more" 1000000, ", but less than five million dollars ($5,000,000).", by rfl⟩
def clause2865 : Clause snapshot :=
  ⟨(47, 17), "RTC17942.20087636", 3, "(3) Six thousand dollars ($6,000), if the total income from all sources derived from or attributable to this state for the taxable year is one million dollars ($1,000,000) or more, but ",
   .amount "less than" 5000000, ".", by rfl⟩
def clause2866 : Clause snapshot :=
  ⟨(47, 17), "RTC17942.20087636", 4, "(4) Eleven thousand seven hundred ninety dollars ($11,790), if the total income from all sources derived from or attributable to this state for the taxable year is ",
   .amount "or more" 5000000, ".", by rfl⟩
def clause2867 : Clause snapshot :=
  ⟨(47, 23), "RTC17948.20262327", 8, "(B) This subdivision shall become operative only for a taxable year in which any budget measure appropriates ",
   .amount "or more" 1, " to the Franchise Tax Board for the costs associated with administration of this subdivision.", by rfl⟩
def clause2868 : Clause snapshot :=
  ⟨(48, 19), "RTC18031.5.202523158", 1, "(b) (1) (A) In the case of a taxpayer who is a head of household, a surviving spouse, or spouses filing a joint return, this section shall only apply to those taxpayers with adjusted gross income, as defined in Section 17072, of ",
   .amount "or more" 500000, " for the taxable year in which the exchange begins.", by rfl⟩
def clause2869 : Clause snapshot :=
  ⟨(48, 19), "RTC18031.5.202523158", 2, "(B) In the case of a taxpayer filing an individual return, this section shall only apply to those taxpayers with adjusted gross income, as defined in Section 17072, of ",
   .amount "or more" 250000, " for the taxable year in which the exchange begins.", by rfl⟩
def clause2870 : Clause snapshot :=
  ⟨(51, 2), "RTC185.198611104", 0, "(a) Any owner of eligible property who files on or before April 10, 1986, a claim for reassessment pursuant to the provisions of Section 170 based upon flood or storm damage occurring in February 1986 and amounting to ",
   .amount "or more" 10000, " under procedures set forth in subdivision (b) of Section 170, may apply to the county assessor to defer payment of the second installment of property taxes on the regular secured roll for the 1985–86 fiscal year with respect to that property which are due no later than April 10, 1986.  If a timely claim is filed, the payment shall be deferred without penalty or interest until the assessor has reassessed the property and a corrected bill prepared pursuant to the provisions of Section 170 has been issued to the property owner.  Taxes deferred pursuant to this section are due 30 days after the date the corrected tax bill is issued and if unpaid thereafter are delinquent as provided in Section 2610.5 and shall be subject to the penalty provided by law.", by rfl⟩
def clause2871 : Clause snapshot :=
  ⟨(51, 3), "RTC18501.201650102", 1, "(1) An adjusted gross\n\t\t\t\t\t\tincome from all sources ",
   .amount "in excess of" 8000, ", if single.", by rfl⟩
def clause2872 : Clause snapshot :=
  ⟨(51, 3), "RTC18501.201650102", 2, "(2) An adjusted gross income from all sources ",
   .amount "in excess of" 16000, ", if married or in a registered domestic partnership.", by rfl⟩
def clause2873 : Clause snapshot :=
  ⟨(51, 3), "RTC18501.201650102", 3, "(3) A gross income from all sources ",
   .amount "in excess of" 10000, ", if single, and twenty thousand dollars ($20,000), if married or in a registered domestic partnership, regardless of the amount of adjusted gross income.", by rfl⟩
def clause2874 : Clause snapshot :=
  ⟨(51, 3), "RTC18501.201650102", 5, "(b) If\n\t\t\t\t\t\tspouses have for the taxable year an adjusted gross income from all sources ",
   .amount "in excess of" 16000, " or a gross income from all sources in excess of twenty thousand dollars ($20,000), each spouse shall make a return or the income of each shall be included on a single joint return as otherwise provided in this article.", by rfl⟩
def clause2875 : Clause snapshot :=
  ⟨(51, 3), "RTC18501.201650102", 5, "(b) If\n\t\t\t\t\t\tspouses have for the taxable year an adjusted gross income from all sources in excess of sixteen thousand dollars ($16,000) or a gross income from all sources ",
   .amount "in excess of" 20000, ", each spouse shall make a return or the income of each shall be included on a single joint return as otherwise provided in this article.", by rfl⟩
def clause2876 : Clause snapshot :=
  ⟨(51, 4), "RTC18505.20008633", 1, "(a) Every individual having an adjusted gross income from all sources ",
   .amount "in excess of" 8000, ", if single.", by rfl⟩
def clause2877 : Clause snapshot :=
  ⟨(51, 4), "RTC18505.20008633", 2, "(b) Every individual having an adjusted gross income from all sources ",
   .amount "in excess of" 16000, ", if married.", by rfl⟩
def clause2878 : Clause snapshot :=
  ⟨(51, 4), "RTC18505.20008633", 3, "(c) Every individual having a gross income from all sources ",
   .amount "in excess of" 10000, ", if single, and twenty thousand dollars ($20,000), if married, regardless of the amount of adjusted gross income.", by rfl⟩
def clause2879 : Clause snapshot :=
  ⟨(51, 4), "RTC18505.20008633", 4, "(d) Every estate having a net income from all sources ",
   .amount "in excess of" 1000, ".", by rfl⟩
def clause2880 : Clause snapshot :=
  ⟨(51, 4), "RTC18505.20008633", 5, "(e) Every trust (not treated as a corporation under Section 23038) having a net income from all sources ",
   .amount "in excess of" 100, ".", by rfl⟩
def clause2881 : Clause snapshot :=
  ⟨(51, 4), "RTC18505.20008633", 6, "(f) Every estate or trust (not treated as a corporation under Section 23038) having a gross income from all sources ",
   .amount "in excess of" 10000, ", regardless of the amount of the net income.", by rfl⟩
def clause2882 : Clause snapshot :=
  ⟨(51, 7), "RTC18506.19933126", 0, "A trust that qualifies under Section 401(a) of the Internal Revenue Code and which is exempt is not required to file a return unless it changes the character of its organization, the purpose for which it was organized, or its method of operation or unless the trust has unrelated business taxable income. Where an exempt trust has unrelated business taxable income which ",
   .amount "exceeds" 1000, " it shall file a return, verified by an executive officer under penalties of perjury in the form prescribed by the Franchise Tax\n\t\t\t\t\t\tBoard on or before the 15th day of the fourth month following the close of the taxable year.", by rfl⟩
def clause2883 : Clause snapshot :=
  ⟨(51, 17), "RTC18528.20008637", 2, "(2) Where one spouse filed a separate return prior to the making of the joint return, and the other spouse had ",
   .amount "or less" 8000, " of adjusted gross income from all sources and ten thousand dollars ($10,000) or less of gross income from all sources for the taxable year, on the date of the filing of the separate return (but not earlier than the last date prescribed by this part for the filing of the separate return).", by rfl⟩
def clause2884 : Clause snapshot :=
  ⟨(51, 17), "RTC18528.20008637", 2, "(2) Where one spouse filed a separate return prior to the making of the joint return, and the other spouse had eight thousand dollars ($8,000) or less of adjusted gross income from all sources and ",
   .amount "or less" 10000, " of gross income from all sources for the taxable year, on the date of the filing of the separate return (but not earlier than the last date prescribed by this part for the filing of the separate return).", by rfl⟩
def clause2885 : Clause snapshot :=
  ⟨(51, 17), "RTC18528.20008637", 3, "(3) Where only one spouse filed a separate return prior to the making of a joint return and the other spouse had an adjusted gross income from all sources ",
   .amount "in excess of" 8000, " or a gross income from all sources in excess of ten thousand dollars ($10,000) for the taxable year, on the date of the filing of the joint return.", by rfl⟩
def clause2886 : Clause snapshot :=
  ⟨(51, 17), "RTC18528.20008637", 3, "(3) Where only one spouse filed a separate return prior to the making of a joint return and the other spouse had an adjusted gross income from all sources in excess of eight thousand dollars ($8,000) or a gross income from all sources ",
   .amount "in excess of" 10000, " for the taxable year, on the date of the filing of the joint return.", by rfl⟩
def clause2887 : Clause snapshot :=
  ⟨(53, 6), "RTC18631.7.202523165", 0, "(a) Any check casher engaged in the trade or business of cashing checks that, in the course of that trade or business, cashes checks other than one-party checks, payroll checks, or government checks totaling ",
   .amount "more than" 10000, " in one transaction or two or more transactions for the same person within the calendar year, shall file an informational return with the Franchise Tax Board with respect to that transaction or transactions.", by rfl⟩
def clause2888 : Clause snapshot :=
  ⟨(53, 6), "RTC18631.7.202523165", 12, "(2) If the failure was willful, the person, upon conviction, shall be punished by a fine of ",
   .amount "not more than" 25000, " or, in the case of a corporation, not more than one hundred thousand dollars ($100,000), by imprisonment in a county jail for not more than one year, by imprisonment pursuant to subdivision (h) of Section 1170 of the Penal Code, or by both that fine and imprisonment, together with the costs of prosecution.", by rfl⟩
def clause2889 : Clause snapshot :=
  ⟨(53, 6), "RTC18631.7.202523165", 12, "(2) If the failure was willful, the person, upon conviction, shall be punished by a fine of not more than twenty-five thousand dollars ($25,000) or, in the case of a corporation, ",
   .amount "not more than" 100000, ", by imprisonment in a county jail for not more than one year, by imprisonment pursuant to subdivision (h) of Section 1170 of the Penal Code, or by both that fine and imprisonment, together with the costs of prosecution.", by rfl⟩
def clause2890 : Clause snapshot :=
  ⟨(53, 12), "RTC18639.2011296276", 1, "(A) Every person who makes payments of\n\t\t\t\t\t\texempt-interest dividends, as described in Section 852(b)(5) of the Internal Revenue Code, that are not exempt-interest dividends, as described in Section 17145 of this code, aggregating ",
   .amount "or more" 10, " to any person, other than to any person described in paragraph (2), during any calendar year.", by rfl⟩
def clause2891 : Clause snapshot :=
  ⟨(53, 12), "RTC18639.2011296276", 2, "(B) Every person who receives payments of interest as a nominee and who makes payments aggregating ",
   .amount "or more" 10, " during any calendar year to any other person, other than to any person described in paragraph (2), with respect to the interest so received. For purposes of this paragraph, “interest” is limited to interest on any obligation if the interest is exempt from tax under Section 103(a) of the Internal Revenue Code or if the interest is exempt from tax, without regard to the identity of the holder, under any other provision of Title 26 of the United States Code, but which is not exempt from income tax under Part 10 (commencing\n\t\t\t\t\t\twith Section 17001).", by rfl⟩
def clause2892 : Clause snapshot :=
  ⟨(53, 13), "RTC18640.19976002", 1, "(1) The name and address of each patron to whom it has made those allocations amounting to ",
   .amount "or more" 100, " during the calendar year.", by rfl⟩
def clause2893 : Clause snapshot :=
  ⟨(53, 21), "RTC18662.2021661", 21, "(A) No transferee is required to withhold any amount under this subdivision unless the sales price of the California real property conveyed ",
   .amount "exceeds" 100000, ".", by rfl⟩
def clause2894 : Clause snapshot :=
  ⟨(53, 21), "RTC18662.2021661", 47, "(D) In a case where the real estate escrow person provides “assistance” in complying with the withholding requirements of this subdivision, it shall be unlawful for the real estate escrow person to charge any customer a fee that ",
   .amount "exceeds" 45, ".", by rfl⟩
def clause2895 : Clause snapshot :=
  ⟨(54, 3), "RTC18668.20083054", 13, "1. The sales price of the California real property conveyed does ",
   .amount "not exceed" 100000, ",\n\t\t\t\t\t\tOR", by rfl⟩
def clause2896 : Clause snapshot :=
  ⟨(54, 5), "RTC18670.20053492", 7, "(2) If the value of the financial assets to be liquidated exceeds the tax liability, the taxpayer may,\n\t\t\t\t\t\t",
   .deadline false 60, " the service of the order to withhold upon the person, financial institution, or securities intermediary, instruct the person, financial institution, or securities intermediary as to which financial assets are to be sold to satisfy the tax liability. If the taxpayer does not provide instructions for liquidation, the person, financial institution, or securities intermediary shall liquidate the financial assets in a commercially reasonable manner and in an amount sufficient to cover the tax liability, and any reasonable commissions or fees, or both, which are charged in the normal course of business, beginning with the financial assets purchased most recently.", by rfl⟩
def clause2897 : Clause snapshot :=
  ⟨(54, 10), "RTC18674.19933126", 1, "(b) In the case of a deposit account or accounts for which this notice to withhold applies, the depository institution shall send a notice by first-class mail to each person named on the account or accounts included in the notice from the Franchise Tax Board, provided that a current address for each person is available to the institution. This notice shall inform each person as to the reason for the hold placed on\n\t\t\t\t\t\tthe account or accounts, the amount subject to being withheld, and the date by which this amount is to be remitted to the Franchise Tax Board. An institution may assess the account or accounts of each person receiving this notice a reasonable service charge ",
   .amount "not to exceed" 3, ".", by rfl⟩
def clause2898 : Clause snapshot :=
  ⟨(54, 16), "RTC18700.2025992", 4, "(e) When another voluntary contribution designation is removed from the tax return, or as soon as space is available, whichever occurs first, the Franchise Tax Board shall revise the form of the tax return to include a space labeled the “Parkinson’s Disease Research Voluntary Tax Contribution Fund” to allow for the designation provided. The form shall include in the instruction information that the contribution may be in the amount of ",
   .amount "or more" 1, " and that the contribution shall be used to support the Richard Paul Hemann Parkinson’s Disease\n\t\t\t\t\t\t  Program established pursuant to Chapter 1.6 (commencing with Section 103870) of Part 2 of Division 102 of the Health and Safety Code.", by rfl⟩
def clause2899 : Clause snapshot :=
  ⟨(54, 20), "RTC18720.2025632", 4, "(e) When another voluntary contribution designation is removed from the tax return, or as soon as space is available, whichever occurs first,\n\t\t\t\t\t\t  the Franchise Tax Board shall revise the forms of the return to include a space labeled the “California Pediatric Cancer Research Voluntary Tax Contribution Fund” to allow for the designation permitted under subdivision (a). The forms shall also include in the instructions information that the contribution may be in the amount of ",
   .amount "or more" 1, " and that the contribution shall be used to support research relating to the cure, screening, and treatment of pediatric cancers.", by rfl⟩
def clause2900 : Clause snapshot :=
  ⟨(55, 0), "RTC18730.2023891", 3, "(d) The Franchise Tax Board shall revise the form of the return for taxable years 2017 to 2030, inclusive, to include a space labeled “California Senior Citizen Advocacy Voluntary Tax Contribution Fund” to allow for the designation permitted under subdivision (a). The form shall also include in the instructions information that the contribution may be in the amount of ",
   .amount "or more" 1, " and that the contribution shall be used to conduct the sessions of the California Senior Legislature and to support its ongoing activities on behalf of older persons.", by rfl⟩
def clause2901 : Clause snapshot :=
  ⟨(55, 8), "RTC18745.20175191", 3, "(d) The Franchise Tax Board shall revise the form of the return to include a space labeled the “Protect Our Coast and Oceans Voluntary Tax Contribution Fund” to allow for the designation permitted under subdivision (a). The form shall\n\t\t\t\t\t\talso include in the instructions information that the contribution may be in the amount of ",
   .amount "or more" 1, " and that the contribution shall be used for grants and programs that preserve, protect, or enhance coastal resources and promote coastal and marine educational activities for underserved communities.", by rfl⟩
def clause2902 : Clause snapshot :=
  ⟨(55, 14), "RTC18749.20243605", 4, "(e) When another voluntary contribution designation is removed from the tax return, or as soon as space is available, whichever occurs\n\t\t\t\t\t\tfirst, the Franchise Tax Board shall revise the form of the tax return to include a space labeled the “Native California Wildlife Rehabilitation Voluntary Tax Contribution Fund” to allow for the designation provided. The form shall include in the instruction information that the contribution may be in the amount of ",
   .amount "or more" 1, " and that the contribution shall be used to support the rehabilitation of injured, sick, or orphaned native wildlife and for wildlife conservation education.", by rfl⟩
def clause2903 : Clause snapshot :=
  ⟨(55, 18), "RTC18763.20182992", 3, "(d) The Franchise Tax Board shall revise the forms of the return to include a space labeled the “Alzheimer’s Disease and Related Dementia Voluntary Tax Contribution Fund” to allow for the designation permitted under subdivision (a). The forms shall also include in the instructions information that the contribution may be in the amount of ",
   .amount "or more" 1, " and that the contribution shall be\n\t\t\t\t\t\tused to conduct research relating to the cure and treatment of Alzheimer’s disease.", by rfl⟩
def clause2904 : Clause snapshot :=
  ⟨(56, 3), "RTC18793.20174271", 3, "(d) The Franchise Tax Board shall revise the forms of the return to include a space labeled the “California Breast Cancer Research Voluntary Tax Contribution Fund” to allow for the designation permitted. The forms shall also include in the instructions information that the contribution may be in the amount of ",
   .amount "or more" 1, " and that the contribution shall be used\n\t\t\t\t\t\tto conduct research relating to the cure, screening, and treatment of breast cancer.", by rfl⟩
def clause2905 : Clause snapshot :=
  ⟨(56, 9), "RTC18801.20201733", 4, "(e) The Franchise Tax Board shall revise the forms of the return to include a space labeled the\n\t\t\t\t\t\t“California Firefighters’ Memorial Voluntary Tax Contribution Fund” to allow for the designation permitted. The forms shall also include in the instructions information that the contribution may be in the amount of ",
   .amount "or more" 1, " and that the contribution shall be used to construct and maintain a memorial to California firefighters on the grounds of the State Capitol.", by rfl⟩
def clause2906 : Clause snapshot :=
  ⟨(56, 13), "RTC18805.20201738", 4, "(e) The Franchise Tax Board shall revise the forms of the return to include a space labeled the “California Peace Officer Memorial Foundation\n\t\t\t\t\t\tVoluntary Tax Contribution Fund” to allow for the designation permitted. The forms shall also include in the instructions information that the contribution may be in the amount of ",
   .amount "or more" 1, " and that the contribution shall be used to build and maintain the California Peace Officers’ Memorial in Sacramento, California, and for activities performed by the California Peace Officers Memorial Foundation, Inc. in support of families of slain peace officers.", by rfl⟩
def clause2907 : Clause snapshot :=
  ⟨(56, 17), "RTC18851.20177232", 3, "(d) The Franchise Tax Board shall revise the form of the return to include a space labeled the “Emergency Food for Families Voluntary Tax Contribution Fund” to allow for the designation permitted. The form shall also include in the instructions information that the contribution may be in the amount of ",
   .amount "or more" 1, " and that the contribution shall be used for the Emergency Food Assistance\n\t\t\t\t\t\tProgram.", by rfl⟩
def clause2908 : Clause snapshot :=
  ⟨(57, 0), "RTC18857.2021611", 3, "(d) The Franchise Tax Board shall revise the form of the return to include a space labeled the “Mental Health Crisis Prevention Voluntary Tax Contribution Fund” to allow for the designation permitted. The form shall also include in the instructions information that the contribution may be in the amount of ",
   .amount "or more" 1, " and that the contribution shall be used to fund the Crisis Intervention Team program that trains peace officers to assist, and engage safely with, persons living with mental illness.", by rfl⟩
def clause2909 : Clause snapshot :=
  ⟨(57, 2), "RTC18861.20174275", 4, "(e) The Franchise Tax Board shall revise the\n\t\t\t\t\t\tforms of the return to include a space labeled the “California Cancer Research Voluntary Tax Contribution Fund” to allow for the designation permitted under subdivision (a). The forms shall also include in the instructions information that the contribution may be in the amount of ",
   .amount "or more" 1, " and that the contribution shall be used to conduct research relating to the causes, detection, and prevention of cancer, to expand community-based education on cancer, and to provide prevention and awareness activities for communities that are disproportionately at risk or afflicted by cancer.", by rfl⟩
def clause2910 : Clause snapshot :=
  ⟨(57, 9), "RTC18874.201725219", 1, "(1) The minimum contribution amount requirement for the 2017 calendar year is ",
   .amount "equal to" 0, ".", by rfl⟩
def clause2911 : Clause snapshot :=
  ⟨(57, 11), "RTC18882.20232651", 3, "(d) The Franchise Tax Board shall revise the form of the return to include a space labeled the “California ALS Research Network Voluntary Tax Contribution Fund” to allow for the designation permitted. The form shall also include in the instructions information that the contribution may be in the amount of ",
   .amount "or more" 1, " and that the contribution shall be used to support the collaboration of clinicians, scientists, and academic and industry research organizations relating to the cure, screening, and treatment of ALS.", by rfl⟩
def clause2912 : Clause snapshot :=
  ⟨(57, 15), "RTC18895.2021962", 4, "(e) The Franchise Tax Board shall revise the form of the return to include a space labeled “School Supplies for Homeless Children Voluntary Tax Contribution Fund” to allow for the designation permitted under subdivision (a). The form shall also include in the instructions information that the contribution may be in the amount of ",
   .amount "or more" 1, " and that the contribution shall be used to provide school supplies for homeless children.", by rfl⟩
def clause2913 : Clause snapshot :=
  ⟨(57, 20), "RTC18900.1.20125334", 6, "(g) The Franchise Tax Board shall revise the form of the return to include a space labeled the “State Parks Protection Fund/Parks Pass Purchase” to allow for the designation permitted under subdivision (a). The form shall also include in the instructions information that the contribution may be in the amount of ",
   .amount "or more" 1, " and that if the contribution amount is equal to or exceeds the price of a single state parks day use annual pass, as determined by the Department of Parks and Recreation, the taxpayer will be entitled to a single state parks day use annual pass from the Department of Parks and Recreation. The instructions shall also include information indicating that the contribution shall be used by the Department of Parks and Recreation to cover the costs of the issuance of state parks day use annual passes to individual taxpayers who made a designation for that purpose pursuant to this section, and for purposes related to the protection and preservation of state parks.", by rfl⟩
def clause2914 : Clause snapshot :=
  ⟨(58, 2), "RTC18901.9.20242341", 3, "(d) When another voluntary contribution designation is removed from the tax return, or as soon as space is available, whichever occurs first, the Franchise Tax Board shall revise the form of the return to include a space labeled the “Prevention of Animal Homelessness and Cruelty Voluntary Tax Contribution Fund” to allow for the designation permitted. The form shall also include in the instructions information that the contribution may be in the amount of ",
   .amount "or more" 1, " and that the contribution shall be used to fund programs designed to prevent and eliminate cat and dog homelessness, including spay and neuter programs.", by rfl⟩
def clause2915 : Clause snapshot :=
  ⟨(58, 10), "RTC19006.201650107", 7, "(D) Shall not be effective if the gross income reportable on the return ",
   .amount "exceeds" 150000, " or the amount of tax liability the spouse is relieved of exceeds seven thousand five hundred dollars ($7,500), unless a tax revision clearance certificate is obtained from the Franchise Tax Board and filed with the court.", by rfl⟩
def clause2916 : Clause snapshot :=
  ⟨(58, 10), "RTC19006.201650107", 7, "(D) Shall not be effective if the gross income reportable on the return exceeds one hundred fifty thousand dollars ($150,000) or the amount of tax liability the spouse is relieved of ",
   .amount "exceeds" 7500, ", unless a tax revision clearance certificate is obtained from the Franchise Tax Board and filed with the court.", by rfl⟩
def clause2917 : Clause snapshot :=
  ⟨(58, 12), "RTC19008.20232091", 2, "(1) The aggregate amount of the liability (determined without regard to interest, penalties, additions to the tax, and additional amounts) does ",
   .amount "not exceed" 25000, ".", by rfl⟩
def clause2918 : Clause snapshot :=
  ⟨(58, 15), "RTC19011.20008629", 1, "(1) With respect to any corporation, any installment payment of estimated tax made pursuant to Section 19025 or the payment made pursuant to Section 18604 with regard to an\n\t\t\t\t\t\textension of time to file ",
   .amount "exceeds" 50000, " in any taxable year beginning on or after January 1, 1991, or exceeds twenty thousand dollars ($20,000) in any taxable year beginning on or after January 1, 1995.", by rfl⟩
def clause2919 : Clause snapshot :=
  ⟨(58, 15), "RTC19011.20008629", 1, "(1) With respect to any corporation, any installment payment of estimated tax made pursuant to Section 19025 or the payment made pursuant to Section 18604 with regard to an\n\t\t\t\t\t\textension of time to file exceeds fifty thousand dollars ($50,000) in any taxable year beginning on or after January 1, 1991, or ",
   .amount "exceeds" 20000, " in any taxable year beginning on or after January 1, 1995.", by rfl⟩
def clause2920 : Clause snapshot :=
  ⟨(58, 15), "RTC19011.20008629", 2, "(2) With respect to any corporation, the total tax liability ",
   .amount "exceeds" 200000, " in any taxable year beginning on or after January 1, 1991, or exceeds eighty thousand dollars ($80,000) in any taxable year beginning on or after January 1, 1995. For purposes of this section, total tax liability shall be the total tax liability as shown on the original return, after any adjustment made pursuant to Section 19051.", by rfl⟩
def clause2921 : Clause snapshot :=
  ⟨(58, 15), "RTC19011.20008629", 2, "(2) With respect to any corporation, the total tax liability exceeds two hundred thousand dollars ($200,000) in any taxable year beginning on or after January 1, 1991, or ",
   .amount "exceeds" 80000, " in any taxable year beginning on or after January 1, 1995. For purposes of this section, total tax liability shall be the total tax liability as shown on the original return, after any adjustment made pursuant to Section 19051.", by rfl⟩
def clause2922 : Clause snapshot :=
  ⟨(58, 16), "RTC19011.5.200875167", 1, "(1) Any installment payment of estimated tax made pursuant to this part ",
   .amount "in excess of" 20000, ", or any payment\n\t\t\t\t\t\tmade pursuant to Section 18567 with regard to an extension of time to file that exceeds twenty thousand dollars ($20,000), for any taxable year beginning on or after January 1, 2009.", by rfl⟩
def clause2923 : Clause snapshot :=
  ⟨(58, 16), "RTC19011.5.200875167", 1, "(1) Any installment payment of estimated tax made pursuant to this part in excess of twenty thousand dollars ($20,000), or any payment\n\t\t\t\t\t\tmade pursuant to Section 18567 with regard to an extension of time to file that ",
   .amount "exceeds" 20000, ", for any taxable year beginning on or after January 1, 2009.", by rfl⟩
def clause2924 : Clause snapshot :=
  ⟨(58, 16), "RTC19011.5.200875167", 2, "(2) The total tax liability ",
   .amount "exceeds" 80000, " in any taxable year beginning on or after January 1, 2009. For purposes of this section, total tax liability shall be the total tax liability as shown on the original return, after any adjustment made pursuant to Section 19051.", by rfl⟩
def clause2925 : Clause snapshot :=
  ⟨(59, 4), "RTC19041.199993111", 0, "(a) ",
   .deadline true 60, " the mailing of each notice of proposed deficiency assessment the taxpayer may file with the Franchise Tax Board a written protest against the proposed deficiency assessment, specifying in the protest the grounds upon which it is based.", by rfl⟩
def clause2926 : Clause snapshot :=
  ⟨(60, 13), "RTC19084.199993116", 4, "(2) ",
   .deadline true 30, " the day on which the taxpayer is furnished the written statement described in paragraph (1), or within 30 days after the last day of the period within which the statement is required to be furnished, the taxpayer may petition the Franchise Tax Board to review whether its finding pursuant to Section 19081 or 19082 is reasonable under the circumstances, specifying\n\t\t\t\t\t\tthe grounds on which the petition is based. The filing of a petition for review shall not operate to stay collection. Collection may be stayed only as provided in Section 19083. A petition filed pursuant to this paragraph shall also be considered a protest filed pursuant to Section 19041 against the proposed additional tax.", by rfl⟩
def clause2927 : Clause snapshot :=
  ⟨(60, 13), "RTC19084.199993116", 4, "(2) Within 30 days after the day on which the taxpayer is furnished the written statement described in paragraph (1), or ",
   .deadline false 30, " the last day of the period within which the statement is required to be furnished, the taxpayer may petition the Franchise Tax Board to review whether its finding pursuant to Section 19081 or 19082 is reasonable under the circumstances, specifying\n\t\t\t\t\t\tthe grounds on which the petition is based. The filing of a petition for review shall not operate to stay collection. Collection may be stayed only as provided in Section 19083. A petition filed pursuant to this paragraph shall also be considered a protest filed pursuant to Section 19041 against the proposed additional tax.", by rfl⟩
def clause2928 : Clause snapshot :=
  ⟨(60, 13), "RTC19084.199993116", 9, "(b) (1) ",
   .deadline true 60, " the earlier of the following days, the taxpayer may appeal the determination to the State Board of Equalization in the manner provided in Section 19085:", by rfl⟩
def clause2929 : Clause snapshot :=
  ⟨(60, 13), "RTC19084.199993116", 13, "(3) ",
   .deadline true 60, " an appeal is filed under paragraph (1), the board shall determine whether the issuance of notice and demand under Section 19081 or 19082 is reasonable under the circumstances. The burden of proof with respect to whether a jeopardy exists as to collection or an assessment is upon the Franchise Tax Board.", by rfl⟩
def clause2930 : Clause snapshot :=
  ⟨(60, 13), "RTC19084.199993116", 17, "(c) (1) ",
   .deadline true 60, " the earlier of the following days, either party may bring a civil action against the other in superior court for a judicial determination as to whether or not the issuance of the notice and demand under Section 19081 or 19082 is reasonable under the circumstances:", by rfl⟩
def clause2931 : Clause snapshot :=
  ⟨(60, 13), "RTC19084.199993116", 21, "(3) ",
   .deadline true 60, " proper service is made, the superior court shall determine whether the issuance of notice and demand under Section 19081 or 19082 is reasonable under the circumstances. The burden of proof with respect to whether a jeopardy exists as to collection or an\n\t\t\t\t\t\tassessment is upon the Franchise Tax Board.", by rfl⟩
def clause2932 : Clause snapshot :=
  ⟨(60, 22), "RTC19093.19933126", 0, "(a) If the individual who is in physical possession of cash ",
   .amount "in excess of" 10000, " does not claim that cash in any of the capacities specified in paragraphs (1) and (2), then for purposes of Sections 19081 and 19082, it shall be presumed that the cash represents gross income of a single individual for the taxable year in which the possession occurs, and that the collection of tax will be jeopardized by delay:", by rfl⟩
def clause2933 : Clause snapshot :=
  ⟨(60, 23), "RTC191.198611107", 0, "Each eligible county may adopt an ordinance to permit the deferral of unpaid nondelinquent supplemental roll taxes on eligible property reassessed pursuant to Chapter 3.5 (commencing with Section 75) of Part 0.5 which has sustained ",
   .amount "or more" 10000, " in damage as the result of floods or storms occurring in February 1986 if the owner files a claim for deferral on or before April 10, 1986, with the assessor. The corrected supplemental bill shall be due on the last day of the month following the month in which the corrected bill is mailed or the delinquent date of the second installment of the original bill, whichever is later.", by rfl⟩
def clause2934 : Clause snapshot :=
  ⟨(61, 10), "RTC19116.2011144", 22, "(f) For notices sent after January 1, 2004, this section does not apply to taxpayers with taxable income ",
   .amount "greater than" 200000, " that have been contacted by the Franchise Tax Board regarding the use of a potentially\n\t\t\t\t\t\tabusive tax shelter as defined by Section 19777, as added by Chapter 656 of the Statutes of 2003 and amended by Section 331 of Chapter 183 of the Statutes of 2004.", by rfl⟩
def clause2935 : Clause snapshot :=
  ⟨(61, 19), "RTC19135.20123133", 0, "(a) (1) The Franchise Tax Board shall impose a penalty of two thousand dollars ($2,000) per taxable year whenever an entity described in paragraph (2) is doing business in this state, within the meaning of Section 23101, and fails to make and file a return as required by this part, ",
   .deadline false 60, " the Franchise Tax Board sends the taxpayer a notice and demand to file the\n\t\t\t\t\t\trequired tax return, unless the failure is due to reasonable cause and not willful neglect.", by rfl⟩
def clause2936 : Clause snapshot :=
  ⟨(62, 0), "RTC19136.2025737", 3, "(2) An addition to tax shall not be imposed under this section if the tax imposed under Section 17041 or 17048 and the tax imposed under Section 17062 for the preceding\n\t\t\t\t  taxable year, minus the sum of any credits against the tax provided by Part 10 (commencing with Section 17001) or this part, or the tax computed under Section 17041 or 17048 upon the estimated income for the taxable year, minus the sum of any credits against the tax provided by Part 10 (commencing with Section 17001) or this part, is ",
   .amount "less than" 500, ", except in the case of a separate return filed by a married person the amount shall be less than two hundred fifty dollars ($250).", by rfl⟩
def clause2937 : Clause snapshot :=
  ⟨(62, 0), "RTC19136.2025737", 3, "(2) An addition to tax shall not be imposed under this section if the tax imposed under Section 17041 or 17048 and the tax imposed under Section 17062 for the preceding\n\t\t\t\t  taxable year, minus the sum of any credits against the tax provided by Part 10 (commencing with Section 17001) or this part, or the tax computed under Section 17041 or 17048 upon the estimated income for the taxable year, minus the sum of any credits against the tax provided by Part 10 (commencing with Section 17001) or this part, is less than five hundred dollars ($500), except in the case of a separate return filed by a married person the amount shall be ",
   .amount "less than" 250, ".", by rfl⟩
def clause2938 : Clause snapshot :=
  ⟨(62, 12), "RTC19147.200141", 32, "(b) (1) For purposes of this section, “large corporation” means any corporation if that corporation (or any predecessor corporation) had taxable income (computed without regard to net operating loss deductions) of ",
   .amount "or more" 1000000, " for any taxable year during the testing period.", by rfl⟩
def clause2939 : Clause snapshot :=
  ⟨(62, 21), "RTC19166.20101447", 4, "(1) If, ",
   .deadline false 30, " the day on which notice and demand of any penalty under Section 6694(a) or 6694(b) of the Internal Revenue Code is made\n\t\t\t\t\t\tagainst any person who is an income tax return preparer, that person pays an amount which is not less than 15 percent of the amount of that penalty and files a claim for refund of the amount so paid, no levy or proceeding in court for the collection of the remainder of that penalty shall be made, begun, or prosecuted until the final resolution of a proceeding begun as provided in paragraph (2). Notwithstanding Section 19381, the beginning of that proceeding or levy during the time that prohibition is in force may be enjoined in a proceeding in the superior court. Nothing in this paragraph shall be construed to prohibit any counterclaim for the remainder of that penalty in a proceeding begun as provided in paragraph (2).", by rfl⟩
def clause2940 : Clause snapshot :=
  ⟨(62, 21), "RTC19166.20101447", 5, "(2) If, ",
   .deadline false 30, " the day on which a claim for refund of any partial payment of any penalty under Section 6694(a) or 6694(b) of the Internal Revenue Code is denied (or, if earlier, within 30 days after the expiration\n\t\t\t\t\t\tof six months after the day on which the claim for refund has been filed), the income tax return preparer fails to begin a proceeding in the superior court for the determination of his or her liability for that penalty, paragraph (1) shall cease to apply with respect to that penalty, effective on the day following the close of the applicable 30-day period referred to in this paragraph.", by rfl⟩
def clause2941 : Clause snapshot :=
  ⟨(62, 21), "RTC19166.20101447", 5, "(2) If, within 30 days after the day on which a claim for refund of any partial payment of any penalty under Section 6694(a) or 6694(b) of the Internal Revenue Code is denied (or, if earlier, ",
   .deadline false 30, " the expiration\n\t\t\t\t\t\tof six months after the day on which the claim for refund has been filed), the income tax return preparer fails to begin a proceeding in the superior court for the determination of his or her liability for that penalty, paragraph (1) shall cease to apply with respect to that penalty, effective on the day following the close of the applicable 30-day period referred to in this paragraph.", by rfl⟩
def clause2942 : Clause snapshot :=
  ⟨(63, 10), "RTC19179.20101450", 7, "(E) By substituting the phrase “If the Franchise Tax Board provides a person with notice that a submission is a specified frivolous submission and the person withdraws that submission ",
   .deadline false 30, " the notice, the penalty imposed under Section 6702(b)(1) of the Internal Revenue Code does not apply with respect to that\n\t\t\t\t\t\tsubmission” for the phrase “If the Secretary provides a person with notice that a submission is a specified frivolous submission and such person withdraws such submission within 30 days after such notice, the penalty imposed under paragraph (1) shall not apply with respect to such submission.”", by rfl⟩
def clause2943 : Clause snapshot :=
  ⟨(63, 10), "RTC19179.20101450", 7, "(E) By substituting the phrase “If the Franchise Tax Board provides a person with notice that a submission is a specified frivolous submission and the person withdraws that submission within 30 days after the notice, the penalty imposed under Section 6702(b)(1) of the Internal Revenue Code does not apply with respect to that\n\t\t\t\t\t\tsubmission” for the phrase “If the Secretary provides a person with notice that a submission is a specified frivolous submission and such person withdraws such submission ",
   .deadline false 30, " such notice, the penalty imposed under paragraph (1) shall not apply with respect to such submission.”", by rfl⟩
def clause2944 : Clause snapshot :=
  ⟨(63, 11), "RTC19180.20023746", 2, "(c) (1) If, ",
   .deadline false 30, " the day on which notice and demand of any penalty under Section 19177 or 19178 is made against any person, that person pays an amount which is not less than 15 percent of the amount of that penalty and files a claim for refund of the amount so paid, no levy or proceeding in court for the collection of the remainder of that penalty shall be made, begun, or prosecuted until the final resolution of a proceeding begun as provided in paragraph (2). Notwithstanding Section 19381, the beginning of that proceeding or levy during the time that prohibition is in force may be enjoined by a proceeding in the superior court. Nothing in this paragraph shall be construed to prohibit any counterclaim for the remainder of that penalty in a proceeding begun as provided in paragraph (2).", by rfl⟩
def clause2945 : Clause snapshot :=
  ⟨(63, 11), "RTC19180.20023746", 3, "(2) If, ",
   .deadline false 30, " the day on which the claim for refund of any partial payment of any penalty under\n\t\t\t\t\t\tSection 19177 or 19178 is denied (or, if earlier, within 30 days after the expiration of six months after the day on which a claim for refund was filed), the person fails to begin a proceeding in the superior court for the determination of the liability for that penalty, paragraph (1) shall cease to apply with respect to that penalty, effective on the day following the close of the applicable 30-day period referred to in this paragraph.", by rfl⟩
def clause2946 : Clause snapshot :=
  ⟨(63, 11), "RTC19180.20023746", 3, "(2) If, within 30 days after the day on which the claim for refund of any partial payment of any penalty under\n\t\t\t\t\t\tSection 19177 or 19178 is denied (or, if earlier, ",
   .deadline false 30, " the expiration of six months after the day on which a claim for refund was filed), the person fails to begin a proceeding in the superior court for the determination of the liability for that penalty, paragraph (1) shall cease to apply with respect to that penalty, effective on the day following the close of the applicable 30-day period referred to in this paragraph.", by rfl⟩
def clause2947 : Clause snapshot :=
  ⟨(63, 15), "RTC19183.202523171", 1, "(2) Section 6721(e) of the Internal Revenue Code, relating to penalty in case of intentional disregard, is modified to the extent that the reference to Section 6041A(b) of the Internal Revenue Code, relating to direct sales of ",
   .amount "or more" 5000, ", does not apply.", by rfl⟩
def clause2948 : Clause snapshot :=
  ⟨(63, 15), "RTC19183.202523171", 3, "(2) Section 6722(c) of the Internal Revenue Code, relating to exception for de minimis failures, is modified to the extent that the references to Sections 6041A(b) and 6041A(e) of the Internal Revenue Code, relating to direct sales of ",
   .amount "or more" 5000, ", and statements to be furnished to persons with respect to whom information is required to be furnished, does not apply.", by rfl⟩
def clause2949 : Clause snapshot :=
  ⟨(63, 15), "RTC19183.202523171", 20, "(e) In the case of each failure to provide a written explanation as required by Section 402(f) of the Internal Revenue Code, relating to written explanation to recipients of distributions eligible for rollover treatment, at the time prescribed therefor, unless it is shown that the failure is due to reasonable cause and not to willful neglect, there shall be paid, on notice and demand of the Franchise Tax Board and in the same manner as tax, by the person failing to provide that written explanation, an amount ",
   .amount "equal to" 10, " for each failure, but the total amount imposed on that person for all those failures during any calendar year shall not exceed five thousand dollars ($5,000).", by rfl⟩
def clause2950 : Clause snapshot :=
  ⟨(63, 15), "RTC19183.202523171", 20, "(e) In the case of each failure to provide a written explanation as required by Section 402(f) of the Internal Revenue Code, relating to written explanation to recipients of distributions eligible for rollover treatment, at the time prescribed therefor, unless it is shown that the failure is due to reasonable cause and not to willful neglect, there shall be paid, on notice and demand of the Franchise Tax Board and in the same manner as tax, by the person failing to provide that written explanation, an amount equal to ten dollars ($10) for each failure, but the total amount imposed on that person for all those failures during any calendar year shall ",
   .amount "not exceed" 5000, ".", by rfl⟩
def clause2951 : Clause snapshot :=
  ⟨(64, 0), "RTC19195.2021615418", 0, "(a) Notwithstanding any other provision of law, including Section 7920.500 and Article 3 (commencing with Section 7928.200) of Chapter 14 of Part 5 of Division 10 of Title 1 of the Government Code, the Franchise Tax Board shall make available as a matter of public record at least twice each calendar year a list of the 500 largest tax delinquencies ",
   .amount "in excess of" 100000, " under Part 10 and Part 11 of this division. For purposes of compiling the list, a tax delinquency means the total amount owed by a taxpayer to the State of California for which a notice of state tax lien has been recorded in any county recorder’s office in this state, pursuant to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the\n\t\t\t\t\t\tGovernment Code.", by rfl⟩
def clause2952 : Clause snapshot :=
  ⟨(64, 0), "RTC19195.2021615418", 12, "(d) Prior to making a tax delinquency a matter of public\n\t\t\t\t\t\trecord as required by this section, the Franchise Tax Board shall provide a preliminary written notice to the person or persons liable for the tax by certified mail, return receipt requested. If ",
   .deadline false 30, " issuance of the notice, the person or persons do not remit the amount due or make arrangements with the Franchise Tax Board for payment of the amount due, the tax delinquency shall be included on the list.", by rfl⟩
def clause2953 : Clause snapshot :=
  ⟨(64, 15), "RTC19226.199993121", 6, "(c) If no request is made under subdivision (d), within the period prescribed, the Franchise Tax Board shall do\n\t\t\t\t\t\tboth of the following ",
   .deadline false 60, " the expiration of the period:", by rfl⟩
def clause2954 : Clause snapshot :=
  ⟨(64, 15), "RTC19226.199993121", 9, "(d) If a release is issued pursuant to this section, the owner may, ",
   .deadline false 60, " the day on which the release is issued, request the Franchise Tax Board as provided under subdivision (f) to determine whether the value of the interest of the state (if any) is less than the Franchise Tax Board’s prior determination of the value. No other action may be brought by the owner for a determination.", by rfl⟩
def clause2955 : Clause snapshot :=
  ⟨(64, 21), "RTC19236.200064717", 7, "(b) If the amount of the levy does ",
   .amount "not exceed" 5000, ", no levy may be issued on either of the following:", by rfl⟩
def clause2956 : Clause snapshot :=
  ⟨(65, 1), "RTC19254.20193837", 3, "(2) If any person, other than an organization\n\t\t\t\t\t\texempt from taxation under Section 23701, fails or refuses to make and file a tax return required by Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part, ",
   .deadline false 25, " formal legal demand to file the tax return is mailed to that person by the Franchise Tax Board, the Franchise Tax Board shall impose a filing enforcement cost recovery fee in the amount of:", by rfl⟩
def clause2957 : Clause snapshot :=
  ⟨(65, 8), "RTC19266.20132001", 18, "(g) Any financial institution that willfully fails to comply with the rules and regulations promulgated by the Franchise Tax Board for the administration of delinquent tax collections, unless it\n\t\t\t\t\t\tis shown to the satisfaction of the Franchise Tax Board that the failure is due to reasonable cause, shall be assessed a penalty upon notice and demand of the Franchise Tax Board and collected in the same manner as tax. The penalty imposed under this section shall be in an amount ",
   .amount "equal to" 50, " for each record not provided, but the total imposed on that financial institution for all such failures during any calendar year shall not exceed one hundred thousand dollars ($100,000).", by rfl⟩
def clause2958 : Clause snapshot :=
  ⟨(65, 8), "RTC19266.20132001", 18, "(g) Any financial institution that willfully fails to comply with the rules and regulations promulgated by the Franchise Tax Board for the administration of delinquent tax collections, unless it\n\t\t\t\t\t\tis shown to the satisfaction of the Franchise Tax Board that the failure is due to reasonable cause, shall be assessed a penalty upon notice and demand of the Franchise Tax Board and collected in the same manner as tax. The penalty imposed under this section shall be in an amount equal to fifty dollars ($50) for each record not provided, but the total imposed on that financial institution for all such failures during any calendar year shall ",
   .amount "not exceed" 100000, ".", by rfl⟩
def clause2959 : Clause snapshot :=
  ⟨(65, 8), "RTC19266.20132001", 32, "(2) For data matching costs of a financial institution, other than one-time startup costs, ",
   .amount "no more than" 250, " per calendar quarter.", by rfl⟩
def clause2960 : Clause snapshot :=
  ⟨(65, 9), "RTC19280.202125616", 0, "(a) (1) (A) Fines, monetary sanctions, state or local penalties, bail, forfeitures, restitution fines, restitution orders, or any other amounts imposed by a juvenile or superior court of the State of California or the Supreme Court of the State of California upon a person or any other entity, or any payment from the State Bar of California’s Client Security Fund that is part of a final determination from the Client Security Fund, that are due and payable in an amount totaling ",
   .amount "no less than" 100, ", in the aggregate, for criminal offenses, including all offenses involving a violation of the Vehicle Code, any amounts due pursuant to Section 903.1 of the Welfare and Institutions Code, and any amounts due pursuant to Section 6086.10, 6086.13, or 6140.5 of the Business and\n\t\t\t\t  Professions Code may, no sooner than 90 days after payment of that amount becomes delinquent, be referred by the juvenile or superior court, the county, the state, or the State Bar to the Franchise Tax Board for collection under guidelines prescribed by the Franchise Tax Board. Except as specified in subparagraph (B), the Department of Corrections and Rehabilitation or county may refer a restitution order to the Franchise Tax Board, in accordance with subparagraph (B) of paragraph (2), for any person subject to the restitution order who is or has been under the jurisdiction of the Department of Corrections and Rehabilitation or the county.", by rfl⟩
def clause2961 : Clause snapshot :=
  ⟨(65, 9), "RTC19280.202125616", 16, "(f) For amounts referred for collection under subdivision (a), interest shall accrue at the greater of the rate applicable to the amount due being collected or the rate provided under Section 19521. When notice of the amount due includes interest and is mailed to the debtor and the amount is paid ",
   .deadline false 15, " the date of notice, interest shall not be imposed for the period after the date of notice.", by rfl⟩
def clause2962 : Clause snapshot :=
  ⟨(65, 15), "RTC19287.20202115", 1, "(b) Unless an appeal is filed pursuant to Section 19288, ",
   .deadline false 90, " the issuance of the first notice, as provided in subdivision (a), the Franchise Tax Board shall issue a second notice of the imposition of a penalty for noncompliance under Title 21 (commencing with Section 100000) of the Government Code to an eligible employer.", by rfl⟩
def clause2963 : Clause snapshot :=
  ⟨(65, 15), "RTC19287.20202115", 2, "(c) If an appeal is filed\n\t\t\t\t\t\t  pursuant to Section 19288, ",
   .deadline false 90, " a determination by the Franchise Tax Board sustaining the penalty, the Franchise Tax Board shall issue a second notice of the imposition of a penalty for noncompliance under Title 21 (commencing with Section 100000) of the Government Code to an eligible employer.", by rfl⟩
def clause2964 : Clause snapshot :=
  ⟨(65, 16), "RTC19288.20202115", 0, "(a) ",
   .deadline true 90, " the issuance of the notice described in subdivision (a) of Section 19287, an eligible employer may appeal the imposition of a penalty for noncompliance under Title 21 (commencing with Section 100000) of the Government Code.", by rfl⟩
def clause2965 : Clause snapshot :=
  ⟨(65, 21), "RTC19294.202125617", 7, "(f) For amounts that CalOSBA provided to the Franchise Tax Board for collection under subdivision (b), interest shall accrue at the greater of the rate applicable to the amount due being collected or the rate provided under Section 19521. When notice of the amount due includes\n\t\t\t\t  interest and is mailed to the grantee and the amount is paid ",
   .deadline false 15, " the date of notice, interest shall not be imposed for the period after the date of notice.", by rfl⟩
def clause2966 : Clause snapshot :=
  ⟨(65, 22), "RTC19295.1.20227365", 8, "(f) For amounts that GO-Biz provided to the Franchise Tax Board for collection under subdivision (b), interest shall accrue at the greater of the rate applicable to the amount due being collected or the rate provided under Section 19521. When notice of the amount due includes interest and is mailed to the grantee and the amount is paid ",
   .deadline false 15, " the date of notice, interest shall not be imposed for the period after the date of notice.", by rfl⟩
def clause2967 : Clause snapshot :=
  ⟨(66, 2), "RTC19297.202125620", 4, "(e) For amounts that GO-Biz provided to the Franchise Tax Board for collection under subdivision (a), interest shall accrue at the greater of the rate applicable to the amount due being collected or the rate provided under Section 19521. When notice of the amount due includes interest and is mailed to the qualified grantee and the amount is paid ",
   .deadline false 15, " the date of notice, interest shall not be imposed for the period after the date of notice.", by rfl⟩
def clause2968 : Clause snapshot :=
  ⟨(66, 9), "RTC19307.19933126", 0, "For purposes of Section 19306, a return filed within four years from the last day prescribed for filing the return showing a credit allowable by Section 19002 or estimated tax paid pursuant to Section 19023, 19024, or 19136 in excess of the tax due, shall be considered a claim for refund of the excess if the amount thereof is ",
   .amount "more than" 1, ". No refund of tax withheld or estimated tax paid shall be allowed to an employee or taxpayer who fails to file a return for the taxable year in respect of which the tax withheld or\n\t\t\t\t\t\testimated tax was allowable as a credit.", by rfl⟩
def clause2969 : Clause snapshot :=
  ⟨(67, 6), "RTC19341.19933126", 0, "(a) Except as provided in subdivisions (b), (c), and (d), if any overpayment of tax is refunded or credited ",
   .deadline false 90, " the return is filed, or within 90 days after the last day prescribed for filing the return of tax (determined without regard to any extension of time for filing the return), whichever is later, no interest shall be allowed under Section 19340 on the overpayment.", by rfl⟩
def clause2970 : Clause snapshot :=
  ⟨(67, 6), "RTC19341.19933126", 0, "(a) Except as provided in subdivisions (b), (c), and (d), if any overpayment of tax is refunded or credited within 90 days after the return is filed, or ",
   .deadline false 90, " the last day prescribed for filing the return of tax (determined without regard to any extension of time for filing the return), whichever is later, no interest shall be allowed under Section 19340 on the overpayment.", by rfl⟩
def clause2971 : Clause snapshot :=
  ⟨(67, 6), "RTC19341.19933126", 2, "(b) In the case of returns which set forth no determination or amount of tax liability, or credits other than that allowed under Section 17053.5, and which are filed solely for the purpose of claiming the renter credit, no interest shall be allowed on refunds made within 90 days from the date on which the return is filed, or ",
   .deadline false 90, " the last day prescribed for filing the return, whichever is later. This subdivision applies only when communication with the claimant or other verification is necessary to determine entitlement to the claimed credit.", by rfl⟩
def clause2972 : Clause snapshot :=
  ⟨(67, 12), "RTC19347.19996052", 0, "",
   .deadline true 90, " the mailing of the notice of the Franchise Tax Board’s action disallowing interest upon any refund claim, or, in the case of an appeal to the board from the disallowance of interest on any refund claim, within the 90 days after the board’s determination (including the issuance of a decision, opinion, or dismissal) of the appeal becomes final pursuant to Section 19346, the taxpayer may bring an action against the Franchise Tax Board on the grounds set forth for interest in the claim for the recovery of the interest.", by rfl⟩
def clause2973 : Clause snapshot :=
  ⟨(67, 23), "RTC19365.20023532", 10, "(5) No\n\t\t\t\t\t\tapplication under subdivision (a) shall be allowed unless the amount to be transferred equals or ",
   .amount "exceeds" 500, ".", by rfl⟩
def clause2974 : Clause snapshot :=
  ⟨(68, 12), "RTC19384.19996053", 0, "The action provided by Section 19382 shall be filed within four years from the last date prescribed for filing the return or within one year from the date the tax was paid, or ",
   .deadline false 90, " (a) notice of action by the Franchise Tax Board upon any claim for refund, or (b) the determination (including the issuance of a decision, opinion, or dismissal) by the State Board of Equalization on an appeal from the action of the Franchise Tax Board on a claim for refund becomes final pursuant to Section 19334, whichever period expires the\n\t\t\t\t\t\tlater.", by rfl⟩
def clause2975 : Clause snapshot :=
  ⟨(69, 11), "RTC19442.20073091", 3, "(3) (A) A settlement of any civil tax matter in dispute involving a reduction of tax or penalties in settlement, the total of which reduction of tax and penalties in settlement does ",
   .amount "not exceed" 7500, ", may be approved by the executive officer and chief counsel, jointly. The executive officer shall notify the Franchise Tax Board, itself, of any settlement approved pursuant to this paragraph.", by rfl⟩
def clause2976 : Clause snapshot :=
  ⟨(69, 11), "RTC19442.20073091", 10, "(c) Whenever a reduction of tax or penalties or total tax and penalties in settlement ",
   .amount "in excess of" 500, " is approved pursuant to this section, there shall be placed on file in the office of the executive officer of the Franchise Tax Board a public record with respect to that settlement. The public record shall include all of the following information:", by rfl⟩
def clause2977 : Clause snapshot :=
  ⟨(69, 12), "RTC19443.20101453", 0, "(a) (1) The Executive Officer and Chief Counsel of the Franchise Tax Board, jointly, or their delegates, may compromise any final tax liability in which the reduction of tax is ",
   .amount "or less" 7500, ".", by rfl⟩
def clause2978 : Clause snapshot :=
  ⟨(69, 12), "RTC19443.20101453", 1, "(2) Except as provided in paragraph (3), the Franchise Tax Board, upon recommendation\n\t\t\t\t\t\tby its executive officer and chief counsel, jointly, may compromise a final tax liability involving a reduction in tax ",
   .amount "in excess of" 7500, ". Any recommendation for approval of an offer in compromise that is not either approved or disapproved by the Franchise Tax Board, itself, within 45 days of the submission of the recommendation shall be deemed approved.", by rfl⟩
def clause2979 : Clause snapshot :=
  ⟨(69, 12), "RTC19443.20101453", 2, "(3) The Franchise Tax Board, itself, may by resolution delegate to the executive officer and the chief counsel, jointly, the authority to compromise a final tax liability in which the reduction of tax is ",
   .amount "in excess of" 7500, " but less than ten thousand dollars ($10,000).", by rfl⟩
def clause2980 : Clause snapshot :=
  ⟨(69, 12), "RTC19443.20101453", 2, "(3) The Franchise Tax Board, itself, may by resolution delegate to the executive officer and the chief counsel, jointly, the authority to compromise a final tax liability in which the reduction of tax is in excess of seven thousand five hundred dollars ($7,500) but ",
   .amount "less than" 10000, ".", by rfl⟩
def clause2981 : Clause snapshot :=
  ⟨(69, 12), "RTC19443.20101453", 12, "(g) Whenever a compromise of tax or\n\t\t\t\t\t\tpenalties or total tax and penalties ",
   .amount "in excess of" 500, " is approved, there shall be placed on file for at least one year in the office of the Executive Officer of the Franchise Tax Board a public record with respect to that compromise. The public record shall include all of the following information:", by rfl⟩
def clause2982 : Clause snapshot :=
  ⟨(69, 12), "RTC19443.20101453", 24, "(B) File subsequent required returns and pay subsequent final tax liabilities ",
   .deadline false 20, " the Franchise Tax Board issues notice and demand to the person stating that the continued failure to file or pay the tax may result in rescission of the compromise.", by rfl⟩
def clause2983 : Clause snapshot :=
  ⟨(69, 16), "RTC195.102.20068963", 0, "After the county auditor of an eligible county, as described in Section 195.101, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days.", by rfl⟩
def clause2984 : Clause snapshot :=
  ⟨(69, 19), "RTC195.105.20068973", 0, "After the county auditor of an eligible county, as described in Section 195.104, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days.", by rfl⟩
def clause2985 : Clause snapshot :=
  ⟨(69, 22), "RTC195.108.20072242", 0, "After the county auditor of the eligible county, as described in Section 195.107, has made the applicable certification to the Director of Finance pursuant to that section, the director shall ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days.", by rfl⟩
def clause2986 : Clause snapshot :=
  ⟨(70, 1), "RTC195.111.20072222", 0, "After the county auditor of an eligible county, as described in Section 195.110, has made the applicable certification to the Director of Finance pursuant to that section, the director shall ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days.", by rfl⟩
def clause2987 : Clause snapshot :=
  ⟨(70, 4), "RTC195.117.20072232", 0, "After the county auditor of an eligible county, as described in Section 195.116, has made the applicable certification to the Director of Finance pursuant to that section, the director shall ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days.", by rfl⟩
def clause2988 : Clause snapshot :=
  ⟨(70, 7), "RTC195.121.20072245", 0, "After the county auditor of the eligible county, as described in Section 195.120, has made the applicable certification to the Director of Finance pursuant to that section, the director shall ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days.", by rfl⟩
def clause2989 : Clause snapshot :=
  ⟨(70, 10), "RTC195.124.20072248", 0, "After the county auditor of the eligible county, as described in Section 195.123, has made the applicable certification to the Director of Finance pursuant to that section, the director shall ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days.", by rfl⟩
def clause2990 : Clause snapshot :=
  ⟨(70, 13), "RTC195.129.20083864", 0, "After the county auditor of the eligible county, as described in Section 195.128, has made the applicable certification to the Director of Finance pursuant to that section, the director shall ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days.", by rfl⟩
def clause2991 : Clause snapshot :=
  ⟨(70, 16), "RTC195.132.20083867", 0, "After the county auditor of the eligible county, as described in Section 195.131, has made the applicable certification to the Director of Finance pursuant to that section, the director shall ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days.", by rfl⟩
def clause2992 : Clause snapshot :=
  ⟨(70, 19), "RTC195.135.200838610", 0, "After the county auditor of the eligible county, as described in Section 195.134, has made the applicable certification to the Director of Finance pursuant to that section, the director shall ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days.", by rfl⟩
def clause2993 : Clause snapshot :=
  ⟨(70, 22), "RTC195.138.200838613", 0, "After the county auditor of the eligible county, as described in Section 195.137, has made the applicable certification to the Director of Finance pursuant to that section, the director shall ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days.", by rfl⟩
def clause2994 : Clause snapshot :=
  ⟨(71, 1), "RTC195.141.200838616", 0, "After the county auditor of an eligible county, as described in Section 195.140, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days.", by rfl⟩
def clause2995 : Clause snapshot :=
  ⟨(71, 4), "RTC195.144.200838619", 0, "After the county auditor of the eligible county, as described in Section 195.143, has made the applicable certification to the Director of Finance pursuant to that section, the director shall ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days.", by rfl⟩
def clause2996 : Clause snapshot :=
  ⟨(71, 7), "RTC195.165.20104492", 0, "After the county auditor of the eligible county, as described in Section 195.164, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days.", by rfl⟩
def clause2997 : Clause snapshot :=
  ⟨(71, 10), "RTC195.168.20104472", 0, "After the county auditor of the eligible county, as described in Section 195.167, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days.", by rfl⟩
def clause2998 : Clause snapshot :=
  ⟨(71, 13), "RTC195.171.20104613", 0, "After the county auditor of the eligible county, as described in Section 195.170, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days.", by rfl⟩
def clause2999 : Clause snapshot :=
  ⟨(71, 16), "RTC195.177.201022", 0, "After the county auditor of the County of San Mateo has made the applicable certification to the Director of Finance pursuant to Section 195.176, the director shall, ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days.", by rfl⟩
def g2800 := [clause2800, clause2801, clause2802, clause2803, clause2804, clause2805, clause2806, clause2807, clause2808, clause2809, clause2810, clause2811, clause2812, clause2813, clause2814, clause2815, clause2816, clause2817, clause2818, clause2819, clause2820, clause2821, clause2822, clause2823, clause2824, clause2825, clause2826, clause2827, clause2828, clause2829, clause2830, clause2831, clause2832, clause2833, clause2834, clause2835, clause2836, clause2837, clause2838, clause2839, clause2840, clause2841, clause2842, clause2843, clause2844, clause2845, clause2846, clause2847, clause2848, clause2849, clause2850, clause2851, clause2852, clause2853, clause2854, clause2855, clause2856, clause2857, clause2858, clause2859, clause2860, clause2861, clause2862, clause2863, clause2864, clause2865, clause2866, clause2867, clause2868, clause2869, clause2870, clause2871, clause2872, clause2873, clause2874, clause2875, clause2876, clause2877, clause2878, clause2879, clause2880, clause2881, clause2882, clause2883, clause2884, clause2885, clause2886, clause2887, clause2888, clause2889, clause2890, clause2891, clause2892, clause2893, clause2894, clause2895, clause2896, clause2897, clause2898, clause2899, clause2900, clause2901, clause2902, clause2903, clause2904, clause2905, clause2906, clause2907, clause2908, clause2909, clause2910, clause2911, clause2912, clause2913, clause2914, clause2915, clause2916, clause2917, clause2918, clause2919, clause2920, clause2921, clause2922, clause2923, clause2924, clause2925, clause2926, clause2927, clause2928, clause2929, clause2930, clause2931, clause2932, clause2933, clause2934, clause2935, clause2936, clause2937, clause2938, clause2939, clause2940, clause2941, clause2942, clause2943, clause2944, clause2945, clause2946, clause2947, clause2948, clause2949, clause2950, clause2951, clause2952, clause2953, clause2954, clause2955, clause2956, clause2957, clause2958, clause2959, clause2960, clause2961, clause2962, clause2963, clause2964, clause2965, clause2966, clause2967, clause2968, clause2969, clause2970, clause2971, clause2972, clause2973, clause2974, clause2975, clause2976, clause2977, clause2978, clause2979, clause2980, clause2981, clause2982, clause2983, clause2984, clause2985, clause2986, clause2987, clause2988, clause2989, clause2990, clause2991, clause2992, clause2993, clause2994, clause2995, clause2996, clause2997, clause2998, clause2999]
end California.Statute
