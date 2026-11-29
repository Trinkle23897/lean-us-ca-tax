import California.Snapshot
import California.Reading

namespace California.Statute
open Code
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def clause3000 : Clause snapshot :=
  ⟨(72, 2), "RTC195.72.1994172", 0, "After the county auditor of an eligible county, as described in Section 195.71, has made the applicable certification to the Director of Finance pursuant to Section 195.71, the director shall, ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter.", by rfl⟩
def clause3001 : Clause snapshot :=
  ⟨(72, 5), "RTC195.78.199732", 0, "After the county auditor of an eligible county, as described in Section 195.77, has made the applicable certification to the Director of Finance pursuant to that same section, the director shall, ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county.  Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter.", by rfl⟩
def clause3002 : Clause snapshot :=
  ⟨(72, 8), "RTC195.81.19987492", 0, "After the county auditor of an eligible county, as described in Section 195.80, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county.  Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter.", by rfl⟩
def clause3003 : Clause snapshot :=
  ⟨(72, 11), "RTC195.84.19991652", 0, "After the county auditor of an eligible county, as described in Section 195.83, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county.  Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter.", by rfl⟩
def clause3004 : Clause snapshot :=
  ⟨(72, 14), "RTC195.87.20011582", 0, "After the county auditor of an eligible county, as described in Section 195.86, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county.  Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter.", by rfl⟩
def clause3005 : Clause snapshot :=
  ⟨(72, 17), "RTC195.90.20047723", 0, "After the county auditor of an eligible county, as described in Section 195.89, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county.  Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days.", by rfl⟩
def clause3006 : Clause snapshot :=
  ⟨(72, 20), "RTC195.93.20056233", 0, "After the county auditor of an eligible county, as described in Section 195.92, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days.", by rfl⟩
def clause3007 : Clause snapshot :=
  ⟨(72, 23), "RTC195.96.20056242", 0, "After the Auditor of Shasta County has made the applicable certification to the Director of Finance pursuant to Section 195.95, the director shall, ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days.", by rfl⟩
def clause3008 : Clause snapshot :=
  ⟨(73, 2), "RTC195.99.20056223", 0, "After the county auditor of an eligible county, as described in Section 195.98, has made the applicable certification to the Director of Finance pursuant to that section, the director shall, ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days.", by rfl⟩
def clause3009 : Clause snapshot :=
  ⟨(73, 22), "RTC19522.19933126", 1, "(B) In the event that changes to the Internal Revenue Code are\n\t\t\t\t\t\tenacted after September 15 of any year, the report described in subparagraph (A) shall be submitted to the Legislature ",
   .deadline false 120, " signature by the President of the United States, rather than the 10th of January.", by rfl⟩
def clause3010 : Clause snapshot :=
  ⟨(74, 10), "RTC19542.3.200634718", 0, "Any person who willfully divulges or makes known software, as defined in paragraph (1) of subdivision (d) of Section 19504.5, to any person in violation of Section 19504.5 is punishable by imprisonment in a county jail for not more than one year, or in the state prison, at the discretion of the court, by a fine of ",
   .amount "not more than" 5000, ", or by both that fine and imprisonment, at the discretion of the court, together with the costs of investigation and prosecution.", by rfl⟩
def clause3011 : Clause snapshot :=
  ⟨(76, 0), "RTC19564.19933126", 1, "These data are to include the number of those individuals with total income ",
   .amount "over" 200000, " who owe no state income tax (after credits) and the deductions, exclusions, or credits used by them to avoid tax.", by rfl⟩
def clause3012 : Clause snapshot :=
  ⟨(76, 10), "RTC19582.5.20048441", 0, "(a) Notwithstanding any other law, a taxpayer filing as either a single taxpayer or as a head of household whose total income for the taxable year is ",
   .amount "or less" 100000, ", and taxpayers filing a joint return or a taxpayer filing as a qualifying widow or widower whose total income is two hundred thousand dollars ($200,000) or less, shall have the option to use Form 540 2EZ, or its successor form, as prepared by the Franchise Tax Board, to reflect the provisions of this section.", by rfl⟩
def clause3013 : Clause snapshot :=
  ⟨(76, 10), "RTC19582.5.20048441", 0, "(a) Notwithstanding any other law, a taxpayer filing as either a single taxpayer or as a head of household whose total income for the taxable year is one hundred thousand dollars ($100,000) or less, and taxpayers filing a joint return or a taxpayer filing as a qualifying widow or widower whose total income is ",
   .amount "or less" 200000, ", shall have the option to use Form 540 2EZ, or its successor form, as prepared by the Franchise Tax Board, to reflect the provisions of this section.", by rfl⟩
def clause3014 : Clause snapshot :=
  ⟨(76, 22), "RTC196.5.1992153", 0, "After the county auditor of an eligible county, as described in Section 196.4, has made the applicable certification to the Director of Finance pursuant to Section 196.4, the director shall, ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter.", by rfl⟩
def clause3015 : Clause snapshot :=
  ⟨(77, 1), "RTC196.62.19939792", 0, "After the county auditor of an eligible county, as described in Section 196.61, has made the applicable certification to the Director of Finance pursuant to Section 196.61, the director shall, ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter.", by rfl⟩
def clause3016 : Clause snapshot :=
  ⟨(77, 4), "RTC196.66.19925942", 0, "After the county auditor of an eligible county, as described in Section 196.65, has made the applicable certification to the Director of Finance pursuant to Section 196.65, the director shall, ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter.", by rfl⟩
def clause3017 : Clause snapshot :=
  ⟨(77, 7), "RTC196.8.1992242", 0, "After the county auditor of an eligible county, as described in Section 196.7, has made the applicable certification to the Director of Finance pursuant to Section 196.7, the director shall, ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter.", by rfl⟩
def clause3018 : Clause snapshot :=
  ⟨(77, 10), "RTC196.92.199552", 0, "After the county auditor of an eligible county, as described in Section 196.91, has made the applicable certification to the Director of Finance pursuant to Section 196.91, the director shall, ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county.  Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter.", by rfl⟩
def clause3019 : Clause snapshot :=
  ⟨(77, 15), "RTC196.95.1994334", 0, "After the county auditor of an eligible county, as described in Section 196.94, has made the applicable certification to the Director of Finance pursuant to Section 196.94, the director shall, ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter.", by rfl⟩
def clause3020 : Clause snapshot :=
  ⟨(77, 18), "RTC196.98.199412452", 0, "After the county auditor of an eligible county, as described in Section 196.97, has made the applicable certification to the Director of Finance pursuant to Section 196.97, the director shall, ",
   .deadline false 30, " verification of the county auditor’s estimate, certify this amount to the Controller for allocation to the county. Upon receipt of certification from the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter.", by rfl⟩
def clause3021 : Clause snapshot :=
  ⟨(78, 13), "RTC19701.20057472", 0, "Any person who does any of the following is liable for a penalty of ",
   .amount "not more than" 5000, ":", by rfl⟩
def clause3022 : Clause snapshot :=
  ⟨(78, 13), "RTC19701.20057472", 1, "(a) With or without intent to evade any requirement of Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part or any lawful requirement of the Franchise Tax Board, repeatedly over a period of two years or more, fails to file any return or to supply any information required, or who, with or without that intent, makes, renders, signs, or verifies\n\t\t\t\t\t any false or fraudulent return or statement, or supplies any false or fraudulent information, resulting in an estimated delinquent tax liability of ",
   .amount "at least" 15000, ".", by rfl⟩
def clause3023 : Clause snapshot :=
  ⟨(78, 13), "RTC19701.20057472", 5, "That person is also guilty of a misdemeanor and shall upon conviction be fined ",
   .amount "not to exceed" 5000, " or be imprisoned not to exceed one year, or both, at the discretion of the court, together with costs of investigation and prosecution. The preceding sentence shall not apply to any person who is mentally incompetent, or suffers from dementia, Alzheimer’s disease, or similar condition.", by rfl⟩
def clause3024 : Clause snapshot :=
  ⟨(78, 14), "RTC19701.5.201650111", 0, "(a) Any person who signs his or her spouse’s name on any income tax return, or any schedules or attachments thereto, or who files electronically pursuant to Section 18621.5, without the consent of the spouse as provided in subdivision (b), is guilty of a misdemeanor and shall upon conviction be fined an amount ",
   .amount "not to exceed" 5000, " or be imprisoned for a term not to exceed one\n\t\t\t\t\t year, or both, at the discretion of the court, together with costs of investigation and prosecution.", by rfl⟩
def clause3025 : Clause snapshot :=
  ⟨(78, 18), "RTC19705.201115572", 0, "(a) Any person who does any of the following shall be guilty of a felony and, upon conviction, shall be fined ",
   .amount "not more than" 50000, " or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:", by rfl⟩
def clause3026 : Clause snapshot :=
  ⟨(78, 19), "RTC19706.199760544", 0, "Any person or any officer or employee of any corporation who, within the time required by or under the provisions of this part, willfully fails to file any return or to supply any information with intent to evade any tax imposed by Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001), or who, willfully and with like intent, makes, renders, signs, or verifies any false or fraudulent return or statement or supplies any false or fraudulent information, is punishable by imprisonment in the county jail not to exceed one year, or in the\n\t\t\t\t\t state prison, or by fine of ",
   .amount "not more than" 20000, ", or by both the fine and imprisonment, at the discretion of the court, together with the costs of investigation and prosecution.", by rfl⟩
def clause3027 : Clause snapshot :=
  ⟨(78, 21), "RTC19708.201115573", 0, "Any person required under this part to collect, account for, and pay over any tax or amount required to be withheld who willfully fails to collect or truthfully account for and pay over the tax or amount shall, in addition to other penalties provided by law, be guilty of a felony, and, upon conviction thereof, shall be fined ",
   .amount "not more than" 2000, " or imprisoned pursuant to\n\t\t\t\t\t subdivision (h) of Section 1170 of the Penal Code, or both.", by rfl⟩
def clause3028 : Clause snapshot :=
  ⟨(78, 22), "RTC19709.19933126", 0, "Any person who, with or without intent to evade, fails to withhold, pursuant to Section 18662 or 18666, or pay over any tax withheld, is guilty of a misdemeanor, and, upon conviction be fined an amount ",
   .amount "not to exceed" 1000, " or imprisoned for not more than one year, or both, at the discretion of the court.", by rfl⟩
def clause3029 : Clause snapshot :=
  ⟨(78, 23), "RTC19710.19933126", 0, "If a taxpayer fails to file a return ",
   .deadline false 60, " the Franchise Tax Board issues a notice and demand for the return, the Franchise Tax Board may petition the court for a writ of mandate to require the taxpayer to file a return. The judgment shall include costs in favor of the prevailing party.", by rfl⟩
def clause3030 : Clause snapshot :=
  ⟨(79, 0), "RTC19711.19933126", 0, "Any individual required to supply information to his or her employer under Section 13040, 13041, or 13042 of the Unemployment Insurance Code, who willfully supplies false or fraudulent information, or who willfully fails to supply information thereunder which would require an increase in the tax to be withheld under Section 13020 of the Unemployment Insurance Code, shall, in addition to any other penalty otherwise provided by law, upon conviction thereof, be fined ",
   .amount "not more than" 1000, ", or imprisoned not more than\n\t\t\t\t\t one year, or both.", by rfl⟩
def clause3031 : Clause snapshot :=
  ⟨(79, 1), "RTC19712.19933126", 0, "Any tax preparer, as defined in subdivision (b) of Section 19169, who endorses or otherwise negotiates (directly or through an agent) any warrant made in respect of the taxes imposed by Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) which is issued to a taxpayer (other than the tax preparer) shall, in addition to other penalties provided by law, be guilty of a misdemeanor, and upon conviction thereof, shall be fined ",
   .amount "not more than" 1000, " or imprisoned not more than one year, or\n\t\t\t\t\t both, together with the costs of prosecution.", by rfl⟩
def clause3032 : Clause snapshot :=
  ⟨(79, 2), "RTC19713.19933126", 0, "(a) Any person or employer who fails to comply with subdivision (b) of Section 19009 shall, in addition to any other penalties provided by law, be guilty of a misdemeanor, and, upon conviction thereof, shall be fined ",
   .amount "no more than" 5000, ", or imprisoned not more than one year, or both, together with the costs of prosecution.", by rfl⟩
def clause3033 : Clause snapshot :=
  ⟨(79, 3), "RTC19714.19933126", 0, "Whenever it appears to the State Board of Equalization or any court of record of this state that proceedings before it under this part have been instituted or maintained by the taxpayer primarily for delay or that the taxpayer’s position in the proceedings is frivolous or groundless, or that the taxpayer unreasonably failed to pursue available administrative remedies, a penalty in an amount ",
   .amount "not in excess of" 5000, " shall be imposed. Any penalty so imposed shall be paid upon notice and demand from the Franchise\n\t\t\t\t\t Tax Board and shall be collected as a tax.", by rfl⟩
def clause3034 : Clause snapshot :=
  ⟨(79, 7), "RTC19719.19988562", 0, "(a) Any person who attempts or purports to exercise the powers, rights, and privileges of a corporation that has been suspended pursuant to Section 23301 or who transacts or attempts to transact intrastate business in this state on behalf of a foreign corporation, the rights and privileges of which have been forfeited pursuant to the section, is punishable by a fine of ",
   .amount "not less than" 250, " and not exceeding one thousand dollars ($1,000), or by imprisonment not exceeding one year, or both fine and imprisonment.", by rfl⟩
def clause3035 : Clause snapshot :=
  ⟨(79, 7), "RTC19719.19988562", 0, "(a) Any person who attempts or purports to exercise the powers, rights, and privileges of a corporation that has been suspended pursuant to Section 23301 or who transacts or attempts to transact intrastate business in this state on behalf of a foreign corporation, the rights and privileges of which have been forfeited pursuant to the section, is punishable by a fine of not less than two hundred fifty dollars ($250) and ",
   .amount "not exceeding" 1000, ", or by imprisonment not exceeding one year, or both fine and imprisonment.", by rfl⟩
def clause3036 : Clause snapshot :=
  ⟨(79, 8), "RTC19720.20041631", 0, "(a) Any person who does any of the following is liable for a penalty of ",
   .amount "not more than" 5000, ":", by rfl⟩
def clause3037 : Clause snapshot :=
  ⟨(79, 8), "RTC19720.20041631", 6, "(d) The person is also guilty of a misdemeanor and upon conviction shall be punishable by a fine ",
   .amount "not to exceed" 10000, " or by imprisonment not to exceed one year, or both, at the discretion of the court, together with costs of investigation and prosecution.", by rfl⟩
def clause3038 : Clause snapshot :=
  ⟨(79, 9), "RTC19721.20041632", 0, "(a) Any person who, with intent to defraud, does any of the following is liable for a penalty of ",
   .amount "not more than" 10000, ":", by rfl⟩
def clause3039 : Clause snapshot :=
  ⟨(79, 9), "RTC19721.20041632", 4, "(b) The person is also punishable by imprisonment in a county jail not to exceed one year, or in the state prison, or by a fine ",
   .amount "not to exceed" 50000, ", or by both that fine and imprisonment, at the discretion of the court, together with the costs of investigation and prosecution.", by rfl⟩
def clause3040 : Clause snapshot :=
  ⟨(79, 14), "RTC19733.20053985", 3, "(3) ",
   .deadline true 60, " the conclusion of the tax amnesty period, does the following:", by rfl⟩
def clause3041 : Clause snapshot :=
  ⟨(79, 14), "RTC19733.20053985", 7, "(4) For purposes of complying with the full payment provisions of paragraph (3) of subdivision (a), if the full amount due is paid within the period set forth in paragraph (3) of subdivision (c) of Section 19101 after the date the Franchise Tax Board mails a notice resulting from the filing of an amnesty application or the full amount is paid ",
   .deadline false 60, " the conclusion of the tax amnesty period, the full amount due shall be treated as paid during the amnesty period.", by rfl⟩
def clause3042 : Clause snapshot :=
  ⟨(79, 15), "RTC19734.200422611", 0, "Notwithstanding any other provision of this chapter, if any overpayment of tax shown on an original or amended return filed under this article is refunded or credited ",
   .deadline false 180, " the return is filed, no interest shall be allowed under Section 19340 on that overpayment.", by rfl⟩
def clause3043 : Clause snapshot :=
  ⟨(80, 4), "RTC19772.201686288", 7, "(d) The penalty under this section only applies to taxpayers with taxable income ",
   .amount "greater than" 200000, ".", by rfl⟩
def clause3044 : Clause snapshot :=
  ⟨(82, 2), "RTC205.5.1.20267271", 0, "(a) (1) (A) In lieu of the property exemption in Section 205.5, except as provided in subparagraph (C), for property tax lien dates occurring on or after January 1, 2027, but occurring before January 1, 2032, 50 percent of that part of the full value of the property that does ",
   .amount "not exceed" 1000000, ", as adjusted for the relevant assessment year as provided in subdivision (i) of Section 205.5 shall be exempt from taxation if both of the following\n\t\t\t\t  conditions are met:", by rfl⟩
def clause3045 : Clause snapshot :=
  ⟨(82, 2), "RTC205.5.1.20267271", 3, "(B) In the case of an eligible veteran whose household income does not exceed the amount of eighty-three thousand four hundred seventy-four dollars ($83,474), as adjusted for the relevant assessment year as provided in subdivision (h) of Section 205.5, the exemption under subparagraph (A) shall be on 100 percent of that\n\t\t\t\t  part of the full value of the property that does ",
   .amount "not exceed" 1000000, ", as adjusted for the relevant assessment year as provided in subdivision (i) of Section 205.5.", by rfl⟩
def clause3046 : Clause snapshot :=
  ⟨(82, 2), "RTC205.5.1.20267271", 5, "(i) The property does ",
   .amount "not exceed" 371778, " of the full value, as adjusted for the relevant assessment year as provided in subdivision (i) of Section 205.5.", by rfl⟩
def clause3047 : Clause snapshot :=
  ⟨(82, 2), "RTC205.5.1.20267271", 6, "(ii) The household income of the\n\t\t\t\t  eligible veteran ",
   .amount "exceeds" 83474, ", as adjusted for the relevant assessment year as provided in subdivision (h) of Section 205.5.", by rfl⟩
def clause3048 : Clause snapshot :=
  ⟨(82, 2), "RTC205.5.1.20267271", 11, "(B) In the case of an eligible unmarried surviving spouse whose household income does not exceed the amount of eighty-three thousand four hundred seventy-four dollars ($83,474), as adjusted for the relevant assessment year as provided in subdivision (h) of Section 205.5, the exemption under subparagraph (A) shall be on 100 percent of that part of the full value of the property that does ",
   .amount "not exceed" 1000000, ", as adjusted for the relevant assessment year as provided in subdivision (i) of Section 205.5.", by rfl⟩
def clause3049 : Clause snapshot :=
  ⟨(82, 2), "RTC205.5.1.20267271", 13, "(i) The property does ",
   .amount "not exceed" 371778, " of the full value, as adjusted for the relevant assessment year as provided in subdivision (i) of Section 205.5.", by rfl⟩
def clause3050 : Clause snapshot :=
  ⟨(82, 2), "RTC205.5.1.20267271", 14, "(ii) The household income of the unmarried surviving spouse ",
   .amount "exceeds" 83474, ", as adjusted for the relevant assessment year as provided in subdivision (h) of Section 205.5.", by rfl⟩
def clause3051 : Clause snapshot :=
  ⟨(82, 3), "RTC205.5.20255493", 0, "(a) Property that constitutes the principal place of residence of a veteran, that is owned by the veteran, the veteran’s spouse, or the veteran and the veteran’s spouse jointly, is exempted from taxation on that part of the full value of the residence that does ",
   .amount "not exceed" 100000, ", as adjusted for the relevant assessment year as provided in subdivision (i), if the veteran is blind in both eyes, has lost the use of two or more limbs, or if the veteran is totally disabled as a result of injury or disease incurred in military service. The one-hundred-thousand-dollar ($100,000) exemption shall be one hundred fifty thousand dollars ($150,000), as adjusted for the relevant assessment year as provided in subdivision (i),\n\t\t\t\t\t\tin the case of an eligible veteran whose household income does not exceed the amount of forty thousand dollars ($40,000), as adjusted for the relevant assessment year as provided in subdivision (h).", by rfl⟩
def clause3052 : Clause snapshot :=
  ⟨(82, 3), "RTC205.5.20255493", 11, "(c) (1) Property that is owned by, and that constitutes the principal place of residence of, the unmarried surviving spouse of a deceased veteran is exempt from taxation on that part of the full value of the residence that does ",
   .amount "not exceed" 100000, ", as adjusted for the relevant assessment year as provided in subdivision (i), in the case of a veteran who was blind in both eyes, had lost the use of two or more\n\t\t\t\t\t\tlimbs, or was totally disabled provided that either of the following conditions is met:", by rfl⟩
def clause3053 : Clause snapshot :=
  ⟨(82, 3), "RTC205.5.20255493", 15, "(2) Commencing with the 1994–95 fiscal year, property that is owned by, and that constitutes the principal place of residence of, the unmarried surviving spouse of a veteran as described in subparagraph (B) of paragraph (1) of subdivision (b) is exempt from taxation on that part of the full value of the residence that does ",
   .amount "not exceed" 100000, ", as adjusted for the relevant assessment year as provided in subdivision (h). The one-hundred-thousand-dollar ($100,000) exemption shall be one hundred fifty thousand dollars ($150,000), as adjusted for the relevant assessment year as provided in subdivision (i), in the case of an eligible unmarried surviving spouse whose household income does not\n\t\t\t\t\t\texceed the amount of forty thousand dollars ($40,000), as adjusted for the relevant assessment year as provided in subdivision (h).", by rfl⟩
def clause3054 : Clause snapshot :=
  ⟨(82, 8), "RTC20503.201889610", 8, "(8) Gifts and inheritances ",
   .amount "in excess of" 300, ", other than transfers between members of the household. Gifts and inheritances include noncash items.", by rfl⟩
def clause3055 : Clause snapshot :=
  ⟨(82, 8), "RTC20503.201889610", 15, "(15) Life insurance proceeds to the extent that the proceeds exceed the expenses incurred for the last illness and funeral of the deceased spouse of the claimant. “Expenses incurred for the last illness” includes unreimbursed expenses paid or incurred during the income calendar year and any expenses paid or incurred thereafter up until the date the claim is filed. For purposes of this paragraph, funeral expenses\n\t\t\t\t\t\tshall ",
   .amount "not exceed" 5000, ".", by rfl⟩
def clause3056 : Clause snapshot :=
  ⟨(82, 8), "RTC20503.201889610", 17, "(17) Annual winnings from the California Lottery ",
   .amount "in excess of" 600, " for the current year.", by rfl⟩
def clause3057 : Clause snapshot :=
  ⟨(82, 21), "RTC20514.200237410", 0, "(a) Assistance shall not be allowed under this chapter if gross household income, after allowance for actual cash expenditures that are reasonable, ordinary, and necessary to realize income, ",
   .amount "exceeds" 35251, ".", by rfl⟩
def clause3058 : Clause snapshot :=
  ⟨(83, 1), "RTC20542.201650112", 0, "(a) The Franchise Tax Board, pursuant to the provisions of Article 3 (commencing with Section 20561), of this chapter, shall provide assistance to the claimant based on a percentage of the property tax accrued and paid by the claimant on the residential dwelling as provided in Section 20543 or the statutory property tax equivalent pursuant to Section 20544. In case of an owner-claimant, the\n\t\t\t\t\t\tassistance shall be equal to the applicable percentage of property taxes paid on the full value of the residential dwelling up to, and including, thirty-four thousand dollars ($34,000). No assistance shall be allowed for property taxes paid on that portion of full value of a residential dwelling ",
   .amount "exceeding" 34000, ". No assistance shall be provided if the amount of the assistance claim is five dollars ($5) or less.", by rfl⟩
def clause3059 : Clause snapshot :=
  ⟨(83, 1), "RTC20542.201650112", 0, "(a) The Franchise Tax Board, pursuant to the provisions of Article 3 (commencing with Section 20561), of this chapter, shall provide assistance to the claimant based on a percentage of the property tax accrued and paid by the claimant on the residential dwelling as provided in Section 20543 or the statutory property tax equivalent pursuant to Section 20544. In case of an owner-claimant, the\n\t\t\t\t\t\tassistance shall be equal to the applicable percentage of property taxes paid on the full value of the residential dwelling up to, and including, thirty-four thousand dollars ($34,000). No assistance shall be allowed for property taxes paid on that portion of full value of a residential dwelling exceeding thirty-four thousand dollars ($34,000). No assistance shall be provided if the amount of the assistance claim is ",
   .amount "or less" 5, ".", by rfl⟩
def clause3060 : Clause snapshot :=
  ⟨(83, 23), "RTC20621.201738725", 7, "(2) Actual costs, ",
   .amount "not in excess of" 50, ", paid by the claimant to obtain the documentation shall reduce the amount of the lien for the year, but not the face amount of the payment prescribed in Section 16180 of the Government Code.", by rfl⟩
def clause3061 : Clause snapshot :=
  ⟨(84, 13), "RTC20638.201539119", 0, "Upon written request of a person who has postponed pursuant to this chapter, or an agent of such person, or an agent of the affected cooperative housing corporation, the Controller shall issue such person a written statement showing the total amount postponed, together with accrued interest. The Controller may establish a reasonable fee, ",
   .amount "not to exceed" 30, " for the provision of the statement of postponement\n\t\t\t\t\t status provided by this section.", by rfl⟩
def clause3062 : Clause snapshot :=
  ⟨(86, 3), "RTC20645.9.19827008", 0, "Any tax preparer, as defined in subdivision (b) of Section 20645.7, who endorses or otherwise negotiates (directly or through an agent) any warrant made with respect to assistance claimed under this part which is issued to a claimant (other than the tax preparer) shall, in addition to other penalties provided by law, be guilty of a misdemeanor, and upon conviction thereof, shall be fined ",
   .amount "not more than" 1000, " or imprisoned not more than one year, or both, together with the costs of prosecution.", by rfl⟩
def clause3063 : Clause snapshot :=
  ⟨(86, 10), "RTC20802.20113693", 1, "(1) Has an annual household income, as defined in subdivision (a) of Section 20803, that does ",
   .amount "not exceed" 35500, ".", by rfl⟩
def clause3064 : Clause snapshot :=
  ⟨(86, 11), "RTC20803.20113693", 3, "(2) Annual winnings from the California Lottery ",
   .amount "in excess of" 600, " in the current calendar year.", by rfl⟩
def clause3065 : Clause snapshot :=
  ⟨(86, 11), "RTC20803.20113693", 5, "(4) Gifts and inheritances ",
   .amount "in excess of" 300, ", other than transfers between members of the household. Gifts and inheritances shall include noncash items.", by rfl⟩
def clause3066 : Clause snapshot :=
  ⟨(86, 11), "RTC20803.20113693", 6, "(5) Life insurance proceeds to the extent that the proceeds exceed the expenses incurred for the last illness and funeral of the deceased spouse of the claimant. “Expenses incurred for the last illness” shall include unreimbursed expenses paid or incurred during the income calendar year and any expenses paid or incurred thereafter up until the day the claim\n\t\t\t\t\t is filed. For purposes of this paragraph, funeral expenses shall ",
   .amount "not exceed" 5000, ".", by rfl⟩
def clause3067 : Clause snapshot :=
  ⟨(87, 15), "RTC21004.20155411", 7, "(3) (A) (i) Any relief granted pursuant to this subdivision in which the total reduction in penalties, fees, additions to tax, or interest ",
   .amount "exceeds" 500, " shall be submitted to the executive officer for concurrence.", by rfl⟩
def clause3068 : Clause snapshot :=
  ⟨(87, 15), "RTC21004.20155411", 8, "(ii) The total relief granted pursuant to this subdivision to a taxpayer with respect to penalties, fees, additions to tax, or interest for a taxable year may ",
   .amount "not exceed" 10000, ".", by rfl⟩
def clause3069 : Clause snapshot :=
  ⟨(88, 4), "RTC21015.6.2002664207", 24, "(2) The action described in paragraph (1) must be filed within one year from the date the proceeds are received by the Franchise Tax Board or ",
   .deadline false 90, " the Franchise Tax Board notifies the owner of the denial of his or her request for the return of the proceeds from the sale of the principal residence, whichever period expires later.", by rfl⟩
def clause3070 : Clause snapshot :=
  ⟨(88, 8), "RTC21019.199760016", 1, "(b) The lien shall not be filed or recorded if the taxpayer demonstrates to the board by substantial evidence, ",
   .deadline false 30, " receiving the notice, that a filing or recording of a lien would be in error. The preliminary notice required by this section shall not apply to jeopardy assessments authorized by Article 5 (commencing with Section 19081) of Chapter 4 of Part 10.2.", by rfl⟩
def clause3071 : Clause snapshot :=
  ⟨(88, 10), "RTC21021.201686290", 5, "(d) Whenever it appears to the court that the taxpayer’s position in the proceedings brought under subdivision (a) is frivolous, the court may impose a penalty against the plaintiff in an amount ",
   .amount "not to exceed" 10000, ". A penalty so imposed shall be paid upon notice\n\t\t\t\t  and demand from the board and shall be collected as a tax imposed under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001).", by rfl⟩
def clause3072 : Clause snapshot :=
  ⟨(88, 14), "RTC21025.201471166", 0, "If a payment is received on or after January 1, 1998, by the board from a taxpayer and the board cannot associate the payment with the taxpayer, the board shall make reasonable efforts to notify the taxpayer of the inability ",
   .deadline false 60, " the receipt of the payment.", by rfl⟩
def clause3073 : Clause snapshot :=
  ⟨(89, 21), "RTC214.17.20168362", 6, "(5) “Qualified ad valorem tax in excess of the total exemption amount limitation, and related interest or penalty” means that portion of ad valorem tax levied to a qualified taxpayer on qualified property with respect to a single property or multiple properties that does ",
   .amount "not exceed" 100000, " of tax, and any interest or penalty imposed with regard to that portion of tax.", by rfl⟩
def clause3074 : Clause snapshot :=
  ⟨(89, 21), "RTC214.17.20168362", 7, "(b) (1) Any outstanding qualified ad valorem tax in excess of the total exemption amount limitation, and related interest or penalty, which was levied or imposed on and after January 1, 2013, and before January 1, 2017, with respect to a qualified property for\n\t\t\t\t\t\twhich a qualified claim was filed, shall be canceled to the extent that the amount canceled does not result in a total exemption amount ",
   .amount "in excess of" 100000, " of tax being allowed to a qualified taxpayer with respect to a single property or multiple properties that are qualified property for any fiscal year.", by rfl⟩
def clause3075 : Clause snapshot :=
  ⟨(89, 23), "RTC214.19.20186942", 6, "(5) “Qualified ad valorem tax in excess of the total exemption amount limitation, and related interest or penalty” means that ad valorem tax levied to a qualified taxpayer on qualified property with respect to a single property or multiple\n\t\t\t\t\t\tproperties that does ",
   .amount "not exceed" 20000000, " in assessed value and any interest or penalty imposed with regard to that portion of\n\t\t\t\t\t\tassessed value that was in excess of the assessed value exemption amount limitation.", by rfl⟩
def clause3076 : Clause snapshot :=
  ⟨(89, 23), "RTC214.19.20186942", 7, "(b) (1) Any outstanding qualified ad valorem tax in excess of the total exemption amount limitation, and related interest or penalty, which was levied or imposed on and after January 1, 2017, and before January 1, 2019, with respect to a qualified property for which a qualified claim was filed, shall be canceled to the extent that the amount canceled does not result in a total assessed value exemption amount ",
   .amount "in excess of" 20000000, " being allowed to a qualified taxpayer with respect to a\n\t\t\t\t\t\tsingle property or multiple properties that are qualified property for any fiscal year.", by rfl⟩
def clause3077 : Clause snapshot :=
  ⟨(90, 1), "RTC214.20267781", 31, "(C) In the case of a claim, other than a claim with respect to property owned by a limited partnership in which the managing general partner is an eligible nonprofit corporation, that is filed for the 2000–01 fiscal year or any fiscal year thereafter, 90 percent or more of the occupants of the property are lower income households whose rent does not exceed the rent prescribed by Section 50053 of the Health and Safety Code. The total exemption amount allowed under this subdivision to a taxpayer, with respect to a single property or multiple properties for any fiscal year on the sole basis of the application of this subparagraph, may ",
   .amount "not exceed" 20000000, " in assessed\n\t\t\t\t\t\tvalue.", by rfl⟩
def clause3078 : Clause snapshot :=
  ⟨(90, 2), "RTC214.20267781.5", 31, "(C) In the case of a claim, other than a claim with respect to property owned by a limited partnership in which the managing general partner is an eligible nonprofit corporation, that is filed for the 2000–01 fiscal year or any fiscal year thereafter, 90 percent or more of the occupants of the property are lower income households whose rent does not exceed the rent prescribed by Section 50053 of the Health and Safety Code. The total exemption amount allowed under this subdivision to a\n\t\t\t\t\t\ttaxpayer, with respect to a single property or multiple properties for any fiscal year on the sole basis of the application of this subparagraph, may ",
   .amount "not exceed" 20000000, " in assessed value.", by rfl⟩
def clause3079 : Clause snapshot :=
  ⟨(90, 17), "RTC216.19631638", 0, "The stock in trade ",
   .amount "up to" 1500, " of a vending stand operated by a blind person licensed by the Bureau of Vocational Rehabilitation pursuant to federal or state law is exempt from taxation.", by rfl⟩
def clause3080 : Clause snapshot :=
  ⟨(92, 3), "RTC2191.10.20171641", 0, "Notwithstanding any other law, the board of supervisors of a county may adopt an ordinance or resolution to provide that a tax on real or personal property is not a lien against the property assessed or the assessee and shall not be recorded by the tax collector if the amount of the tax assessed against the property or the assessee is less than an amount set by that ordinance or resolution, ",
   .amount "up to" 200, ", excluding any interest, penalties, or other fees. This section does not authorize a county to exempt any property from taxation, and does not\n\t\t\t\t\t\trelieve the taxpayer from the obligation to pay any tax.", by rfl⟩
def clause3081 : Clause snapshot :=
  ⟨(92, 4), "RTC2191.3.20071892", 8, "(b) A filing for record without fee in the office of the county recorder of any county of a certificate specifying the amount due, the name, the last four digits of his or her federal social security number, if known, and last known address of the assessee liable for the amount, and compliance with all provisions of this division with respect to the computation and levy of the tax if compliance has in fact occurred. The procedure authorized by this section is cumulative to the procedure provided by Sections 2951 and 3003. The county recorder shall, ",
   .deadline false 30, " a filing as described in this subdivision with respect to delinquent taxes on unsecured property, send a notice of the filing to the assessee at the assessee’s last known address. The notice shall contain the information contained in the filing, and shall prominently display on its face the following heading:", by rfl⟩
def clause3082 : Clause snapshot :=
  ⟨(93, 23), "RTC2233.198216385", 1, "(b) No claim shall be made pursuant to Sections 2229 and 2231, nor shall any payment be made on claims submitted pursuant to Sections 2229 and 2231, unless such claims ",
   .amount "exceed" 200, ", provided that a county superintendent of schools or county may submit a combined claim on behalf of direct service  districts or special districts within their county if the combined claim exceeds two hundred dollars ($200) even if the individual direct service or special district’s claims do not each exceed two hundred dollars ($200).  The county superintendent of schools or county shall determine if the submission of such combined claim is economically feasible and shall be responsible for disbursing such funds to each direct service or special district.  Such combined claims may be filed only when the superintendent of schools or county is the fiscal agent for such districts.  All subsequent claims based upon the same mandate shall only be filed in such combined form.", by rfl⟩
def clause3083 : Clause snapshot :=
  ⟨(93, 23), "RTC2233.198216385", 1, "(b) No claim shall be made pursuant to Sections 2229 and 2231, nor shall any payment be made on claims submitted pursuant to Sections 2229 and 2231, unless such claims exceed two hundred dollars ($200), provided that a county superintendent of schools or county may submit a combined claim on behalf of direct service  districts or special districts within their county if the combined claim ",
   .amount "exceeds" 200, " even if the individual direct service or special district’s claims do not each exceed two hundred dollars ($200).  The county superintendent of schools or county shall determine if the submission of such combined claim is economically feasible and shall be responsible for disbursing such funds to each direct service or special district.  Such combined claims may be filed only when the superintendent of schools or county is the fiscal agent for such districts.  All subsequent claims based upon the same mandate shall only be filed in such combined form.", by rfl⟩
def clause3084 : Clause snapshot :=
  ⟨(94, 19), "RTC2262.1977309", 1, "(1) For general law cities, the aggregate of all citywide property tax rates which were levied for general city purposes in either the 1971–1972 or the 1972–1973 fiscal year, at the option of the city council; provided that if the aggregate of such property tax rates was ",
   .amount "less than" 1, " in both the 1971–1972 and the 1972–1973 fiscal years, the maximum property tax rate for such cities shall be one dollar ($1).  In addition, any property tax rate authorized by the voters of a city as provided in Section 43068 of the Government Code which was not levied as part of the aggregate of citywide taxes in the fiscal year selected by the city council pursuant to this subdivision may also be levied.", by rfl⟩
def clause3085 : Clause snapshot :=
  ⟨(96, 0), "RTC228.1983128111", 0, "(a) A vessel with a market value of ",
   .amount "or less" 400, " shall be free from taxation. This section shall only apply to vessels used or held for noncommercial purposes and shall not apply to lifeboats or other vessels used in conjunction with operations of vessels with a market value of more than four hundred dollars ($400). This section shall not apply to more than one vessel owned, claimed, possessed, or controlled by an assessee on the lien date.", by rfl⟩
def clause3086 : Clause snapshot :=
  ⟨(96, 0), "RTC228.1983128111", 0, "(a) A vessel with a market value of four hundred dollars ($400) or less shall be free from taxation. This section shall only apply to vessels used or held for noncommercial purposes and shall not apply to lifeboats or other vessels used in conjunction with operations of vessels with a market value of ",
   .amount "more than" 400, ". This section shall not apply to more than one vessel owned, claimed, possessed, or controlled by an assessee on the lien date.", by rfl⟩
def clause3087 : Clause snapshot :=
  ⟨(97, 6), "RTC23036.3.2022316", 0, "(a) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, except as provided in subdivision (d), for taxpayers not required to be included in a combined report under Section 25101 or 25110, or taxpayers not authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2020, and before January 1, 2022, the total of all credits otherwise allowable under any provision of Chapter 3.5 (commencing with Section 23604) including the carryover of any credit under a former provision of that chapter, for the taxable year shall not reduce the “tax,” as defined in Section 23036, by ",
   .amount "more than" 5000000, ".", by rfl⟩
def clause3088 : Clause snapshot :=
  ⟨(97, 7), "RTC23036.4.20263446", 0, "(a) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, except as provided in subdivision (d), for taxpayers not required to be included in a combined report under Section 25101 or 25110, or taxpayers not authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2024, and before January 1, 2030, the total of all credits otherwise allowable under any provision of Chapter 3.5 (commencing with Section 23604), including the carryover of any credit under a former provision of that chapter, for the taxable year shall not reduce the “tax,” as defined in Section 23036, by ",
   .amount "more than" 5000000, ".", by rfl⟩
def clause3089 : Clause snapshot :=
  ⟨(97, 7), "RTC23036.4.20263446", 1, "(b) Notwithstanding any provision\n\t\t\t\t\t\tof this part or Part 10.2 (commencing with Section 18401) to the contrary, except as provided in subdivision (d), for taxpayers required to be included in a combined report under Section 25101 or 25110, or taxpayers authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2024, and before January 1, 2030, the total of all credits otherwise allowable under any provision of Chapter 3.5 (commencing with Section 23604), including the carryover of any credit under a former provision of that chapter, by all members of the combined report shall not reduce the aggregate amount of “tax,” as defined in Section 23036, of all members of the combined report by ",
   .amount "more than" 5000000, ".", by rfl⟩
def clause3090 : Clause snapshot :=
  ⟨(99, 14), "RTC23153.20194212", 16, "(3) “Qualified new corporation” means a corporation that is incorporated under the laws of this state or has qualified to transact intrastate business in this state, that begins business operations at or after the time of its incorporation and that reasonably estimates that it will have gross receipts, less returns and allowances, reportable to this state for the taxable year of ",
   .amount "or less" 1000000, ". “Qualified new corporation” does not include any corporation that began business operations as a sole proprietorship, a partnership, or any other form of business entity prior to its incorporation. This subdivision shall not apply to any corporation that reorganizes solely for the purpose of reducing its minimum franchise tax.", by rfl⟩
def clause3091 : Clause snapshot :=
  ⟨(99, 14), "RTC23153.20194212", 18, "(5) For any taxable year beginning on or after January 1, 1999, and before January 1, 2000, if a corporation has qualified to pay five hundred dollars ($500) for the second\n\t\t\t\t\t\ttaxable year under this subdivision, but in its second taxable year, the corporation’s gross receipts, as determined under paragraphs (1) and (2), ",
   .amount "exceed" 1000000, ", an additional tax in the amount equal to three hundred dollars ($300) for the second taxable year shall be due and payable by the corporation on the due date of its return, without regard to extension, for that year.", by rfl⟩
def clause3092 : Clause snapshot :=
  ⟨(99, 14), "RTC23153.20194212", 18, "(5) For any taxable year beginning on or after January 1, 1999, and before January 1, 2000, if a corporation has qualified to pay five hundred dollars ($500) for the second\n\t\t\t\t\t\ttaxable year under this subdivision, but in its second taxable year, the corporation’s gross receipts, as determined under paragraphs (1) and (2), exceed one million dollars ($1,000,000), an additional tax in the amount ",
   .amount "equal to" 300, " for the second taxable year shall be due and payable by the corporation on the due date of its return, without regard to extension, for that year.", by rfl⟩
def clause3093 : Clause snapshot :=
  ⟨(99, 14), "RTC23153.20194212", 31, "(C) “Small business” means a corporation with total\n\t\t\t\t\t\tincome from all sources derived from, or attributable to, the state of ",
   .amount "or less" 250000, ".", by rfl⟩
def clause3094 : Clause snapshot :=
  ⟨(101, 3), "RTC23304.1.20143253", 4, "(d) If a taxpayer fails to file a tax return required under this part, to pay any tax or other amount owing to the Franchise Tax Board under this part or to file any statement or return required under Section 23772 or 23774, ",
   .deadline false 60, " the Franchise Tax Board mails a written demand therefor, any contract made in this state by the taxpayer during the period beginning at the end of the 60-day demand period and ending on the date relief is granted under Section 23305.1, or the date the taxpayer qualifies to do business in this state, whichever is earlier, shall be voidable at the request of any party to the contract other than the taxpayer.\n\t\t\t\t\t\tThis subdivision shall apply only to a taxpayer if the taxpayer has an account number from the Franchise Tax Board, but has not qualified to do business under the Corporations Code. In the case of a taxpayer that has not complied with the 60-day demand, the taxpayer’s name, Franchise Tax Board account number, date of the demand, date of the first day after the end of the 60-day demand period, and the fact that the taxpayer did not within that period pay the tax or other amount or file the statement or return, as the case may be, shall be a matter of public record.", by rfl⟩
def clause3095 : Clause snapshot :=
  ⟨(101, 5), "RTC23305.1.20232097", 9, "(B) The Franchise Tax Board shall assess a daily penalty ",
   .amount "equal to" 100, " for each day of the period for which relief from voidability is granted, but not to exceed a total penalty equal to the amount of the tax for the period for which relief is requested.", by rfl⟩
def clause3096 : Clause snapshot :=
  ⟨(101, 5), "RTC23305.1.20232097", 12, "(B) The Franchise Tax Board shall assess a daily penalty ",
   .amount "equal to" 100, " for each day of the period for which relief from voidability is granted, but not to exceed a total penalty equal to that amount of the tax that would be imposed under Sections 17941 and 17942 or Section 23151 and, except as provided in subparagraph (C), that penalty shall be equal to no less than the amount of the minimum tax provided under Section 17941 or 23153 for the period for which relief is requested.", by rfl⟩
def clause3097 : Clause snapshot :=
  ⟨(102, 21), "RTC23610.5.20269314", 92, "(B) Five hundred million dollars ($500,000,000) for the 2020 calendar year, and ",
   .amount "up to" 500000000, " for the 2021 calendar year and every year thereafter. Allocations shall only be available pursuant to this subparagraph in the 2021 calendar year and thereafter if the annual Budget Act, or if any bill providing for appropriations related to the Budget Act, specifies an amount to be available for allocation in that calendar year by the California Tax Credit Allocation Committee, and after the California Tax Credit Allocation Committee and the California Debt Limit Allocation Committee have adopted increasing production and containing regulations, rules, or guidelines to align the programs of both committees with the objective of increasing production and containing costs as described in clause (iii). The California\n\t\t\t\t\t\tTax Credit Allocation Committee shall accept applications for the 2021 calendar year not sooner than 30 days after these regulations, rules, or guidelines have been adopted. The California Debt Limit Allocation Committee shall not accept applications for the 2021 calendar year for bond allocations for an eligible project under this section prior to issuing, reviewing, and publishing a new tax-exempt private activity bond demand survey. Except as provided in clause (vi), a housing sponsor receiving a nonfederally subsidized allocation under subdivision (c) shall not be eligible for receipt of the housing credit allocated from the increased amount under this subparagraph. A housing sponsor receiving a nonfederally subsidized allocation under subdivision (c) shall remain eligible for receipt of the housing credit allocated from the credit ceiling amount under subparagraph (A).", by rfl⟩
def clause3098 : Clause snapshot :=
  ⟨(102, 21), "RTC23610.5.20269314", 104, "(iv) Of the amount available pursuant to this subparagraph, and notwithstanding any other requirement of this section, the California Tax Credit Allocation Committee may allocate ",
   .amount "up to" 200000000, " for housing financed by the California Housing Finance Agency under its Mixed-Income Program.", by rfl⟩
def clause3099 : Clause snapshot :=
  ⟨(102, 22), "RTC23610.5.20269314.5", 88, "(B) Five hundred million dollars ($500,000,000) for the 2020 calendar year, and ",
   .amount "up to" 500000000, " for the 2021 calendar year and every year thereafter. Allocations\n\t\t\t\t\t\tshall only be available pursuant to this subparagraph in the 2021 calendar year and thereafter if the annual Budget Act, or if any bill providing for appropriations related to the Budget Act, specifies an amount to be available for allocation in that calendar year by the California Tax Credit Allocation Committee, and after the California Tax Credit Allocation Committee and the California Debt Limit Allocation Committee have adopted increasing production and containing regulations, rules, or guidelines to align the programs of both committees with the objective of increasing production and containing costs as described in clause (iii). The California Tax Credit Allocation Committee shall accept applications for the 2021 calendar year not sooner than 30 days after these regulations, rules, or guidelines have been adopted. The California Debt Limit Allocation Committee shall not accept applications for the 2021 calendar year for bond allocations for an eligible project under this section prior to issuing,\n\t\t\t\t\t\treviewing, and publishing a new tax-exempt private activity bond demand survey. Except as provided in clause (vi), a housing sponsor receiving a nonfederally subsidized allocation under subdivision (c) shall not be eligible for receipt of the housing credit allocated from the increased amount under this subparagraph. A housing sponsor receiving a nonfederally subsidized allocation under subdivision (c) shall remain eligible for receipt of the housing credit allocated from the credit ceiling amount under subparagraph (A).", by rfl⟩
def clause3100 : Clause snapshot :=
  ⟨(102, 22), "RTC23610.5.20269314.5", 100, "(iv) Of the amount available pursuant to this subparagraph, and notwithstanding any other requirement of this section, the California Tax Credit Allocation Committee may allocate ",
   .amount "up to" 200000000, " for housing financed by the California Housing Finance Agency under its Mixed-Income Program.", by rfl⟩
def clause3101 : Clause snapshot :=
  ⟨(102, 23), "RTC23621.200086277", 5, "(b) The credit under this section shall not apply to wages paid ",
   .amount "in excess of" 3000, " during an taxable year by a taxpayer to the same individual. With respect to each qualified\n\t\t\t\t\t employee, the aggregate credit under this section shall not exceed six hundred dollars ($600).", by rfl⟩
def clause3102 : Clause snapshot :=
  ⟨(102, 23), "RTC23621.200086277", 5, "(b) The credit under this section shall not apply to wages paid in excess of three thousand dollars ($3,000) during an taxable year by a taxpayer to the same individual. With respect to each qualified\n\t\t\t\t\t employee, the aggregate credit under this section shall ",
   .amount "not exceed" 600, ".", by rfl⟩
def clause3103 : Clause snapshot :=
  ⟨(103, 1), "RTC23626.20235512", 60, "(ii) (I) In the case of a qualified full-time employee employed in a designated pilot area, that portion of wages paid or incurred by the qualified taxpayer during the taxable year to each qualified full-time employee that ",
   .amount "exceeds" 10, " per hour or an equivalent amount for salaried employees, but does not exceed 350 percent of the minimum wage. For qualified full-time employees described in the preceding sentence, clause (ii) of subparagraph (A)\n\t\t\t\t  of paragraph (13) is modified by substituting “ten dollars ($10) per hour or an equivalent amount for salaried employees” for “150 percent of the minimum wage.”", by rfl⟩
def clause3104 : Clause snapshot :=
  ⟨(103, 1), "RTC23626.20235512", 72, "(18) (A) “Small business” means a trade or business that has aggregate gross receipts, less returns and allowances reportable to this state, of ",
   .amount "less than" 2000000, " during the previous taxable year.", by rfl⟩
def clause3105 : Clause snapshot :=
  ⟨(103, 3), "RTC23629.20225513", 0, "(a) (1) For each taxable year beginning on or after January 1, 2022, and before January 1, 2027, there shall be allowed to a qualified taxpayer that employs an eligible individual a credit against the “tax,” as defined in Section 23036, an amount as determined pursuant to paragraph (2), ",
   .amount "not to exceed" 30000, " per taxpayer per taxable year.", by rfl⟩
def clause3106 : Clause snapshot :=
  ⟨(103, 3), "RTC23629.20225513", 25, "(d) (1) The total aggregate amount of the credit that may be allocated by credit reservations per calendar year to all qualified taxpayers pursuant to this section and Section 17053.80 shall ",
   .amount "not exceed" 30000000, ", plus the unallocated credit amount, if any, from the preceding calendar year.", by rfl⟩
def clause3107 : Clause snapshot :=
  ⟨(103, 5), "RTC23636.201631274", 17, "(B) In years 6 through 10 of the credit, the total aggregate amount of the credit that may be allowed to all qualified taxpayers pursuant to this section shall ",
   .amount "not exceed" 28000000, " per calendar year.", by rfl⟩
def clause3108 : Clause snapshot :=
  ⟨(103, 5), "RTC23636.201631274", 18, "(C) In years 11 through 15 of the credit, the total aggregate amount of the credit that may be allowed to all qualified taxpayers pursuant to this section shall ",
   .amount "not exceed" 31000000, " per calendar year.", by rfl⟩
def clause3109 : Clause snapshot :=
  ⟨(103, 6), "RTC23640.202625810", 0, "(a) For taxable years beginning on or after January 1, 2026, and before January 1, 2036, there shall be allowed to qualified taxpayer, a credit against the “tax,” as defined in Section 23036, in an amount equal to 20 percent of the qualified expenditures paid or incurred by the qualified taxpayer during the taxable year, ",
   .amount "not to exceed" 20000000, " per qualified taxpayer per taxable year.", by rfl⟩
def clause3110 : Clause snapshot :=
  ⟨(103, 7), "RTC23642.200086285", 1, "(b) The credit amount allowed under this section shall be 50 percent of so much of the eligible access expenditures for the taxable year as do ",
   .amount "not exceed" 250, ".", by rfl⟩
def clause3111 : Clause snapshot :=
  ⟨(103, 9), "RTC23664.20225616", 17, "(c) The total aggregate amount of the credit that may be allocated by credit reservations to all qualified taxpayers pursuant to this section and Section 17053.64 shall ",
   .amount "not exceed" 20000000, " for all taxable years, cumulatively.", by rfl⟩
def clause3112 : Clause snapshot :=
  ⟨(103, 10), "RTC23682.20225617", 0, "(a) For each taxable year beginning on or after January 1, 2023, and before January 1, 2028, there shall be allowed a credit against the “tax,” as defined in Section 23036, to a qualified taxpayer in an amount ",
   .amount "equal to" 10000, ".", by rfl⟩
def clause3113 : Clause snapshot :=
  ⟨(103, 11), "RTC23685.201376188", 129, "(3) Notwithstanding the foregoing, the California Film Commission shall set aside ",
   .amount "up to" 10000000, " of tax credits each fiscal year for independent films\n\t\t\t\t\t allocated in accordance with rules and regulations developed pursuant to subdivision (e).", by rfl⟩
def clause3114 : Clause snapshot :=
  ⟨(103, 12), "RTC23687.20229764", 1, "(b) (1) The aggregate amount of credit that may be allocated and certified pursuant to this section, Section 12207, and Section 17053.87 shall be an amount ",
   .amount "equal to" 500000000, ".", by rfl⟩
def clause3115 : Clause snapshot :=
  ⟨(103, 14), "RTC23689.2026858", 63, "(D) The amount estimated by the Director of Finance, in consultation with the Franchise Tax Board and the California Department of Tax and Fee Administration, to be necessary to limit the aggregation of the estimated amount of exemptions claimed pursuant to Section 6377.1 and of the amounts estimated to be claimed pursuant to this section and Sections 17053.73, 17059.2, and 23626 to ",
   .amount "no more than" 750000000, " for either the current fiscal\n\t\t\t\t\t\tyear or the next fiscal year.", by rfl⟩
def clause3116 : Clause snapshot :=
  ⟨(103, 14), "RTC23689.2026858", 65, "(ii) In no event shall the amount estimated in this subparagraph be ",
   .amount "less than" 0, ".", by rfl⟩
def clause3117 : Clause snapshot :=
  ⟨(103, 14), "RTC23689.2026858", 69, "(2) (A) In addition to the other amounts determined pursuant to paragraph (1), the Director of Finance may increase the aggregate amount of credit that may be allocated pursuant to this section and Section 17059.2 by ",
   .amount "up to" 25000000, " per fiscal year through the 2032–33 fiscal year. The amount of any increase made pursuant to this paragraph, when combined with any increase made pursuant to paragraph (2) of subdivision (g) of Section 17059.2, shall not exceed twenty-five million dollars ($25,000,000) per fiscal year through the 2032–33 fiscal year.", by rfl⟩
def clause3118 : Clause snapshot :=
  ⟨(103, 14), "RTC23689.2026858", 69, "(2) (A) In addition to the other amounts determined pursuant to paragraph (1), the Director of Finance may increase the aggregate amount of credit that may be allocated pursuant to this section and Section 17059.2 by up to twenty-five million dollars ($25,000,000) per fiscal year through the 2032–33 fiscal year. The amount of any increase made pursuant to this paragraph, when combined with any increase made pursuant to paragraph (2) of subdivision (g) of Section 17059.2, shall ",
   .amount "not exceed" 25000000, " per fiscal year through the 2032–33 fiscal year.", by rfl⟩
def clause3119 : Clause snapshot :=
  ⟨(103, 15), "RTC23691.202523184", 31, "(B) A taxpayer shall be allocated a tax credit pursuant to the taxpayer’s tax credit allocation upon receipt by the California Tax Credit Allocation Committee of a cost certification for the qualified rehabilitation expenditures. For projects with qualified rehabilitation expenditures ",
   .amount "in excess of" 250000, ", the cost certification shall be issued by a licensed certified public accountant.", by rfl⟩
def clause3120 : Clause snapshot :=
  ⟨(103, 15), "RTC23691.202523184", 37, "(2) Notwithstanding the foregoing, the California Tax Credit Allocation Committee shall set aside eight million dollars ($8,000,000) of tax credits that may be allocated each calendar year for taxpayers in the aggregate, pursuant to this paragraph and subparagraph (B) of paragraph (2) of subdivision (i) of Section 17053.91, with qualified rehabilitation expenditures of ",
   .amount "less than" 1000000, ". After providing for the reallocation pursuant to subparagraph (C) of paragraph (2) of subdivision (i) of Section 17053.91, to the extent that this amount is not fully allocated in any calendar year, the unused portion shall become available in subsequent calendar years for allocation to other\n\t\t\t\t\t\ttaxpayers, except those taxpayers subject to subparagraph (A) of paragraph (2) of subdivision (i) of Section 17053.91.", by rfl⟩
def clause3121 : Clause snapshot :=
  ⟨(103, 16), "RTC23692.20265153", 2, "(2) The maximum credit allowed pursuant to this section shall ",
   .amount "not exceed" 5000000, " per taxpayer.", by rfl⟩
def clause3122 : Clause snapshot :=
  ⟨(103, 16), "RTC23692.20265153", 42, "(C) A taxpayer shall be allocated a tax credit pursuant to the taxpayer’s tax credit allocation upon receipt by the California Tax Credit Allocation Committee of a cost certification for the qualified rehabilitation expenditures. For projects with qualified rehabilitation expenditures ",
   .amount "in excess of" 250000, ", the cost certification shall be issued by a licensed certified public accountant.", by rfl⟩
def clause3123 : Clause snapshot :=
  ⟨(103, 17), "RTC23695.20263448", 4, "(A) Twenty percent of the qualified expenditures\n\t\t\t\t\t\tattributable to the production of a qualified motion picture in California, including, but not limited to, a feature, ",
   .amount "up to" 100000000, " in qualified expenditures, or a television series that relocated to California that is in its second or subsequent years of receiving a tax credit allocation pursuant to this section or Section 23685.", by rfl⟩
def clause3124 : Clause snapshot :=
  ⟨(103, 17), "RTC23695.20263448", 6, "(C) Twenty-five percent of the qualified expenditures, ",
   .amount "up to" 10000000, ", attributable to the production of a qualified motion picture that is an independent film.", by rfl⟩
def clause3125 : Clause snapshot :=
  ⟨(103, 17), "RTC23695.20263448", 172, "(B) ",
   .deadline true 60, " the allocation period, any unused amount within a category or categories shall be first reallocated to the category described in clause\n\t\t\t\t\t\t(iv) of subparagraph (A) and, if any unused amount remains, reallocated to another category or categories with a higher demand as determined by the California Film Commission.", by rfl⟩
def clause3126 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 4, "(i) In the case of a feature, ",
   .amount "up to" 120000000, ".", by rfl⟩
def clause3127 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 5, "(ii) In the case of a miniseries or limited series described in clause (ii) of subparagraph (A) of paragraph (19) of subdivision (b), ",
   .amount "up to" 120000000, ".", by rfl⟩
def clause3128 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 6, "(iii) In the case of a television series described in clause (iii) or clause (v) of subparagraph (A) of paragraph (19) of subdivision (b), ",
   .amount "up to" 120000000, " per season.", by rfl⟩
def clause3129 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 7, "(iv) In the case of an independent film, ",
   .amount "up to" 20000000, ".", by rfl⟩
def clause3130 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 62, "(iv) (I) Except as provided in subclause (II), principal photography of the qualified motion picture commences after the date on which the application is approved by the California Film Commission, but no later than 180 days after the date of that approval if the qualified motion picture has a budget with qualified expenditures of ",
   .amount "less than" 100000000, ", and no later than 240 days after the date of that approval in the case of a qualified\n\t\t\t\t\t\tmotion picture with a budget of qualified expenditures with at least one hundred million dollars ($100,000,000), unless death, disability, or disfigurement of the director or of a principal cast member; an act of God, including, but not limited to, fire, flood, earthquake, storm, hurricane, or other natural disaster; terrorist activities; or government sanction has directly prevented a production’s ability to begin principal photography within the prescribed 180- or 240-day commencement period.", by rfl⟩
def clause3131 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 62, "(iv) (I) Except as provided in subclause (II), principal photography of the qualified motion picture commences after the date on which the application is approved by the California Film Commission, but no later than 180 days after the date of that approval if the qualified motion picture has a budget with qualified expenditures of less than one hundred million dollars ($100,000,000), and no later than 240 days after the date of that approval in the case of a qualified\n\t\t\t\t\t\tmotion picture with a budget of qualified expenditures with ",
   .amount "at least" 100000000, ", unless death, disability, or disfigurement of the director or of a principal cast member; an act of God, including, but not limited to, fire, flood, earthquake, storm, hurricane, or other natural disaster; terrorist activities; or government sanction has directly prevented a production’s ability to begin principal photography within the prescribed 180- or 240-day commencement period.", by rfl⟩
def clause3132 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 181, "(I) A diversity workplan ",
   .deadline false 30, " receiving a credit allocation letter. The workplan shall be consistent with the diversity workplan checklist to address diversity and be broadly reflective of California’s population in terms of race, ethnicity, gender, disability status, and veteran status, and shall include all of the following:", by rfl⟩
def clause3133 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 190, "(v) This subparagraph shall not apply to an independent film with qualified expenditures of ",
   .amount "or less" 10000000, ".", by rfl⟩
def clause3134 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 241, "(i) Independent\n\t\t\t\t\t\tfilms with qualified expenditures of ",
   .amount "or less" 10000000, " shall be allocated 5 percent of the amount specified in paragraph (1). Independent films with qualified expenditures in excess of ten million dollars ($10,000,000) shall be allocated 5 percent of the amount specified in paragraph (1). These amounts shall be in addition to any unused allocation credit amount, if any, for the preceding fiscal year as described in subparagraph (B) of paragraph (1).", by rfl⟩
def clause3135 : Clause snapshot :=
  ⟨(103, 19), "RTC23698.1.202634410", 241, "(i) Independent\n\t\t\t\t\t\tfilms with qualified expenditures of ten million dollars ($10,000,000) or less shall be allocated 5 percent of the amount specified in paragraph (1). Independent films with qualified expenditures ",
   .amount "in excess of" 10000000, " shall be allocated 5 percent of the amount specified in paragraph (1). These amounts shall be in addition to any unused allocation credit amount, if any, for the preceding fiscal year as described in subparagraph (B) of paragraph (1).", by rfl⟩
def clause3136 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 4, "(i) (I) In the case of a feature, ",
   .amount "up to" 100000000, ".", by rfl⟩
def clause3137 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 5, "(II) Notwithstanding subclause (I), for taxable years beginning on or after January 1, 2025, and only for purposes of the credit allowed in subdivision (k), in the case of a feature, ",
   .amount "up to" 120000000, ".", by rfl⟩
def clause3138 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 6, "(ii) (I) In the case of a miniseries described in clause (ii) of subparagraph (A) of paragraph (18) of subdivision (b), ",
   .amount "up to" 100000000, ".", by rfl⟩
def clause3139 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 7, "(II) Notwithstanding subclause (I), for taxable years beginning on or after January 1, 2025, and only for purposes of the credit allowed in subdivision (k), in the case of a miniseries\n\t\t\t\t\t\tdescribed in clause (ii) of subparagraph (A) of paragraph (18) of subdivision (b), ",
   .amount "up to" 120000000, ".", by rfl⟩
def clause3140 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 8, "(iii) (I) In the case of a television series described in clause (iii) or clause (v) of subparagraph (A) of paragraph (18) of subdivision (b), ",
   .amount "up to" 100000000, " per season.", by rfl⟩
def clause3141 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 9, "(II) Notwithstanding subclause (I), for taxable years beginning on or after January 1, 2025, and only for purposes of the credit allowed in subdivision (k), in the case of a television series described in clause (iii) or clause (v) of subparagraph (A) of paragraph (18) of subdivision (b), ",
   .amount "up to" 120000000, ".", by rfl⟩
def clause3142 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 10, "(iv) In the case of an independent film, ",
   .amount "up to" 10000000, ".", by rfl⟩
def clause3143 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 67, "(iv) Principal photography of the qualified motion picture commences after the date on which the application is approved by the California\n\t\t\t\t\t\tFilm Commission, but no later than 180 days after the date of that approval if the qualified motion picture has a budget with qualified expenditures of ",
   .amount "less than" 100000000, ", and no later than 240 days after the date of that approval in the case of a qualified motion picture with a budget of qualified expenditures with at least one hundred million dollars ($100,000,000), unless death, disability, or disfigurement of the director or of a principal cast member; an act of God, including, but not limited to, fire, flood, earthquake, storm, hurricane, or other natural disaster; terrorist activities; or government sanction has directly prevented a production’s ability to begin principal photography within the prescribed 180- or 240-day commencement period.", by rfl⟩
def clause3144 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 67, "(iv) Principal photography of the qualified motion picture commences after the date on which the application is approved by the California\n\t\t\t\t\t\tFilm Commission, but no later than 180 days after the date of that approval if the qualified motion picture has a budget with qualified expenditures of less than one hundred million dollars ($100,000,000), and no later than 240 days after the date of that approval in the case of a qualified motion picture with a budget of qualified expenditures with ",
   .amount "at least" 100000000, ", unless death, disability, or disfigurement of the director or of a principal cast member; an act of God, including, but not limited to, fire, flood, earthquake, storm, hurricane, or other natural disaster; terrorist activities; or government sanction has directly prevented a production’s ability to begin principal photography within the prescribed 180- or 240-day commencement period.", by rfl⟩
def clause3145 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 206, "(i) Independent films with qualified expenditures of ten million\n\t\t\t\t\t\tdollars ($10,000,000) or less shall be allocated 4.8 percent of the amount specified in paragraph (1). Independent films with qualified expenditures ",
   .amount "in excess of" 10000000, " shall be allocated 3.2 percent of the amount specified in paragraph (1). These amounts shall be in addition to any unused allocation credit amount, if any, for the preceding fiscal year as described in subparagraph (B) of paragraph (1).", by rfl⟩
def clause3146 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 221, "(ii) Actual construction or renovation expenditures are ",
   .amount "not less than" 25000000, " of actual construction or renovation expenditures made over not more than five continuous calendar years.", by rfl⟩
def clause3147 : Clause snapshot :=
  ⟨(103, 20), "RTC23698.20263449", 227, "(ii) During the production period, the qualified motion picture pays or incurs ",
   .amount "at least" 5000000, " in qualified wages for filming on a soundstage or soundstages certified as a certified studio construction project.", by rfl⟩
def clause3148 : Clause snapshot :=
  ⟨(104, 15), "RTC23701r.2020593", 1, "(b) For purposes of this section, the political organization taxable income of any organization for any taxable year is an amount equal to the excess ",
   .amount "over" 100, " (if any) of—", by rfl⟩
def clause3149 : Clause snapshot :=
  ⟨(104, 17), "RTC23701t.200362291", 13, "(1) For purposes of this section, the term “homeowners’ association taxable income” of any organization for any taxable year means an amount equal to the excess ",
   .amount "over" 100, " (if any) of—", by rfl⟩
def clause3150 : Clause snapshot :=
  ⟨(105, 18), "RTC23712.20101461", 4, "(b) For taxable years beginning before January 1, 2002, Section 530(b)(1) of the Internal Revenue Code, relating to Coverdell education savings account, is modified to additionally require that upon the date that the designated beneficiary becomes 30 years of age, any balance to the credit of the beneficiary shall be distributed ",
   .deadline false 30, " the date the beneficiary becomes 30 years of age to that beneficiary.", by rfl⟩
def clause3151 : Clause snapshot :=
  ⟨(106, 8), "RTC23772.2020594", 5, "(ii) An organization (other than a private foundation as defined in Section 23709), the gross receipts of which in each taxable year are normally ",
   .amount "not more than" 50000, ", or", by rfl⟩
def clause3152 : Clause snapshot :=
  ⟨(106, 8), "RTC23772.2020594", 39, "(1) In the case of a failure to\n\t\t\t\t\t\tfile a return required under this section on the date and in the manner prescribed therefor (determined with regard to any extension of time for filing), unless it is shown that the failure is due to reasonable cause, there shall be paid (on notice and demand by the Franchise Tax Board and in the same manner as tax) by the exempt organization or trust failing so to file, five dollars ($5) for each month or part thereof during which the failure continues, but the total amount imposed hereunder on any organization for failure to file any return may ",
   .amount "not exceed" 40, ".", by rfl⟩
def clause3153 : Clause snapshot :=
  ⟨(106, 8), "RTC23772.2020594", 40, "(2) The Franchise Tax Board may make written demand upon a private foundation failing to file under paragraph (1) of this subdivision specifying therein a reasonable future date by which the filing shall be made, and if the filing is not made on or before that\n\t\t\t\t\t\tdate, and unless it is shown that failure so to file is due to reasonable cause, there shall be paid (on notice and demand by the Franchise Tax Board and in the same manner as tax) by the person failing so to file, in addition to the penalty prescribed in paragraph (1), a penalty of five dollars ($5) each month or part thereof after the expiration of the time specified in the written demand during which the failure continues, but the total amount imposed hereunder on all persons for the failure to file shall ",
   .amount "not exceed" 25, ". If more than one person is liable under this paragraph for a failure to file, all of those persons shall be jointly and severally liable with respect to the failure. The term “person” as used herein means any officer, director, trustee, employee, member, or other individual who is under a duty to perform the act in respect of which the violation occurs.", by rfl⟩
def clause3154 : Clause snapshot :=
  ⟨(111, 4), "RTC24356.202523193", 1, "(2) If in any one taxable year the cost of Section 24349 property with respect to which the taxpayer may elect an allowance under paragraph (1) for that taxable year ",
   .amount "exceeds" 10000, ", then paragraph (1) applies with respect to those items selected by the taxpayer, but only to the\n\t\t\t\t\t\textent of an aggregate cost of ten thousand dollars ($10,000).", by rfl⟩
def clause3155 : Clause snapshot :=
  ⟨(111, 4), "RTC24356.202523193", 3, "(2) Section 179(b)(1) of the Internal Revenue Code, relating to dollar limitation, does not apply and in lieu thereof, the aggregate cost that may be taken into account under Section 179(a) of the Internal Revenue Code, for any taxable year, shall ",
   .amount "not exceed" 25000, ".", by rfl⟩
def clause3156 : Clause snapshot :=
  ⟨(111, 4), "RTC24356.202523193", 4, "(3) Section 179(b)(2) of the Internal Revenue Code, relating to reduction in limitation, does not apply and in lieu thereof, the limitation under paragraph\n\t\t\t\t\t\t(2), for any taxable year, shall be reduced, but not below zero, by the amount by which the cost of Section 179 property, as defined in Section 179(d)(1) of the Internal Revenue Code, except as otherwise provided, that is placed in service during the taxable year, ",
   .amount "exceeds" 200000, ".", by rfl⟩
def clause3157 : Clause snapshot :=
  ⟨(111, 15), "RTC24357.9.20023550", 17, "(2) ",
   .deadline true 30, " that contribution, the private foundation does both of the following:", by rfl⟩
def clause3158 : Clause snapshot :=
  ⟨(112, 12), "RTC24383.2000862153", 6, "(g) The deduction authorized by this section shall ",
   .amount "not exceed" 15000, " with respect to any taxpayer for any taxable year.", by rfl⟩
def clause3159 : Clause snapshot :=
  ⟨(112, 14), "RTC24402.2000862154", 22, "(C) that stock and position are clearly identified in the taxpayer’s records ",
   .deadline false 30, " the date of the enactment of the act adding this subdivision.", by rfl⟩
def clause3160 : Clause snapshot :=
  ⟨(112, 21), "RTC24407.200569166", 3, "(B) Five thousand dollars ($5,000), reduced, but not below zero, by an amount equal to the excess of the amount of the taxpayer’s organizational expenditures treated as deferred expenses under subdivision (a) ",
   .amount "over" 50000, ".", by rfl⟩
def clause3161 : Clause snapshot :=
  ⟨(113, 5), "RTC24416.202623636", 48, "(1) “Eligible small business” means any trade or business that has gross receipts, less returns and allowances, of ",
   .amount "less than" 1000000, " during the income year.", by rfl⟩
def clause3162 : Clause snapshot :=
  ⟨(113, 6), "RTC24416.21.202623641", 7, "(d)  The disallowance of any net operating loss deduction for any taxable year beginning on or after January 1, 2008, and before January 1, 2010, pursuant to subdivision (a) shall not apply to a taxpayer with income subject to tax under this part of ",
   .amount "less than" 500000, " for the taxable year.", by rfl⟩
def clause3163 : Clause snapshot :=
  ⟨(113, 6), "RTC24416.21.202623641", 8, "(e) (1) The disallowance of any net operating loss deduction for any taxable year beginning on or after January 1, 2010, and before January 1, 2012, pursuant to subdivision (a) shall not apply to a taxpayer with preapportioned income of ",
   .amount "less than" 300000, " for the taxable year.", by rfl⟩
def clause3164 : Clause snapshot :=
  ⟨(113, 8), "RTC24416.23.2022321", 5, "(c) The disallowance of any net operating loss deduction for any taxable year beginning on or after January 1, 2020, and before January 1, 2022, pursuant to subdivision (a) shall not apply to a taxpayer with income subject to tax under this part of ",
   .amount "less than" 1000000, " for the taxable year.", by rfl⟩
def clause3165 : Clause snapshot :=
  ⟨(113, 9), "RTC24416.24.20244213", 5, "(c) The disallowance of any net operating loss deduction for any taxable year beginning on or after January 1, 2024, and before January 1, 2027, pursuant to subdivision (a) shall not apply to a taxpayer with income subject to tax under this part of ",
   .amount "less than" 1000000, " for the taxable year.", by rfl⟩
def clause3166 : Clause snapshot :=
  ⟨(115, 9), "RTC24602.2000862172", 2, "(c) (1) This section shall apply only to those stock options that are issued on or after January 1, 1997, and before January 1, 2002, by a corporation to its employee and are exercised by the employee, while employed by the corporation that issued those stock options (or within three months thereof, or within one year thereof if permanently and totally disabled as defined in Section 22(e)(3) of the Internal Revenue Code), during the taxable\n\t\t\t\t\t\tyear with respect to any class of shares, or combination thereof, issued by the corporation, to the extent that the number of shares transferable by the exercise of the options does not exceed a total of 1,000 and have a combined fair market value of ",
   .amount "less than" 100000, ". The combined fair market value of any stock shall be determined as of the time the option with respect to that stock is granted.", by rfl⟩
def clause3167 : Clause snapshot :=
  ⟨(120, 12), "RTC2503.2.20041945", 1, "(b) The tax collector for any city, county, or city and county may, in his or her discretion, require any taxpayer, or any paying agent of a taxpayer or taxpayers, who makes an aggregate payment of ",
   .amount "or more" 50000, " on the two most recent regular installments on the secured roll or on the one installment of the most recent unsecured tax roll, to make subsequent payments by electronic funds transfer.", by rfl⟩
def clause3168 : Clause snapshot :=
  ⟨(121, 15), "RTC25112.2000862220", 10, "(c) If the failure continues for more than 90 days after the date on which the Franchise Tax Board mails notice of that failure to the taxpayer, the taxpayer shall pay a penalty (in addition to the amount required under subdivision (a)) of one thousand dollars ($1,000) for each 30-day period (or fraction thereof) during which the failure continues after the expiration of the\n\t\t\t\t\t\t90-day period. The increase in any penalty under this subdivision shall ",
   .amount "not exceed" 24000, ".", by rfl⟩
def clause3169 : Clause snapshot :=
  ⟨(122, 15), "RTC25136.1.20129", 13, "(5) “Minimum investment requirement” means qualified expenditures of ",
   .amount "not less than" 250000000, " by a combined reporting group during the calendar year that includes the beginning of the taxable year.", by rfl⟩
def clause3170 : Clause snapshot :=
  ⟨(123, 7), "RTC254.5.20183756", 16, "(f) If a welfare exemption or veterans’ organization exemption on the property has been incorrectly allowed, an escape assessment as provided by Article 4 (commencing with Section 531) of Chapter 3 in the amount of the exemption, with interest as provided in Section 506, shall be made, and a penalty shall be assessed for any failure to notify the assessor as required by this section in an amount equaling 10 percent of the escape assessment, but may ",
   .amount "not exceed" 250, ".", by rfl⟩
def clause3171 : Clause snapshot :=
  ⟨(123, 21), "RTC257.20022143", 9, "If a religious exemption has been incorrectly allowed, an escape assessment as allowed by Article 4 (commencing with Section 531) of Chapter 3 in the amount of the exemption with interest as provided in Section 506 shall be made, together with a penalty for failure to notify the assessor, where applicable, in the amount of 10 percent of the assessment, but may ",
   .amount "not exceed" 250, " in tax liability.", by rfl⟩
def clause3172 : Clause snapshot :=
  ⟨(125, 5), "RTC2611.4.199252315", 0, "Any county department, officer or employee may refrain from collecting any tax, assessment, penalty or cost, license fees or money owing to the county where the amount to be collected is ",
   .amount "or less" 20, ". Nothing in this section shall be construed as releasing any person from the payment of any tax, assessment, penalty or cost, license fee or any other money which is due and owing to the county.", by rfl⟩
def clause3173 : Clause snapshot :=
  ⟨(125, 6), "RTC2611.5.20192582", 0, "(a) At the option of a county and when authorized by resolution of the board of supervisors pursuant to Article 4 (commencing with Section 29370) of Chapter 2 of Division 3 of Title 3 of the Government Code, a cash difference fund may be used to increase the amount tendered to the county for the payment of any tax, assessments, penalty, cost, or interest that is due and owing the county, when a difference of ",
   .amount "or less" 20, " exists. A record of each use of the fund shall be maintained, containing sufficient information to identify the name of the person whose account was credited and listing the amount of the difference.", by rfl⟩
def clause3174 : Clause snapshot :=
  ⟨(125, 6), "RTC2611.5.20192582", 2, "(c) When an amount paid to the county on any tax, assessment, penalty, cost, and interest exceed the amount due the county and the excess does ",
   .amount "not exceed" 20, ", the excess amount may be deposited into the overage\n\t\t\t\t  account. If the excess amount is not so deposited, it shall be refunded to the person making the payment.", by rfl⟩
def clause3175 : Clause snapshot :=
  ⟨(125, 22), "RTC2621.20224512", 0, "After the second installment of taxes on the secured roll is delinquent, the tax collector shall collect a cost of ",
   .amount "up to" 55, ", but no more than the actual cost, for preparing the delinquent tax records and giving notice of delinquency on each separate valuation on the secured roll of:", by rfl⟩
def clause3176 : Clause snapshot :=
  ⟨(126, 10), "RTC2635.20192583", 0, "When the amount of taxes paid exceeds the amount due by ",
   .amount "more than" 20, ", the tax collector shall send notice of the overpayment to the taxpayer. The notice shall be mailed to the taxpayer’s last known address and shall state the amount of overpayment and that a refund claim may be filed pursuant to Chapter 5 (commencing with Section 5096) of Part 9.", by rfl⟩
def clause3177 : Clause snapshot :=
  ⟨(126, 14), "RTC270.200277517", 3, "(b) Notwithstanding the provisions of subdivision (a), any tax or penalty or interest thereon ",
   .amount "exceeding" 250, " in total amount shall be canceled or refunded provided it is imposed upon property entitled to relief under subdivision (a) for which an appropriate claim for exemption has been filed.", by rfl⟩
def clause3178 : Clause snapshot :=
  ⟨(126, 23), "RTC2706.20224513", 0, "After the second installment of taxes on the secured roll is delinquent, the tax collector shall collect a cost of ",
   .amount "up to" 55, ", but no more than the actual cost, for preparing the delinquent tax records and giving notice of delinquency on each separate valuation on the secured roll of:", by rfl⟩
def clause3179 : Clause snapshot :=
  ⟨(127, 2), "RTC271.2025723", 5, "(c) Notwithstanding subdivision (b), any tax or penalty or interest thereon ",
   .amount "exceeding" 250, " in total amount shall be canceled or refunded provided it is imposed upon property entitled to relief under subdivision (b) for which an appropriate claim for exemption has been filed.", by rfl⟩
def clause3180 : Clause snapshot :=
  ⟨(127, 11), "RTC276.2010328211", 3, "(b) If a late-filed claim for the one-hundred-fifty-thousand-dollar ($150,000) exemption is filed in conjunction with a timely filed claim for the one-hundred-thousand-dollar ($100,000) exemption, the amount of any exemption allowed under the late-filed claim\n\t\t\t\t  under subdivision (a) shall be determined on the basis of that portion of the exemption amount, otherwise available under subdivision (a), that ",
   .amount "exceeds" 100000, ".", by rfl⟩
def clause3181 : Clause snapshot :=
  ⟨(127, 20), "RTC2782.2009173", 0, "If a replicated tax payment is not returned to the tendering party within 60 days of becoming final, as provided in this chapter, the county shall, in addition to returning the replicated payment as soon as practicable, pay the tendering party interest, if that interest is ",
   .amount "or more" 10, ", on the amount of replicated payment at the rate provided in Section 5151. The interest shall be computed for the period beginning 60 days after the replicated payment becomes final to the date the replicated payment is returned to the tendering party.", by rfl⟩
def clause3182 : Clause snapshot :=
  ⟨(130, 15), "RTC2958.1976828", 4, "(c) A fee of ",
   .amount "not exceeding" 15, " for each seizure which may be charged by the tax collector making the seizure.", by rfl⟩
def clause3183 : Clause snapshot :=
  ⟨(132, 0), "RTC30101.7.20254625", 19, "(e) Any violation of this section by any person is a misdemeanor. Each offense shall be punishable by a fine ",
   .amount "not to exceed" 5000, ", or imprisonment not to exceed one year in a county jail,\n\t\t\t\t\t\tor both the fine and imprisonment. The amount of any fines assessed shall be deposited in the Cigarette and Tobacco Products Compliance Fund.", by rfl⟩
def clause3184 : Clause snapshot :=
  ⟨(132, 0), "RTC30101.7.20254625", 22, "(1) A civil penalty of ",
   .amount "not less than" 1000, " and\n\t\t\t\t\t\tnot more than two thousand dollars ($2,000) for the first violation.", by rfl⟩
def clause3185 : Clause snapshot :=
  ⟨(132, 0), "RTC30101.7.20254625", 22, "(1) A civil penalty of not less than one thousand dollars ($1,000) and\n\t\t\t\t\t\t",
   .amount "not more than" 2000, " for the first violation.", by rfl⟩
def clause3186 : Clause snapshot :=
  ⟨(132, 0), "RTC30101.7.20254625", 23, "(2) A civil penalty of ",
   .amount "not less than" 2500, " and not more than three thousand five hundred dollars ($3,500) for the second violation within a five-year period.", by rfl⟩
def clause3187 : Clause snapshot :=
  ⟨(132, 0), "RTC30101.7.20254625", 23, "(2) A civil penalty of not less than two thousand five hundred dollars ($2,500) and ",
   .amount "not more than" 3500, " for the second violation within a five-year period.", by rfl⟩
def clause3188 : Clause snapshot :=
  ⟨(132, 0), "RTC30101.7.20254625", 24, "(3) A civil penalty of ",
   .amount "not less than" 4000, " and not more than five thousand dollars ($5,000) for the third violation within a five-year period.", by rfl⟩
def clause3189 : Clause snapshot :=
  ⟨(132, 0), "RTC30101.7.20254625", 24, "(3) A civil penalty of not less than four thousand dollars ($4,000) and ",
   .amount "not more than" 5000, " for the third violation within a five-year period.", by rfl⟩
def clause3190 : Clause snapshot :=
  ⟨(132, 0), "RTC30101.7.20254625", 25, "(4) A civil penalty of ",
   .amount "not less than" 5500, " and not more than six thousand five hundred dollars ($6,500) for a fourth violation within a five-year period.", by rfl⟩
def clause3191 : Clause snapshot :=
  ⟨(132, 0), "RTC30101.7.20254625", 25, "(4) A civil penalty of not less than five thousand five hundred dollars ($5,500) and ",
   .amount "not more than" 6500, " for a fourth violation within a five-year period.", by rfl⟩
def clause3192 : Clause snapshot :=
  ⟨(133, 6), "RTC30130.57.20164.1", 2, "(b) Moneys from the California Healthcare, Research and Prevention Tobacco Tax Act of 2016 Fund shall be used to reimburse the independent nonpartisan California State Auditor ",
   .amount "up to" 400000, " annually for actual costs incurred to conduct each of the audits required by Section 30130.56 for the purpose of providing public transparency and ensuring that the revenues generated by this article are used for healthcare, tobacco use prevention and research.", by rfl⟩
def clause3193 : Clause snapshot :=
  ⟨(134, 11), "RTC30165.1.20224546", 13, "(b) Every tobacco product manufacturer whose cigarettes are sold in this state, whether directly or through a\n\t\t\t\t  distributor, retailer, or similar intermediary or intermediaries, shall execute and deliver on a form and in the manner prescribed by the Attorney General, a certification to the Attorney General no later than April 30 of each year that, as of the date of the certification, the tobacco product manufacturer is either a participating manufacturer that has made all payments calculated by the independent auditor to be due under the Master Settlement Agreement, except to the extent the participating manufacturer is disputing any of the payments, or is a nonparticipating manufacturer in full compliance with Article 3 (commencing with Section 104555) of Chapter 1 of Part 3 of Division 103 of the Health and Safety Code, including all installment payments required by that article and this section, and any regulations adopted pursuant to those provisions. A tobacco product manufacturer located outside of the United States shall provide to the Attorney General and keep current, the names, and addresses, including email\n\t\t\t\t  addresses, of all importers that sell or will be selling their cigarettes in this state and shall cause each importer to provide to the Attorney General a copy of a valid importer permit issued by the United States Treasury, Alcohol and Tobacco Tax and Trade Bureau, and the importer license issued by the department. The importers who sell or will be selling their cigarettes in this state shall obtain and maintain a license as an importer in compliance with Division 8.6 (commencing with Section 22970) of the Business and Professions Code. Any person who makes a certification pursuant to this subdivision that asserts the truth of any material matter that the person knows to be false is guilty of a misdemeanor punishable by imprisonment of up to one year in the county jail, or a fine of ",
   .amount "not more than" 1000, ", or both the imprisonment and the fine.", by rfl⟩
def clause3194 : Clause snapshot :=
  ⟨(134, 11), "RTC30165.1.20224546", 120, "(A) Impose a civil\n\t\t\t\t  penalty to be paid to the General Fund ",
   .amount "not to exceed" 1000, " for each day the nonparticipating manufacturer fails to timely, completely, and accurately certify to the Attorney General.", by rfl⟩
def clause3195 : Clause snapshot :=
  ⟨(134, 11), "RTC30165.1.20224546", 132, "(m) No person shall be issued a distributor’s license pursuant to Section 30140 unless that person has certified in writing that the person will comply fully with this section. Any person who makes a certification pursuant to this subdivision that asserts the truth of any material matter that the person knows to be false is guilty of a misdemeanor punishable by imprisonment of up to one year in the county jail, or a fine of ",
   .amount "not more than" 1000, ", or both the imprisonment and the fine.", by rfl⟩
def clause3196 : Clause snapshot :=
  ⟨(134, 23), "RTC30174.1961884", 0, "If the amount specified in the determination made under this article is not paid ",
   .deadline false 10, " service of the notice upon the distributor, the determination becomes final unless a petition for redetermination is filed with the board within the 10-day period. The determination is due and payable when it becomes final and the amounts determined, exclusive of interest and penalties, shall bear interest at the rate prescribed by Section 30171.", by rfl⟩
def clause3197 : Clause snapshot :=
  ⟨(135, 22), "RTC30190.200551910", 0, "(a) Any person whose estimated tax liability under this part averages ",
   .amount "or more" 20000, " per month, as determined by the board pursuant to methods of calculation prescribed by the board, shall remit amounts due by an electronic funds transfer under procedures prescribed by the board.", by rfl⟩
def clause3198 : Clause snapshot :=
  ⟨(135, 22), "RTC30190.200551910", 1, "(b) Any person whose estimated tax liability under this part averages ",
   .amount "less than" 20000, " per month may elect to remit\n\t\t\t\t\t\tamounts due by electronic funds transfer with the approval of the board.", by rfl⟩
def clause3199 : Clause snapshot :=
  ⟨(135, 22), "RTC30190.200551910", 6, "(g) In determining whether a person’s estimated tax liability averages ",
   .amount "or more" 20000, " per month, the board may consider tax returns filed pursuant to this part and any other information in the board’s possession.", by rfl⟩
def g3000 := [clause3000, clause3001, clause3002, clause3003, clause3004, clause3005, clause3006, clause3007, clause3008, clause3009, clause3010, clause3011, clause3012, clause3013, clause3014, clause3015, clause3016, clause3017, clause3018, clause3019, clause3020, clause3021, clause3022, clause3023, clause3024, clause3025, clause3026, clause3027, clause3028, clause3029, clause3030, clause3031, clause3032, clause3033, clause3034, clause3035, clause3036, clause3037, clause3038, clause3039, clause3040, clause3041, clause3042, clause3043, clause3044, clause3045, clause3046, clause3047, clause3048, clause3049, clause3050, clause3051, clause3052, clause3053, clause3054, clause3055, clause3056, clause3057, clause3058, clause3059, clause3060, clause3061, clause3062, clause3063, clause3064, clause3065, clause3066, clause3067, clause3068, clause3069, clause3070, clause3071, clause3072, clause3073, clause3074, clause3075, clause3076, clause3077, clause3078, clause3079, clause3080, clause3081, clause3082, clause3083, clause3084, clause3085, clause3086, clause3087, clause3088, clause3089, clause3090, clause3091, clause3092, clause3093, clause3094, clause3095, clause3096, clause3097, clause3098, clause3099, clause3100, clause3101, clause3102, clause3103, clause3104, clause3105, clause3106, clause3107, clause3108, clause3109, clause3110, clause3111, clause3112, clause3113, clause3114, clause3115, clause3116, clause3117, clause3118, clause3119, clause3120, clause3121, clause3122, clause3123, clause3124, clause3125, clause3126, clause3127, clause3128, clause3129, clause3130, clause3131, clause3132, clause3133, clause3134, clause3135, clause3136, clause3137, clause3138, clause3139, clause3140, clause3141, clause3142, clause3143, clause3144, clause3145, clause3146, clause3147, clause3148, clause3149, clause3150, clause3151, clause3152, clause3153, clause3154, clause3155, clause3156, clause3157, clause3158, clause3159, clause3160, clause3161, clause3162, clause3163, clause3164, clause3165, clause3166, clause3167, clause3168, clause3169, clause3170, clause3171, clause3172, clause3173, clause3174, clause3175, clause3176, clause3177, clause3178, clause3179, clause3180, clause3181, clause3182, clause3183, clause3184, clause3185, clause3186, clause3187, clause3188, clause3189, clause3190, clause3191, clause3192, clause3193, clause3194, clause3195, clause3196, clause3197, clause3198, clause3199]
end California.Statute
