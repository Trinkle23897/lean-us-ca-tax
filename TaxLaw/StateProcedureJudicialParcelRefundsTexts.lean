import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.StateProcedureJudicialParcelRefundsLaw
open Lean

inductive Code where
  | ca5141
  | ca5142
  | ca5145
  | ca5145x5
  | ca5146
  | ca5147
  | ca5148
  | ca5151
  | ca5161
  | ca5303
  | ca5367
  | ca5720x6
  | ca5722
  | ca5765
  | ca5790
  | ca5096x3
  | ca2503x2
  | ca2509
  | ca2510
  | ca2505
  | ca2511x1
  | ca2512
  | ca2513
  | ca2514
  | ca2515
  | ca2601
  | ca2609
  | ca2611
  | ca2611x2
  | ca2611x6
  | ca2612x5
  | ca2615
  | ca2615x6
  | ca2910x5
  | ca2913
  | ca2611x5
  | ca2611x7
  | ca2616
  | ca2623
  | ca2626
  | ca2627
  | ca2910x1
  | ca2922
  | ca2922x5
  | ca2951
  | ca2953
  | ca2954
  | ca2958
  | ca3006
  | ca3101
  | ca3107
  | ca3205
  | ca2152
  | ca2188x2
  | ca2188x4
  | ca2188x5
  | ca2188x6
  | ca2188x7
  | ca2188x8
  | ca2188x9
  | ca2188x10
  | ca2189
  | ca2189x3
  | ca2189x7
  | ca2189x5
  | ca2189x6
  | ca2190
  | ca2191x3
  | ca2191x4
  | ca2194
  | ca2196
  | ca2191x6
  | ca2209
  | ca2227
  | ca2228x1
  | ca2228
  | ca2229
  | ca2230
  | ca2241
  | ca2233
  | ca2237x2
  | ca2261x1
  | ca2262
  | ca2263x1
  | ca2263
  | ca2263x4
  | ca2264
  | ca2266
  | ca2266x5
  | ca2266x1
  | ca2271
  | ca2271x1
  | ca2273
  | ca2273x1
  | ca2274
  | ca2280
  | ca2285
  | ca2286
  | ca2280x01
  | ca2287x5
  | ca2288
  | ca2307
  | ca2308
  | ca1603
  | ca1603x5
  | ca1604
  | ca1605
  | ca1605x5
  | ca1606
  | ca1609x4
  | ca1601
  | ca1610x8
  | ca1611x5
  | ca1614
  | ca1616
  | ca1630
  | ca1752x4
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .ca5141 => "5141"
  | .ca5142 => "5142"
  | .ca5145 => "5145"
  | .ca5145x5 => "5145.5"
  | .ca5146 => "5146"
  | .ca5147 => "5147"
  | .ca5148 => "5148"
  | .ca5151 => "5151"
  | .ca5161 => "5161"
  | .ca5303 => "5303"
  | .ca5367 => "5367"
  | .ca5720x6 => "5720.6"
  | .ca5722 => "5722"
  | .ca5765 => "5765"
  | .ca5790 => "5790"
  | .ca5096x3 => "5096.3"
  | .ca2503x2 => "2503.2"
  | .ca2509 => "2509"
  | .ca2510 => "2510"
  | .ca2505 => "2505"
  | .ca2511x1 => "2511.1"
  | .ca2512 => "2512"
  | .ca2513 => "2513"
  | .ca2514 => "2514"
  | .ca2515 => "2515"
  | .ca2601 => "2601"
  | .ca2609 => "2609"
  | .ca2611 => "2611"
  | .ca2611x2 => "2611.2"
  | .ca2611x6 => "2611.6"
  | .ca2612x5 => "2612.5"
  | .ca2615 => "2615"
  | .ca2615x6 => "2615.6"
  | .ca2910x5 => "2910.5"
  | .ca2913 => "2913"
  | .ca2611x5 => "2611.5"
  | .ca2611x7 => "2611.7"
  | .ca2616 => "2616"
  | .ca2623 => "2623"
  | .ca2626 => "2626"
  | .ca2627 => "2627"
  | .ca2910x1 => "2910.1"
  | .ca2922 => "2922"
  | .ca2922x5 => "2922.5"
  | .ca2951 => "2951"
  | .ca2953 => "2953"
  | .ca2954 => "2954"
  | .ca2958 => "2958"
  | .ca3006 => "3006"
  | .ca3101 => "3101"
  | .ca3107 => "3107"
  | .ca3205 => "3205"
  | .ca2152 => "2152"
  | .ca2188x2 => "2188.2"
  | .ca2188x4 => "2188.4"
  | .ca2188x5 => "2188.5"
  | .ca2188x6 => "2188.6"
  | .ca2188x7 => "2188.7"
  | .ca2188x8 => "2188.8"
  | .ca2188x9 => "2188.9"
  | .ca2188x10 => "2188.10"
  | .ca2189 => "2189"
  | .ca2189x3 => "2189.3"
  | .ca2189x7 => "2189.7"
  | .ca2189x5 => "2189.5"
  | .ca2189x6 => "2189.6"
  | .ca2190 => "2190"
  | .ca2191x3 => "2191.3"
  | .ca2191x4 => "2191.4"
  | .ca2194 => "2194"
  | .ca2196 => "2196"
  | .ca2191x6 => "2191.6"
  | .ca2209 => "2209"
  | .ca2227 => "2227"
  | .ca2228x1 => "2228.1"
  | .ca2228 => "2228"
  | .ca2229 => "2229"
  | .ca2230 => "2230"
  | .ca2241 => "2241"
  | .ca2233 => "2233"
  | .ca2237x2 => "2237.2"
  | .ca2261x1 => "2261.1"
  | .ca2262 => "2262"
  | .ca2263x1 => "2263.1"
  | .ca2263 => "2263"
  | .ca2263x4 => "2263.4"
  | .ca2264 => "2264"
  | .ca2266 => "2266"
  | .ca2266x5 => "2266.5"
  | .ca2266x1 => "2266.1"
  | .ca2271 => "2271"
  | .ca2271x1 => "2271.1"
  | .ca2273 => "2273"
  | .ca2273x1 => "2273.1"
  | .ca2274 => "2274"
  | .ca2280 => "2280"
  | .ca2285 => "2285"
  | .ca2286 => "2286"
  | .ca2280x01 => "2280.01"
  | .ca2287x5 => "2287.5"
  | .ca2288 => "2288"
  | .ca2307 => "2307"
  | .ca2308 => "2308"
  | .ca1603 => "1603"
  | .ca1603x5 => "1603.5"
  | .ca1604 => "1604"
  | .ca1605 => "1605"
  | .ca1605x5 => "1605.5"
  | .ca1606 => "1606"
  | .ca1609x4 => "1609.4"
  | .ca1601 => "1601"
  | .ca1610x8 => "1610.8"
  | .ca1611x5 => "1611.5"
  | .ca1614 => "1614"
  | .ca1616 => "1616"
  | .ca1630 => "1630"
  | .ca1752x4 => "1752.4"

def Code.words : Code → List String
  -- CA:5141@RTC5141.198712622
  | .ca5141 =>
    ["(a) An action brought under this article, except an action brought under Section 5148, shall be commenced within six months from and after the date that the board of supervisors or city council rejects a claim for refund in whole or in part.",
    "(b) Except as provided in subdivision (c), if the board of supervisors or city council fails to mail notice of its action on a claim for refund within six months after the claim is filed, the claimant may, prior to mailing of notice by the board of supervisors or city council of its action on the claim, consider the claim rejected and bring an action under this article.",
    "(c) If an applicant for the reduction of an assessment states in the application that the application is intended to constitute a claim for refund pursuant to Section 5097, the claim for refund shall be deemed denied on the date the final installment of the taxes extended on such assessment becomes delinquent or on the date the equalization board makes its final determination on the application, whichever is later."]
  -- CA:5142@RTC5142.19933878
  | .ca5142 =>
    ["(a) No action shall be commenced or maintained under this article, except under Section 5148, unless a claim for refund has first been filed pursuant to Article 1 (commencing with Section 5096).",
    "No recovery shall be allowed in any refund action upon any ground not specified in the refund claim.",
    "(b) When the person affected or his or her agent and the assessor stipulate that an application involves only nonvaluation issues, they may file a stipulation with the county board of equalization stating that issues in dispute do not involve valuation questions. To the extent possible, the stipulation shall also indicate the parties’ agreement as to the assessment amounts that would result under their respective positions on the issue or issues in dispute. The board shall accept or reject the stipulation, with or without conducting a hearing on the stipulation. The filing of, and the acceptance by the board of, a stipulation shall be deemed compliance with the requirement that the person affected file and prosecute an application for reduction under Chapter 1 (commencing with Section 1601) of Part 3 in order to exhaust administrative remedies. However, the filing of, and the acceptance by the board of, a stipulation under this subdivision shall not excuse or waive the requirement of a timely filing of a claim for refund.",
    "(c) Nothing in this subdivision shall be construed to deprive the county board of equalization of jurisdiction over nonvaluation issues in the absence of a contrary stipulation."]
  -- CA:5145@RTC5145.1983128134
  | .ca5145 =>
    ["(a) Notwithstanding the fact that all taxes on property have not been paid in full, the owner of that property may bring an action under Section 5140 at any time within six months after the rejection of a claim for the first installment under an installment plan of redemption pursuant to Article 2 (commencing with Section 4216) of Chapter 3 of Part 7, if the following requirements are satisfied:",
    "(1) The first installment payment is made within six months of the delinquency of the taxes being paid by installments.",
    "(2) If the balance of the unpaid tax liability remaining after the first installment payment has been made, plus penalties and interest thereon to the date of filing the actions, exceeds 662/3 percent of the full value of the property on which the taxes are a lien, as of the last equalized assessment roll, the taxpayer shall post a bond with the county tax collector in a sum equal to that excess or, in the alternative, pledge other property with the county tax collector in that amount as security. The requirement for a bond or additional security specified in this paragraph shall terminate when the balance of unpaid tax liability remaining after a subsequent installment payment, plus penalties and interest thereon to the date of such subsequent installment payment, no longer exceeds 662/3 percent of the full value of the property on which the taxes are a lien, as of the last equalized assessment roll. However, a new bond shall be posted or property pledged if, during the pendency of the action, the balance of unpaid tax liability, plus penalties and interest thereon, again exceeds 662/3 percent of the full value.",
    "(b) The right to maintain an action under this section shall terminate if there is a default of any obligation by the owner in the installment plan of redemption on the property.",
    "(c) If the owner does not recover the amount of taxes in dispute in an action brought under this section, he or she shall pay additional interest to the county or city equal to the difference between the interest he or she has paid under Article 2 (commencing with Section 4216) of Chapter 3 of Part 7 and the amount of interest the county or city would have earned on the funds in the impound account on the entire amount of tax determined by the court to be due, if the amount had been paid in equal installments on the tax delinquency dates."]
  -- CA:5145.5@RTC5145.5.199794113
  | .ca5145x5 =>
    ["(a) Notwithstanding the fact that all taxes on a property have not been paid in full, the owner of that property may, subject to the limitations set forth in subdivision (d), bring an action in accordance with Section 5140 at any time within six months after the rejection of a claim for the refund of the first installment that is paid under an installment plan for payment of escape assessments that is entered into pursuant to Section 4837.5.",
    "(b) The right to maintain an action pursuant to this section shall terminate if there is a default on the part of the assessee with respect to any obligation in the installment plan for payment of the escape assessment.",
    "(c) If the owner does not recover the amount of taxes in dispute in an action brought under this section, he or she shall pay additional interest to the county or city in an amount equal to the difference between the amount of interest he or she has paid under Section 506 and the amount of interest that the county or city would have earned in the impound account in connection with the entire amount of tax determined by the court to be due if that amount had been paid prior to delinquency.",
    "(d) (1) This section shall not apply in cases where the penalty pursuant to Section 503 has been added to the escape assessment and upheld by the appeals board or the county board of equalization.",
    "(2) This section shall apply to installment plans initiated by written requests filed with the tax collector on or after July 1, 1997."]
  -- CA:5146@RTC5146.198712625
  | .ca5146 =>
    ["If all or any portion of the taxes sought to be recovered were collected by officers of the county for a city or cities, an action must be brought against the county for the recovery of those taxes. When an action is filed against a county for taxes collected by the county on behalf of a city or cities, the county shall give notice of that action to the city or cities within 30 days of the county’s receipt of the summons and complaint. A fee shall be payable by the assessee in an amount prescribed by the court to cover the reasonable costs incurred by a county or counties in giving the required notice. Any city receiving notice of the action filed against the county may, within 30 days of the receipt of that notice, intervene in that action. Whether or not a city intervenes in the action, any judgment rendered for an assessee shall be entered exclusively against the county; however, the county shall be entitled to recover separately from the city or cities and other tax entities those taxes collected by the county on behalf of the city or cities and other tax entities which are subject to refund to the assessee as a result of the judgment. Payment to the taxpayer upon the judgment and any interest thereon may be deferred by the county until the apportionment of property tax revenue next following the date of the judgment, or as the county and the taxpayer may otherwise agree. Interest shall accrue during any deferral period unless the county and taxpayer otherwise agree. The county may if it chooses to do so offset the amount of the judgment and interest recoverable by it from the city or cities and other tax entities against amounts held in the county treasury therefor or against amounts due and payable thereto, including, but not limited to, property tax apportionments. The amount of the fee required by this section shall not be recoverable by the assessee in the action and no judgment entered in the action in favor of the assessee shall provide for the recovery of the fee.",
    "As used in this section, “county” includes a city and county.",
    "If all or any portion of the taxes sought to be recovered were levied on state-assessed property, property which the board has found ineligible for the welfare exemption pursuant to Section 254.5, or property as to which the board has reviewed the assessment pursuant to Section 11 of Article XIII of the Constitution, the board shall be joined as a party to the action."]
  -- CA:5147@RTC5147.199012634
  | .ca5147 =>
    ["(a) No refund action hereafter commenced shall be further prosecuted, and no further proceedings shall be had therein, and any refund action hereafter commenced shall be dismissed by the court in which the action was commenced, on the court’s own motion or on the motion of any defendant therein, unless the summons was issued and served and the return thereon was made within one year after the commencement of the action, except where the parties have filed a stipulation in writing that the time may be extended or the party against whom the action is prosecuted has made a general appearance in the action.",
    "(b) For purposes of this section, none of the following constitutes a general appearance in the action:",
    "(1) A stipulation pursuant to Section 583.230 of the Code of Civil Procedure extending the time within which service must be made.",
    "(2) A motion to dismiss made pursuant to this chapter, whether joined with a motion to quash service or a motion to set aside a default judgment, or otherwise.",
    "(3) An extension of time to plead after a motion to dismiss made pursuant to this chapter."]
  -- CA:5148@RTC5148.198712626
  | .ca5148 =>
    ["Notwithstanding Section 5140, an action to recover taxes levied on state-assessed property arising out of a dispute as to an assessment made pursuant to Section 721, including a dispute as to valuation, assessment ratio, or allocation of value for assessment purposes, shall be brought under this section. In any action brought under this section, the following requirements shall apply:",
    "(a) The action shall be brought by the state assessee. There shall be a single complaint with all parties joined therein with respect to disputes for any year.",
    "(b) The action shall name the board and the county or counties. When a county is named which collected taxes on behalf of a city or cities, the county shall give notice of that action to the city or cities within 30 days of receipt of advice from the board of the action. A fee shall be payable by the state assessee in an amount prescribed by the court to cover the reasonable costs incurred by a county or counties in giving that notice. Any city receiving notice of the action filed against the board and the county may, within 30 days of the receipt of that notice, intervene in that action. Whether or not a city intervenes in the action, any judgment rendered for an assessee shall be entered exclusively against the county; however, the county shall be entitled to recover separately from the city or cities and other tax entities those taxes collected by the county on behalf of the city or cities and other tax entities which are subject to refund to the assessee as the result of the judgment. Payment to the taxpayer upon the judgment and any interest thereon may be deferred by the county until the apportionment of property tax revenue next following the date of the judgment, or as the county and the taxpayer may otherwise agree. Interest shall accrue during any deferral period unless the county and taxpayer otherwise agree. The county may if it chooses to do so offset the amount of the judgment and interest recoverable by it from the city or cities and other tax entities against amounts held in the county treasury therefor or against amounts due and payable thereto, including, but not limited to, property tax apportionments. The amount of the fee required by this section shall not be recoverable by the assessee in the action and no judgment entered in the action in favor of the assessee shall provide for the recovery of the fee.",
    "As used in this section, “county” includes a city and county.",
    "(c) Service of the summons and complaint shall be only upon the board. The board shall serve as agent of the defendant county or counties for the purpose of service of process. A fee shall be payable by the state assessee in an amount prescribed by the court to cover all reasonable costs incurred by the board while acting in its capacity as agent for the defendant counties.",
    "(d) Venue of the action shall be in any county in which the Attorney General of California has an office or in which the state assessee has a significant presence.",
    "(e) The action shall be limited in the case of valuation and allocation disputes to the grounds specified in the following:",
    "(1) A petition for reassessment filed under Section 741, or any proceeding thereon.",
    "(2) A petition for correction of allocated assessment filed under Section 747, or any proceeding thereon.",
    "(f) A timely filed petition for reassessment or petition for correction of allocated assessment shall constitute a claim for refund if the petitioner states in the petition it is intended to so serve.",
    "(g) The action shall be commenced only after payment of the taxes in issue and within four years after the latest of the dates that the State Board of Equalization mailed its decision or its written findings and conclusions on the following:",
    "(1) A petition for reassessment filed under Section 741 and intended to constitute a claim for refund.",
    "(2) A petition for correction of allocated assessment filed under Section 747 and intended to constitute a claim for refund.",
    "(h) The action shall not be joined with any action filed under Section 5140.",
    "(i) Any refund of tax overpayments and any interest thereon, determined in any action brought under this section to be due shall be made by the defendant county or counties."]
  -- CA:5151@RTC5151.20249227
  | .ca5151 =>
    ["(a) Interest at the greater of 3 percent per annum or the county pool apportioned rate shall be paid, when that interest is ten dollars ($10) or more, on any amount refunded under Section 5096.7, or refunded to a taxpayer for any reason whatsoever. However, no interest shall be paid under the provisions of this section if the taxpayer has been given the notice required by Section 2635 and has failed to apply for the refund within 30 days after the mailing of that notice. For purposes of this section, “county pool apportioned rate” means the annualized rate of interest earned on the total amount of pooled idle funds from all accounts held by the county treasurer, in excess of the county treasurer’s administrative costs with respect to that amount, as of June 30 of the fiscal year preceding the date the refund is calculated by the auditor. For each fiscal year, the county treasurer shall advise the Controller of the county pool apportioned rate, and of computations made in deriving that rate, no later than 90 days after the end of that fiscal year. Any interest paid on a refund at a rate provided for by this subdivision as it read prior to January 1, 2009, shall be deemed to be correct.",
    "(b) The interest rate provided for in subdivision (a) does not apply to interest on refunds of those amounts of tax that became due and payable before March 1, 1993. Interest on refunds of amounts of a qualified tax shall be paid at that rate provided for by this section as it read prior to January 1, 1993. As used in this section, a “qualified tax” means a tax that became due and payable before March 1, 1993, and had not been refunded as of April 6, 1995. This subdivision shall not be construed to affect the interest paid on refunds of those amounts of tax that became due and payable before March 1, 1993, and have been refunded as of April 6, 1995.",
    "(c) (1) The interest computation period shall commence with the date of payment of the tax when any of the following applies:",
    "(A) A timely application for reduction in an assessment was filed, without regard to whether the refund ultimately results from a judgment or order of a court, an order of a board of equalization or assessment appeals board, or an assessor’s correction to the assessment roll.",
    "(B) The refund is pursuant to a roll correction resulting from the determination or adjustment by the assessor or a local assessment appeals board of a base year value.",
    "(C) The refund results from a correction to the assessment roll pursuant to Section 4831 or 4876.",
    "(2) Interest on refunds of taxes on property acquired by a public agency in eminent domain shall accrue from the date of recordation of the deed.",
    "(3) In all other cases the interest computation period shall commence on the date of filing a claim for refund or payment of the tax, whichever is later. However, in the event of the granting of property tax relief pursuant to Section 69, 69.3, or 170, interest is not payable on any resulting refund of taxes, provided that payment of that refund of taxes is made within 120 days after the county assessor has sent authorization for the reduction to the county auditor.",
    "(d) Except as provided in subdivision (h), the computation of interest shall terminate as of a date within 30 days of the date of mailing or personal delivery of the refund payment.",
    "(e) The interest charged shall be apportioned to the appropriate funds, as determined by the county auditor.",
    "(f) The amendments made to this section by Section 4 of Chapter 801 of the Statutes of 1996 shall apply to all refunds made after January 1, 1997.",
    "(g) Whenever a refund is due and a claim for refund is required under this chapter, the county auditor may send notice of the refund to the taxpayer, unless the taxpayer already filed a refund claim pursuant to subdivision (b) of Section 5097. If a notice is sent, the notice shall be mailed to the taxpayer’s last known address and shall state the amount of overpayment and that a claim for refund may be filed pursuant to this chapter."]
  -- CA:5161@RTC5161.1976499
  | .ca5161 =>
    ["(a) Any action to recover taxes pursuant to Article 2 (commencing with Section 5140) by any county, city and county, or municipal corporation shall be brought and tried in any county other than the plaintiff or the county in which the plaintiff is situated and other than the defendant or the county in which defendant is situated.",
    "(b) No judge of the superior court in the plaintiff county or the county in which the plaintiff is situated or in the defendant county or the county in which the defendant is situated shall sit or act in any action brought pursuant to this section.",
    "(1) Any party to or any attorney appearing in any such action may establish such disqualification by an oral or written motion without notice supported by affidavit that the judge before whom such action is pending or to whom it is assigned is disqualified by virtue of this section. Where the judge assigned to or who is scheduled to try the cause or hear the matter is known at least 10 days before the date set for trial or hearing, the motion shall be made at least five days before that date. If directed to the trial of a cause where there is a master calendar, the motion shall be made to the judge supervising the master calendar not later than the time the cause is assigned for trial. In no event shall any judge entertain such motion if it be made after the making of an opening statement by counsel for plaintiff, or if there be no such statement, then after swearing in the first witness or the giving of any evidence or after trial of the cause has otherwise commenced. If the motion is directed to a hearing (other than the trial of a cause), the motion must be made not later than the commencement of the hearing. In the case of trials or hearings not herein specifically provided for, the procedure herein specified shall be followed as nearly as may be.",
    "(2) If such motion is duly presented and such affidavit is duly filed, thereupon and without any further act or proof, the judge supervising the master calendar, if any, shall assign some other judge to try the cause or hear the matter. In other cases, the trial of the cause or the hearing of the matter shall be assigned or transferred to another judge of the court in which the trial or matter is pending or, if there is no other judge of the court in which the trial or matter is pending, the chairman of the judicial council shall assign some other judge to try such cause or hear such matter as promptly as possible. Under no circumstances shall a party or attorney be permitted to make more than one such motion in any one action pursuant to this section; and in actions where there may be more than one plaintiff or similar party or more than one defendant or similar party appearing in the action, only one motion for each side may be made in any one action or special proceeding.",
    "(3) Unless required for the convenience of the court or unless good cause is shown, a continuance of the trial or hearing shall not be granted by reason of the making of a motion under this section. If a continuance is granted, the cause or matter shall be continued from day to day or for other limited periods upon the trial or other calendar and shall be reassigned or transferred for trial or hearing as promptly as possible."]
  -- CA:5303@RTC5303.201135119
  | .ca5303 =>
    ["(a) “Aircraft” means any contrivance used or designed for the navigation of or for flight in the air which has been flown at least once, other than a parachute or similar emergency safety device.",
    "(b) “Aircraft” does not include any of the following:",
    "(1) Rockets or missiles.",
    "(2) Aircraft operated exclusively by an air carrier or foreign air carrier, as respectively defined in Section 40102(a)(2) and (21) of Title 49 of the United States Code, engaged in air transportation, as defined in Section 40102(a)(5) of that title, while there is in force a certificate or permit issued by the Federal Aviation Administration, or its successor, authorizing such air carrier to engage in such transportation.",
    "(3) Air taxis, as defined in subdivision (a) of Section 1154."]
  -- CA:5367@RTC5367.19781209
  | .ca5367 =>
    ["If any person who is requested to file a statement pursuant to Section 5365 fails to file such statement by the time specified by the assessor, a penalty of 10 percent of the market value of the unreported aircraft shall be added to the value of the aircraft of such person which is placed on the current roll.",
    "If the assessee establishes to the satisfaction of the county board of equalization or the assessment appeals board that the failure to file the statement was due to reasonable cause and not due to willful neglect, it may order the penalty abated; provided, that the assessee has filed with the county board written application for abatement of the penalty within the time prescribed by law for the filing of applications for assessment reductions.",
    "If the penalty is abated, it shall be canceled or refunded in the same manner as an amount of tax erroneously charged or collected."]
  -- CA:5720.6@RTC5720.6.1972665
  | .ca5720x6 =>
    ["“Domicile” means:",
    "(a) The home ranch on January 1 of the current calendar year of the owner of a racehorse or other place where the horse is quartered when not racing or in training to race.",
    "(b) The residence on January 1 of the current calendar year of the owner of any racehorse that is not quartered at a home ranch or other location when not racing or in training to race."]
  -- CA:5722@RTC5722.1972665
  | .ca5722 =>
    ["The annual tax is imposed on and shall be paid by the owner on the following basis:",
    "| Age 12 | Age 13 STALLIONS | and younger | and older Stud fee classification | | $10,000 and up | $1,000 | $650 7,500 and up | 750 | 500 5,000 and up | 500 | 330 3,000 and up | 300 | 200 1,500 and up | 150 | 100 1,000 and up | 100 | 65 Less than 1,000 | 75 | 50 BROODMARES | | Stakes-winning producing broodmares | 75 | 50 Stakes-producing broodmares | 75 | 50 Other producing broodmares | 40 | 28 Stakes-winning nonproducing broodmares | 35 | 25 Other nonproducing broodmares | 20 | 12 ACTIVE RACEHORSES | | Racehorses which in the previous calendar year earned: | | $100,000 or more | 150 | Between 50,000 and 99,999 | 100 | Between 25,000 and 49,999 | 60 | Less than 25,000 | 40 | OTHER RACEHORSES | | Stakes yearlings, stakes two-year-olds, stakes three-year-olds | 35 | Other yearlings, two-year- olds, three-year-olds, and nonactive racehorses | 20 |"]
  -- CA:5765@RTC5765.1972665
  | .ca5765 =>
    ["(a) The assessor may perform audits of the books and records of any owner of racehorses subject to the tax imposed by this part in the county to determine if the correct information has been reported and the proper amount of tax has been paid.",
    "(b) In those cases wherein the board determines that an audit would have been required under Section 469 if the racehorses were subject to property taxation, rather than to the provisions of this part, the assessor shall perform such audits of the books and records of the owners of racehorses subject to the tax imposed by this part as the board by rules and regulations may prescribe."]
  -- CA:5790@RTC5790.19802856
  | .ca5790 =>
    ["All proceeds derived from the tax, interest, and penalties imposed by this part shall be allocated by the auditor as promptly as is feasible in the following manner:",
    "(a) If the domicile of the racehorse was located within a city and any school district, the proceeds from such racehorse shall be distributed one-third to the city, one-third to the school district, and one-third to the county.",
    "(b) If the domicile of the racehorse was located outside of any city but was located within one or more school districts, the proceeds from such racehorse shall be distributed one-half to the school district or districts and one-half to the county.",
    "(c) If the domicile of the racehorse was located in both an elementary school district and a high school district, the proceeds allocable to school districts shall be divided equally between the elementary and high school districts to the exclusion of all other school districts.",
    "The details of the method of allocation shall be supplied by the county auditor, and shall fairly carry out the purposes of this section."]
  -- CA:5096.3@RTC5096.3.1998863
  | .ca5096x3 =>
    ["(a) To dispose of certain lawsuits and assessment appeals that have been filed, and to preclude the filing of other claims relating to (1) the assessment, equalization, and assessability of certain possessory interests in publicly owned airports and (2) aircraft valuation and equalization by Alaska Airlines, Inc., American Airlines, Inc., Continental Airlines, Inc., Delta Air Lines, Inc., Federal Express Corporation, Northwest Airlines, Inc., Trans World Airlines, Inc., United Airlines, Inc., United Parcel Service, U.S. Airways, Inc., Wings West Airlines, Southwest Airlines, America West Airlines, in their own right or as successors in interest, counties shall provide future tax credits in the following amounts:",
    "Alameda | $ 4,455,110 Contra Costa | 1,000 El Dorado | 1,000 Fresno | 264,630 Humboldt | 500 Kern | 33,540 Los Angeles | 18,335,720 Monterey | 148,560 Orange | 2,916,995 Riverside | 435,780 Sacramento | 1,070,185 San Bernardino | 1,991,405 San Diego | 4,262,610 San Joaquin | 1,000 San Mateo | 13,544,005 Santa Barbara | 167,880 Santa Clara | 2,369,080 Solano | 1,000",
    "(b) The credits identified in subdivision (a) will be allowed in equal amounts for the 1998–99 fiscal year to the 2002–03 fiscal year, inclusive, and may be credited by the counties against one or more tax bills of the airline entitled to the credit. The credits identified in subdivision (a) shall be allocated among the airlines in accordance with a schedule to be established and agreed upon by the airlines identified in subdivision (a). The airlines shall, through a designated representative, provide to each county listed in subdivision (a), before the effective date of this measure, the detail of the allocation of the credits among the various airlines. In no instance shall a county be required to provide a credit to any airline in any year that exceeds the total tax due from that airline to that county for that year. The airlines’ designated representative may submit revised instructions not later than June 30 preceding the beginning of the fiscal year in which the credits are to be adjusted, but in no event may the credit for any county in any year be increased beyond the levels set out in subdivisions (a) and (b) for any fiscal year.",
    "(c) In addition to the credits provided in subdivision (a), each county shall allow a credit against any escape assessment upon certificated aircraft levied on or after April 1, 1998, under subdivision (b) of Section 401.15 for tax years up to and including the 1997–98 fiscal year to the extent the escape assessment is based upon the cost established in sale/leaseback or assignment of purchase rights transaction. The amount of the credit shall be equal to the tax on one-half of the value increase, plus interest and penalties attributable to use of the sale/leaseback or assignment of purchase rights transaction amount to determine value pursuant to subdivision (b) of Section 401.15.",
    "(d) Upon enrollment of any escape assessment contemplated in subdivision (a) of Section 401.15, the county assessor shall provide the county auditor with the information necessary to calculate the credit required in subdivision (c) of this section.",
    "(e) No county shall be required to provide the credits specified in subdivisions (a) and (b) unless all airlines named in subdivision (a) who also have assessments in that county have entered into a settlement agreement or executed a waiver with that county. No county shall be required to provide the credits specified in subdivision (c) unless the airline otherwise entitled to that credit has entered into a settlement agreement or executed a waiver with that county. The settlement agreement or waiver shall include a waiver of all statutory and constitutional rights with respect to pending and future challenges to valuation and equalization of certificated aircraft through the 2003–04 fiscal year, provided that the assessments are established in conformance with Section 401.15, and all statutory and constitutional rights to challenge valuation, equalization and assessability of possessory interests in publicly owned airports (other than interests stated in a written agreement for terminal, cargo, hangar, automobile parking lots, storage and maintenance facilities, and other buildings and the land thereunder leased in whole or in part by an airline), provided that the valuations made for the 1998–99 fiscal year and thereafter are established in conformance with Section 107.9. At the discretion of a county, the airlines may be required to file waivers in that county in lieu of entering into a settlement agreement. Upon the execution of a settlement agreement or waiver by the airlines named in subdivision (a) that also have assessments in a county, that county listed in subdivision (a) shall be required to provide the credits set out in this section. Nothing in this section precludes claims concerning allocation of aircraft values.",
    "(f) With respect to America West Airlines only, the waiver or settlement agreement required by subdivision (e) may exclude the claims that America West Airlines has already raised in the adversary proceedings in the bankruptcy proceeding entitled “In Re America West Airlines, Inc., Case No. 91-07505 PHX-RGM” against the Counties of Orange, San Bernardino, Sacramento, San Mateo, Alameda, and San Diego, provided that the settlement agreements or waivers under subdivision (e) provide that the resolution of any of America West’s adversary claims will have no legal effect for any tax year not at issue in those adversary proceedings. This section and Sections 107.9 and 401.15 do not abrogate, rescind, preclude, or otherwise affect any separate settlement agreement entered into prior to the effective date of this section between a county and an airline concerning the subject matter of this section and Sections 107.9 and 401.15 with respect to those tax years expressly settled by any agreement as so described. However, no settlement agreement as so described may be used to challenge the assessment and valuation provided by these sections for any tax year after the 1997–98 fiscal year or any tax year not expressly settled by that agreement."]
  -- CA:2503.2@RTC2503.2.20041945
  | .ca2503x2 =>
    ["(a) The tax collector for any city, county, or city and county may, in his or her discretion, accept electronic funds transfers in payment for a purchase at a tax sale, of any tax, assessment, or on a redemption.",
    "(b) The tax collector for any city, county, or city and county may, in his or her discretion, require any taxpayer, or any paying agent of a taxpayer or taxpayers, who makes an aggregate payment of fifty thousand dollars ($50,000) or more on the two most recent regular installments on the secured roll or on the one installment of the most recent unsecured tax roll, to make subsequent payments by electronic funds transfer.",
    "(c) Any taxpayer or paying agent making payment by electronic funds transfer shall provide any supporting documentation and electronic information as requested by the tax collector. An electronic funds transfer made pursuant to this section shall be made to the bank account designated by the tax collector.",
    "(d) Any costs incurred by the tax collector as a result of the acceptance of electronic funds transfers pursuant to this section shall be considered administrative costs of tax collection, except that if for any reason the electronic funds transfer is not completed, those costs shall be recovered as provided in subdivision (g).",
    "(e) The acceptance of an electronic funds transfer shall constitute payment of a tax, assessment, or redemption as of the date of acceptance when, but not before, the transfer has been completed. An electronic funds transfer is completed by acceptance by the bank designated by the tax collector of the payment specified by the originator’s payment order.",
    "(f) If an electronic funds transfer is not accepted for any reason, any record of payment entered on any official record indicating the acceptance of that transfer shall be canceled, and the tax or assessment shall be a lien as if no payment has been attempted. When a cancellation of a record of payment is made, the canceling officer shall record the cancellation on the record that contained the notation of payment, and immediately shall cause a written notice of cancellation to be sent to the person attempting the electronic funds transfer.",
    "(g) Upon notice of nonacceptance of an electronic funds transfer, the tax collector may charge the person who attempted the electronic funds transfer a fee not to exceed the costs of processing the transfer, providing notice of nonacceptance to that person, and making required cancellations on the tax roll. The amount of any fee charged pursuant to this subdivision shall be set by the governing body of the relevant city, county, or city and county, and may be added to the tax bill and collected in the same manner as costs recovered pursuant to Section 2621."]
  -- CA:2509@RTC2509.1957155
  | .ca2509 =>
    ["If any negotiable paper is not paid on due presentment for any reason, any record of payment made on any official record because of its acceptance shall be canceled, and the tax or assessment is a lien as though no payment has been attempted.",
    "The officer accepting negotiable paper shall make any memoranda necessary to enable him to make proper cancellation on its return without payment."]
  -- CA:2510@RTC2510.1957155
  | .ca2510 =>
    ["When a cancellation is made, the officer making it shall record it on the record where the notation of payment was made. He shall immediately send a notice to the person who attempted payment by the negotiable paper of the cancellation of the payment.",
    "The validity of any tax, assessment, or penalty is not affected by failure or irregularity in giving the notice."]
  -- CA:2505@RTC2505.201738717
  | .ca2505 =>
    ["(a) Except as provided in subdivision (b), the tax collector or treasurer for any city or county may in his or her discretion accept negotiable paper in payment of any tax, or assessment, or on a redemption.",
    "(b) The tax collector of a county shall accept a certificate of eligibility to pay all or any part of any ad valorem property tax, special assessment, or other charge or user fee appearing on the county tax bill. The tax collector, treasurer, or other official charged with the duty of collecting taxes for a chartered city which levies and collects its own property taxes shall accept a certificate of eligibility to pay all or any part of any ad valorem property tax, special assessment, or other charge or user fee appearing on the tax bill of such city. A certificate for partial payment shall not be accepted unless accompanied by an amount sufficient to fully pay the remaining ad valorem property taxes, special assessment, or other charge or fee appearing on the respective tax bill installment.",
    "(c) For the 1978–79 fiscal year and thereafter, except as to those amounts which can be paid by a certificate pursuant to subdivision (c), the tax collector shall not accept a certificate of eligibility to pay all or part of any installment if tendered after the delinquency date thereof, unless accompanied by an amount sufficient to fully pay any delinquent taxes, assessments, costs, penalties, interest, fees or other charges resulting from the delinquency or delinquencies.",
    "(d) In no event shall a certificate of eligibility be accepted later than the expiration date designated thereon."]
  -- CA:2511.1@RTC2511.1.19984973
  | .ca2511x1 =>
    ["(a) As used in this section:",
    "(1) “Credit card” means any card, plate, coupon book, or other credit device existing for the purpose of being used from time to time upon presentation to obtain money, property, labor, or services on credit.",
    "(2) “Card issuer” means any person who issues a credit card and purchases credit card drafts, or the agent for those purposes with respect to a credit card.",
    "(3) “Cardholder” means any person to whom a credit card is issued or any person who has agreed with the card issuer to pay obligations arising from the issuance of a credit card to another person.",
    "(4) “Draft purchaser” means any person who purchases credit card drafts.",
    "(b) The board of supervisors may authorize the acceptance of a credit card for payment of property taxes. Following an authorization pursuant to the preceding sentence, the county shall, upon approval of the board of supervisors, execute a contract with one or more credit card issuers or draft purchasers. The contract shall provide for all of the following:",
    "(1) The respective rights and duties of the county, and card issuers and draft purchasers regarding the presentment, acceptability, and payment of credit card drafts.",
    "(2) The establishment of a reasonable means by which to facilitate payment settlements.",
    "(3) The payment to the card issuer or draft purchaser of a reasonable fee or discount.",
    "(4) Other matters appropriately included in contracts with respect to the purchase of credit card drafts as may be agreed upon by the parties to the contract.",
    "(c) The honoring of a credit card pursuant to subdivision (b) shall constitute payment of the tax as of the date the credit card is honored, provided the credit card draft is paid following its due presentment to a card issuer or draft purchaser.",
    "(d) The county may impose a fee for the use of a credit card sufficient in amount to provide for the recovery of fees or discounts paid by the county under paragraph (3) of subdivision (b) and all other costs incurred by the county in providing for payment by credit. Fees imposed under this subdivision shall be approved by the board of supervisors.",
    "(e) If any credit card draft is not paid following due presentment to a card issuer or draft purchaser or is charged back to the county for any reason, any record of payment made shall be null and void. Any receipt issued in acknowledgment of payment shall also be null and void. The obligation of the cardholder shall continue as an outstanding obligation as though no payment had been attempted.",
    "(f) Upon notice of nonpayment of the credit card draft, the tax collector may charge the person who attempted the payment a fee not to exceed the costs of processing the draft, providing notice of nonpayment to that person, and making required cancellations on the tax roll. The amount of the fee shall be set by the board of supervisors pursuant to Section 54986 of the Government Code, and may be added to the tax bill and collected in the same manner as costs recovered pursuant to Section 2621. Fees imposed under this subdivision shall be approved by the board of supervisors."]
  -- CA:2512@RTC2512.20254621
  | .ca2512 =>
    ["(a) If a remittance to cover a payment required by law to be made to a taxing agency prior to a specified date and hour is (a) deposited in the United States mail in a sealed envelope, properly addressed with the required postage prepaid, or (b) deposited for shipment with an independent delivery service that is an Internal Revenue Service designated delivery service or has been approved by the tax collector, in a sealed envelope or package, properly addressed with the required fee prepaid, delivery of which shall not be later than 5 p.m. on the next business day after the effective delinquent date, the remittance shall be deemed received on the date shown by the post office cancellation mark stamped upon the envelope containing the remittance, or the independent delivery service shipment date shown on the packing slip or air bill attached to the outside of the envelope or package containing the remittance, or, in the absence of any of the aforementioned dates, on the date received by the county treasurer-tax collector, or on the date it was mailed if proof satisfactory to the tax collector establishes that the mailing occurred on an earlier date. The taxing agency is not required to accept a payment actually received in the mail if it is received more than 30 days after the date and time set by law for the payment.",
    "(b) If a remittance to cover a payment, required by law to be made to a taxing agency prior to a specified date and hour, is made by an electronic payment option, such as wire transfer, telephoned credit card, or electronic internet means, the remittance shall be deemed received on the date the transaction was completed by the taxpayer, if the remittance was made on the taxing agency’s authorized internet website or via the taxing agency’s authorized telephone number. Proof of completion of the transaction in the form of a confirmation number or other convincing evidence shall be presented by the taxpayer to the satisfaction of the tax collector. This subdivision does not apply to payments by electronic fund transfer as provided in Sections 2503.1 and 2503.2.",
    "(c) This section does not, for purposes of applying subdivision (a) of Section 3707, apply to a remittance sent by mail, by independent delivery service, or by electronic payment option for the redemption of tax-defaulted property."]
  -- CA:2513@RTC2513.19741101
  | .ca2513 =>
    ["If an application, tax statement or claim for credit or refund required by law to be filed with a taxing agency on or before a specified date is filed with the taxing agency through the United States mail, properly addressed with the required postage prepaid, it shall be deemed filed on the date shown by the post office cancellation mark stamped on the envelope containing it, or on the date it was mailed if proof satisfactory to the tax collector establishes that the mailing occurred on an earlier date.",
    "If an application, tax statement or claim for credit or refund required by law to be filed with the taxing agency on or before a specified time on a specified date is sent through the United States mail, properly addressed with the required postage prepaid, and the cancellation mark is placed on the envelope after it is deposited in the mail:",
    "(a) Where the cancellation mark shows both date and time, the application, tax statement or claim for credit or refund shall be deemed filed on the date shown by the cancellation mark and by the time specified by law for that date.",
    "(b) Where the cancellation mark shows only the date, the application, tax statement or claim for credit or refund shall be deemed filed within the time and date specified when the cancellation mark bears a date on or before the specified date of filing."]
  -- CA:2514@RTC2514.20188969
  | .ca2514 =>
    ["(a) Upon receipt of the payment by the Controller described in Section 20602, 20630, 20639.6, or 20640.6, the following shall occur:",
    "(1) The tax collector shall maintain a record of the fact that taxes on the property have been postponed. In the case of the secured roll, this information may be entered in that portion of the roll which has been designated for tax default information as required by Section 3439.",
    "(2) With respect to a claimant whose property taxes are paid by a lender from an impound, trust, or other type of account described in Section 2954 of the Civil Code, the tax collector shall notify the auditor of the claimant’s name and address, and the duplicate amount of money the Controller paid to the tax collector.",
    "The county auditor, treasurer, or disbursing officer shall refund the amount of money, based on the payment by the Controller, to the claimant within 60 days of the replicated payment.",
    "(b) The procedures established by this chapter shall not be construed to require a lender to alter the manner in which a lender makes payment of the property taxes of such a claimant."]
  -- CA:2515@RTC2515.201738719
  | .ca2515 =>
    ["(a) Upon receiving a copy of the “notice of lien for postponed property taxes” from the Controller, the assessor shall maintain a record of the fact that the taxes on the property have been postponed and the Controller’s identification number and shall, if such record reveals a change in the ownership status of the property subsequent to the date of entry of the postponement information thereon, notify the Controller within 60 days of processing the change in the ownership status in the manner prescribed by the Controller.",
    "(b) From the time of recordation of the notice of lien pursuant to Section 16182 of the Government Code, the lien for postponed property taxes shall be deemed to impart constructive notice of the contents thereof to subsequent purchasers, mortgagees, lessees, and other lienors."]
  -- CA:2601@RTC2601.19721384
  | .ca2601 =>
    ["(a) On or before the fourth Monday in September, the auditor shall deliver the secured roll to the tax collector, with an affixed affidavit, subscribed by him, as follows:",
    "“I, ____, Auditor of ____ County, swear that I received the assessment roll from the assessor, with his affixed affidavit: that I have corrected it as required by the State Board of Equalization; and that I have reckoned the respective sums due as taxes and have added the columns of valuations and taxes, as required by law.”",
    "If the roll is a machine-prepared roll, the auditor shall deliver the assessment roll to the assessor and shall deliver the roll on which he has extended taxes to the tax collector, with an affixed affidavit, subscribed by him, as follows:",
    "“I, ____, Auditor of ____ County, swear that the attached roll is a reproduction of the roll prepared by the assessor and corrected by the State Board of Equalization; and that I have reckoned the respective sums due as taxes and have added the columns of valuations and taxes as required by law.”",
    "(b) If the roll is a machine-prepared roll, and the tax bills are, with the consent of the tax collector and the approval of the board of supervisors, also machine-prepared by the auditor, the auditor shall, on or before the fourth Monday in September, deliver the assessment roll to the assessor, and shall, on or before October 16, deliver the roll on which he has extended taxes to the tax collector, with an affixed affidavit, subscribed by him, as follows:",
    "“I, ____, Auditor of ____ County, swear that the attached roll is a reproduction of the roll prepared by the assessor and corrected by the State Board of Equalization; and that I have reckoned the respective sums due as taxes and have added the columns of valuations and taxes as required by law.”",
    "(c) If the extended roll is retained in electronic data-processing equipment and no physical document is prepared and if the tax bills are, with the consent of the tax collector and the approval of the board of supervisors, machine prepared, the auditor shall, on or before the fourth Monday in September, deliver the assessment roll to the assessor, and shall, on or before October 16, deliver the completed tax bills to the tax collector with an affidavit, subscribed by him, as follows:",
    "“I, ____, Auditor of ____ County, swear that the tax bills herewith submitted to you are the result of extending the roll prepared by the assessor and corrected by the State Board of Equalization and that I have determined the respective sums due as taxes, in the total amount of $____, as required by law.”"]
  -- CA:2609@RTC2609.20154548
  | .ca2609 =>
    ["On or before November 1 of each year, the tax collector shall publish a notice specifying:",
    "(a) The dates when taxes on the secured roll will be due.",
    "(b) The times when these taxes will be delinquent.",
    "(c) The penalties and costs for delinquency.",
    "(d) That all taxes may be paid when the first installment is due.",
    "(e) The times and places at which payment of taxes may be made."]
  -- CA:2611@RTC2611.1949247
  | .ca2611 =>
    ["A notice shall be printed on all tax bills specifying that if taxes are unpaid, it will be necessary as provided by law to pay:",
    "(a) Delinquency penalties.",
    "(b) Costs.",
    "(c) Redemption penalties.",
    "(d) Redemption fee."]
  -- CA:2611.2@RTC2611.2.19571360
  | .ca2611x2 =>
    ["The application for a discharge of accountability shall include:",
    "(a) A statement of the nature of the amount owing.",
    "(b) The names of the assessees or persons liable and the amount owed by each.",
    "(c) The estimated cost of collection.",
    "(d) Any other fact warranting the discharge, except where the board of supervisors determines that the circumstances do not warrant the furnishing of detailed information."]
  -- CA:2611.6@RTC2611.6.20183914
  | .ca2611x6 =>
    ["The following information shall be included in each county tax bill, whether mailed or electronically transmitted, or in a separate statement accompanying the bill:",
    "(a) The full value of locally assessed property, including assessments made for irrigation district purposes in accordance with Section 26625.1 of the Water Code.",
    "(b) The tax rate required by Article XIIIA of the California Constitution.",
    "(c) The rate or dollar amount of taxes levied in excess of the 1-percent limitation to pay for voter-approved indebtedness incurred before July 1, 1978, or bonded indebtedness for the acquisition or improvement of real property approved by two-thirds of the voters on or after June 4, 1986.",
    "(d) The amount of any special taxes and special assessments levied.",
    "(e) The amount of any tax rate reduction pursuant to Section 96.8, with the notation: “Tax reduction by (name of jurisdiction).”",
    "(f) The amount of any exemptions. Exemptions reimbursable by the state shall be shown separately.",
    "(g) The total taxes due and payable on the property covered by the bill.",
    "(h) Instructions on tendering payment, including the name and mailing address of the tax collector.",
    "(i) The billing of any special purpose parcel tax as required by paragraph (2) of subdivision (b) of Section 53087.4 of the Government Code, or any successor to that paragraph.",
    "(j) Information specifying all of the following:",
    "(1) That if the taxpayer disagrees with the assessed value as shown on the tax bill, the taxpayer has the right to an informal assessment review by contacting the assessor’s office.",
    "(2) That if the taxpayer and the assessor are unable to agree on a proper assessed value pursuant to an informal assessment review, the taxpayer has the right to file an application for reduction in assessment for the following year with the county board of equalization or the assessment appeals board, as applicable, and the time period during which the application will be accepted.",
    "(3) The address of the clerk of the county board of equalization or the assessment appeals board, as applicable, at which forms for an application for reduction in assessment may be obtained.",
    "(4) That if an informal or formal assessment review is requested, relief from penalties shall apply only to the difference between the county assessor’s final determination of value and the value on the assessment roll for the fiscal year covered.",
    "(k) (1) If a school district in that county provides for an exemption for a qualified special tax pursuant to subdivision (b) of Section 50079 of the Government Code and contracts or enters into an agreement with the county to collect the qualified special tax within the district, information indicating that school district parcel tax exemption information is available on the tax collector’s Internet Web site, including the URL of the tax collector’s Internet Web site homepage.",
    "(2) This subdivision shall only apply when the school district provides the information to the tax collector required by subdivision (e) of Section 50079 of the Government Code at least 90 days prior to the mailing or electronic transmittal of the county tax bill for that fiscal year. The tax collector shall not include on the county tax bill any hyperlink to a location on a school district Internet Web site that is invalid.",
    "(l) This section shall become operative on January 1, 2020."]
  -- CA:2612.5@RTC2612.5.19849887
  | .ca2612x5 =>
    ["The tax collector shall issue separate tax bills for tax-defaulted property and property which is not tax delinquent.",
    "Where tax-defaulted property and property which is not tax delinquent have been included or combined in one assessment, the tax collector may request the assessor to make a separate valuation of each such property, and the assessor shall within 10 days from and after the date of any such request make each such valuation and notify the auditor thereof."]
  -- CA:2615@RTC2615.198110121
  | .ca2615 =>
    ["Whenever taxes are paid in cash or whenever a receipt is requested at the time of payment by the person paying the tax, the tax collector shall give a receipt to the person making payment, specifying each of the following:",
    "(a) The amount paid.",
    "(b) The fiscal year and the installment of taxes to which the payment applies.",
    "(c) The description of the property.",
    "The receipt shall be issued without charge."]
  -- CA:2615.6@RTC2615.6.201471160
  | .ca2615x6 =>
    ["(a) When the county sends to any person a tax bill, it shall be accompanied by a notice regarding property tax assistance and postponement for senior citizens under the Gonsalves-Deukmejian-Petris Senior Citizens Property Tax Assistance Law (Chapter 1 (commencing with Section 20501) of Part 10.5 of Division 2) and the Senior Citizens and Disabled Citizens Property Tax Postponement Law (Chapter 2 (commencing with Section 20581) of Part 10.5 of Division 2). The text of this notice shall be prepared by the Franchise Tax Board.",
    "(b) Subdivision (a) is inoperative for any lien date for which funding for the Gonsalves-Deukmejian-Petris Senior Citizens Property Tax Assistance Law (Chapter 1 (commencing with Section 20501) of Part 10.5 of Division 2), and for the Senior Citizens and Disabled Citizens Property Tax Postponement Law (Chapter 2 (commencing with Section 20581) of Part 10.5 of Division 2), is not provided by state law. If subdivision (a) has become inoperative under this subdivision, subdivision (a) shall become operative again commencing with the first lien date for which funding for these laws is provided by state law."]
  -- CA:2910.5@RTC2910.5.1983122420
  | .ca2910x5 =>
    ["When taxes on unsecured property are paid in cash or whenever a receipt is requested at the time of payment by the person paying the tax, the tax collector shall give a receipt to the person making payment, specifying:",
    "(a) The name of the assessee.",
    "(b) The amount of the assessment.",
    "(c) The amount of tax paid.",
    "(d) The beginning and ending of the fiscal year for which the tax is paid."]
  -- CA:2913@RTC2913.1993118723
  | .ca2913 =>
    ["The tax collector shall record a payment of taxes on the unsecured roll by either of the following methods:",
    "(a) By marking the fact and date of payment on the unsecured roll opposite the tax to which the payment relates.",
    "(b) By recording the fact and date of payment on a machine prepared list or in the form of an electronic data processing record."]
  -- CA:2611.5@RTC2611.5.20192582
  | .ca2611x5 =>
    ["(a) At the option of a county and when authorized by resolution of the board of supervisors pursuant to Article 4 (commencing with Section 29370) of Chapter 2 of Division 3 of Title 3 of the Government Code, a cash difference fund may be used to increase the amount tendered to the county for the payment of any tax, assessments, penalty, cost, or interest that is due and owing the county, when a difference of twenty dollars ($20) or less exists. A record of each use of the fund shall be maintained, containing sufficient information to identify the name of the person whose account was credited and listing the amount of the difference.",
    "(b) Notwithstanding any provision of law, including Sections 29372, 29373, 29374, and 29375 of the Government Code, the cash difference fund may be expended, maintained, or replenished by accounting entries into a cash difference account and an overage account maintained in the county automated accounting system. All transfers between the fund and the accounts may be made and retained in electronic data processing equipment and no written report pursuant to Section 29373 of the Government Code, warrant, special warrant, or check warrant need be prepared by the auditor or treasurer. If approved pursuant to Section 29380.1 of the Government Code, replenishment of the cash difference account may be accomplished by the county auditor by a journal entry or electronic funds transfer from the county’s general fund.",
    "(c) When an amount paid to the county on any tax, assessment, penalty, cost, and interest exceed the amount due the county and the excess does not exceed twenty dollars ($20), the excess amount may be deposited into the overage account. If the excess amount is not so deposited, it shall be refunded to the person making the payment."]
  -- CA:2611.7@RTC2611.7.199717137
  | .ca2611x7 =>
    ["(a) Upon the written request of a taxpayer made no later than September 1, a tax collector who has adopted this section pursuant to paragraph (4) of subdivision (c) shall, subject to subdivisions (b) and (c), issue a consolidated tax statement, for all of the properties entered on the secured roll with respect to which the requesting taxpayer is the assessee. An adopting tax collector shall annually print on the back of each property tax bill a written notice to each taxpayer of a taxpayer’s authority under this section to request a consolidated tax statement, and of those fees, requirements, conditions, and limitations specified in subdivisions (b) and (c).",
    "(b) Any request made pursuant to this section for a consolidated tax statement is subject to all of the following conditions:",
    "(1) The request shall specify the assessor’s parcel number of each property on the secured roll for which the requesting taxpayer is the assessee.",
    "(2) With respect to any single parcel, only one named assessee may request and receive a consolidated tax statement.",
    "(3) Any request that is timely made pursuant to this section for a consolidated tax statement is valid only for those property taxes levied for the first five fiscal years following the making of the request.",
    "(c) (1) The tax collector may charge a fee for each request for a consolidated tax statement made pursuant to this section. Any fee charged pursuant to this paragraph shall be set at an amount not greater than that amount that will allow the tax collector to recover his or her costs incurred in implementing this section.",
    "(2) A consolidated tax statement issued pursuant to a request made pursuant to this section is not a tax bill and does not supersede or take the place of any tax bill.",
    "(3) No tax collector shall incur any legal liability with respect to any consolidated tax statement provided by the tax collector pursuant to this section.",
    "(4) This section does not apply to a county unless the tax collector of that county has adopted this section pursuant to a written memorandum transmitted to the county board of supervisors and recorded with the county recorder."]
  -- CA:2616@RTC2616.199252316
  | .ca2616 =>
    ["Not less than once every 12 months and on dates approved by the auditor, the tax collector shall account to the auditor for all moneys collected during the preceding reporting period. On the same day he or she shall file with the auditor a statement under oath, showing that all money collected by him or her has been paid as required by law.",
    "Not less than once every 12 months and on dates approved by the auditor, the tax collector shall file with the auditor a statement under oath, showing an itemized account of all his or her transactions and receipts since his or her last settlement.",
    "In counties using a mechanized management reporting system in reporting information for a uniform four-week period, the board of supervisors, by ordinance, may provide for the duties required by this section to be performed on a corresponding uniform four-week period."]
  -- CA:2623@RTC2623.1953799
  | .ca2623 =>
    ["Prior to February 1st, the auditor shall:",
    "(a) Compute and enter the delinquent penalty against all taxes on the secured roll not marked paid.",
    "(b) Foot the penalties.",
    "(c) Charge the tax collector with the total penalties due on the secured roll.",
    "(d) Deliver the secured roll to the tax collector."]
  -- CA:2626@RTC2626.1976142
  | .ca2626 =>
    ["On or before June 1st, the auditor shall compare the delinquent roll, if one is prepared, with the secured roll. If satisfied the delinquent roll is correct, he shall:",
    "(a) Foot the unpaid taxes and penalties.",
    "(b) Credit the tax collector with the unpaid taxes and penalties on the secured roll.",
    "(c) Make a final settlement with him of all taxes and penalties charged against him on the secured roll.",
    "The tax collector shall deliver the treasurer’s receipt to the auditor, unless the treasurer is the collector, and shall immediately account for any deficiency. The secured roll shall remain in the tax collector’s office."]
  -- CA:2627@RTC2627.1943409
  | .ca2627 =>
    ["Within three days after this settlement, the auditor shall:",
    "(a) Compute and enter the penalties and costs on the delinquent roll.",
    "(b) Charge the tax collector with the amount due on the delinquent roll.",
    "(c) Deliver the delinquent roll duly certified, to the tax collector."]
  -- CA:2910.1@RTC2910.1.20214337
  | .ca2910x1 =>
    ["(a) The tax collector may, no later than 30 days prior to the date on which taxes are delinquent and as soon as reasonably possible after receipt of the extended assessment roll, mail or electronically transmit a tax bill for every assessment on the unsecured roll on which taxes are due, unless the total tax bill amount due is too small to justify the cost of collection.",
    "(b) Failure to receive a tax bill shall not relieve the lien of taxes, nor shall it prevent the imposition of penalties imposed by this code. However, the penalty imposed for delinquent taxes as provided by any section in this code shall be canceled if the assessee does either of the following:",
    "(1) Convinces the tax collector that the assessee did not receive the tax bill mailed to the address provided on the tax roll or electronic address provided and authorized by the taxpayer to the tax collector.",
    "(2) Demonstrates to the tax collector that the delinquency is due to the tax collector’s failure to mail or electronically transmit the tax bill to the address provided on the tax roll or electronic address provided and authorized by the taxpayer to the tax collector."]
  -- CA:2922@RTC2922.199470524
  | .ca2922 =>
    ["(a) Taxes on the unsecured roll as of July 31, if unpaid, are delinquent at 5 p.m., or the close of business, whichever is later, on August 31 and thereafter subject to a delinquent penalty of 10 percent.",
    "(b) Taxes added to the unsecured roll after July 31, if unpaid are delinquent and subject to a penalty of 10 percent at 5 p.m., or the close of business, whichever is later, on the last day of the month succeeding the month of enrollment.",
    "(c) Taxes transferred to the unsecured roll pursuant to any provision of law and already subject to penalties also transferred, shall be subject only to the additional penalties and costs prescribed in subdivisions (d) and (e), which shall attach beginning July 1 and on the first day of each month thereafter.",
    "(d) Unsecured taxes remaining unpaid at 5 p.m., or the close of business, whichever is later, on the last day of the second month after the 10-percent penalty attaches shall be subject to an additional penalty of 11/2 percent attaching on the first day of each succeeding month on the amount of the original tax. The additional penalties shall continue to attach until the time of payment or until the time a court judgment is entered for the amount of unpaid taxes and penalties, whichever occurs first.",
    "(e) In addition to the penalties imposed by this section, the tax collector may collect actual costs of collection incurred by the county up to the time the delinquency is paid.",
    "(f) When the last day of a month falls on Saturday, Sunday, or a legal holiday, any penalty to which the tax becomes subject on that date shall not attach if the tax collector receives payment in full by 5 p.m., or the close of business, whichever is later, on the next business day. If the board of supervisors, by adoption of an ordinance or resolution, closes the county’s offices for business prior to the time of delinquency on the “next business day” or for that whole day, that day shall be considered a legal holiday for purposes of this section."]
  -- CA:2922.5@RTC2922.5.199153223
  | .ca2922x5 =>
    ["Notwithstanding Section 2922, with respect to taxes on the unsecured roll where an application for reduction in assessment has been filed pursuant to Section 1607 and the board reduces the assessment in dispute, Section 4985 shall apply.",
    "If a taxpayer does not pay by the delinquency date established by Section 2922 and indicated on the unsecured assessment roll, interest at the rate of 1 percent per month on the unpaid tax shall be charged from that date to the date of correction. Taxes unpaid by 5 p.m., or the close of business, whichever is later, on the date established by Section 4985 are delinquent and thereafter a delinquent penalty of 10 percent attaches to them.",
    "If taxes are not paid by 5 p.m., or the close of business, whichever is later, on the last day of the second succeeding month after the 10-percent penalty attaches, an additional penalty of 11/2 percent attaches to them on the first day of each month thereafter until the time of payment or until the time a court judgment is entered for the amount of the unpaid taxes and penalties, whichever occurs first.",
    "This section is not applicable to assessments made pursuant to Section 501, or to assessments made pursuant to Section 531.2 where the escape is the result of an act or omission of the assessee and to assessments made pursuant to Sections 531.3, 531.4, and 531.5."]
  -- CA:2951@RTC2951.1974908
  | .ca2951 =>
    ["Taxes due on unsecured property may be collected by seizure and sale of any of the following property belonging or assessed to the assessee:",
    "(a) Personal property.",
    "(b) Improvements.",
    "(c) Possessory interests."]
  -- CA:2953@RTC2953.1974908
  | .ca2953 =>
    ["Property shall not be seized or sold in satisfaction of taxes on unsecured property until after the date such taxes become delinquent, unless the tax collector first determines that seizure prior to that date is necessary because there is a great probability that the taxes will not be collectible after the delinquency date due to the financial condition of the taxpayer or other suitable reason, and prior to the seizure files a written declaration under penalty of perjury with the clerk of the board of supervisors setting forth the grounds and necessity for such seizure.",
    "The tax collector shall deliver a copy of the declaration to the assessee at the time of seizure."]
  -- CA:2954@RTC2954.1982517361
  | .ca2954 =>
    ["(a) An assessee may challenge a seizure of property made pursuant to Section 2953 by petitioning for a writ of prohibition or writ of mandate in the superior court alleging:",
    "(1) That there are no grounds for the seizure;",
    "(2) That the declaration of the tax collector is untrue or inaccurate; and",
    "(3) That there are and will be sufficient funds to pay the taxes prior to the date such taxes become delinquent.",
    "(b) As a condition of maintaining the special proceedings for a writ, the assessee shall file with the tax collector a bond sufficient to pay the taxes and all fees and charges actually incurred by the tax collector as a result of the seizure, and shall furnish proof of the bond with the court. Upon the filing of the bond, the tax collector shall release the property to the assessee."]
  -- CA:2958@RTC2958.1976828
  | .ca2958 =>
    ["The sale shall be at public auction. A sufficient amount of the property shall be sold to pay the taxes, penalties, and costs.",
    "Costs include but are not limited to:",
    "(a) The costs of advertising.",
    "(b) The same mileage and keeper’s fees as allowed by law to the sheriff for seizing and keeping property under attachment.",
    "(c) A fee of not exceeding fifteen dollars ($15) for each seizure which may be charged by the tax collector making the seizure.",
    "Whenever any of the foregoing costs have been incurred by the county any payment of taxes made thereafter shall include the amount of such costs."]
  -- CA:3006@RTC3006.1982517363
  | .ca3006 =>
    ["(a) The tax collector may commence an action for recovery of taxes on property on the unsecured roll prior to the date such taxes become delinquent if, in the tax collector’s opinion, it is necessary to do so in order to insure payment of such taxes because of the financial condition of the assessee or for other appropriate reasons. The tax collector shall file a declaration under penalty of perjury, as part of the complaint, setting forth the grounds and necessity for the action prior to the delinquency date. The tax collector shall also be entitled, upon application, to an ex parte writ of attachment of so much of the assessee’s property as is necessary to satisfy the taxes on the basis of the tax collector’s declaration.",
    "(b) An assessee named in an action under subdivision (a) may file with the court a bond sufficient to pay the taxes alleged due in the complaint and petition the court to release the attached property.",
    "(c) If the court determines that the action and writ of attachment prior to the delinquency date are unnecessary, the court shall require the county to pay all costs of suit, including attorney’s fees, incurred by the assessee, and the sureties shall be released from liability on the bond. The court may, in its discretion, require payment of the taxes in question as a condition of releasing the sureties. In that case, however, the assessee shall be entitled to interest from the county at the rate of 7 percent per annum from the date the taxes are paid until the date the taxes would have become delinquent.",
    "(d) In any case where an action by the tax collector under this section is dismissed and the assessee is not required by the court to pay the taxes as a condition of dismissal and subsequent to the delinquency date the taxes remain unpaid, the county shall be entitled to recover, in addition to the taxes and all penalties and costs accruing thereon, all costs ordered by the court to be paid by the county to the assessee in the first action and all costs incurred by the county in any subsequent actions of the county in collecting the taxes.",
    "(e) In all actions and proceedings brought under this section, all courts in which the actions and proceedings are pending shall, upon the request of any party thereto, give the actions and proceedings precedence over all other civil actions and proceedings, except actions and proceedings to which special precedence is otherwise given by law, in the matter of setting them for hearing or trial, and in their hearing or trial, to the end that all the actions and proceedings shall be quickly heard and determined."]
  -- CA:3101@RTC3101.20011213
  | .ca3101 =>
    ["If any unsecured tax, interest, or penalty imposed under this part is not paid by the last day of the month succeeding the delinquency date, the official collecting taxes on the unsecured roll may file, no sooner than 10 days after the mailing of the notice required in subdivision (b), in the office of the clerk of the court, without fee, a certificate specifying as follows:",
    "(a) The fact that a notice of intent to file the certificate had been sent, by registered mail, to the assessee, at his or her last known address, not less than 10 days prior to the date of the certificate.",
    "(b) The fact that the notice required in subdivision (a) set forth the following information:",
    "(1) The name of the assessee.",
    "(2) The description of the property assessed.",
    "(3) The assessed value of the property.",
    "(4) The fact that judgment will be sought in the amount of the tax, penalty, and interest that is unpaid at the time of the filing of the certificate.",
    "(5) The fact that, upon the issuance and recordation of that judgment, additional penalties will continue to accrue at the rate prescribed by law, and that any bond premium posted or other costs to enforce the judgment shall be an added charge.",
    "(6) The fact that a recording fee in the amount set forth in Section 27361.3 of the Government Code will be required to be paid for the purpose of the recordation of any satisfaction of the judgment lien.",
    "(c) The name of the assessee.",
    "(d) The amount for which judgment is to be entered.",
    "(e) The fact that the county has complied with all provisions of this part in the computation and the levy of the tax, penalty, and interest.",
    "(f) The fact that a request is therein made for the issuance and entry of judgment against the assessee."]
  -- CA:3107@RTC3107.199153228
  | .ca3107 =>
    ["(a) The judgment is satisfied and the lien removed when, but not before, the satisfaction of the judgment is recorded in the office of the county recorder. In addition to the judgment amount, and any additional penalty authorized by this part, the tax collector may collect the recording fee in the amount required by Section 27361.3 of the Government Code and transmit the amount of that fee to the county recorder together with the documents for release or discharge.",
    "(b) The judgment is also satisfied and the lien removed when, but not before the tax is legally canceled and a satisfaction of judgment lien is recorded in the office of the county recorder. A recording under this subdivision shall be made without fee."]
  -- CA:3205@RTC3205.19949403
  | .ca3205 =>
    ["(a) The county tax collector may, within 30 days after the delinquency date, give written notice to the owners of all property tax delinquent vessels that, in addition to standard county delinquent property tax procedures, the renewal of the certificate of number of, and the transfer of any title to or interest in, that vessel will be withheld by the Department of Motor Vehicles as provided in Section 9880 of the Vehicle Code, until the delinquent taxes have been paid on that vessel.",
    "(b) If the county tax collector has given notice pursuant to subdivision (a), he or she shall give written notice of the delinquency, by electronic transmission or otherwise, to the Department of Motor Vehicles for its recordation pursuant to Section 9880 of the Vehicle Code. Upon receiving a possessory lien sale application filed with respect to a vessel pursuant to subdivision (a) of Section 503 of the Harbors and Navigation Code, the Department of Motor Vehicles shall, in accordance with paragraph (4) of subdivision (b) of that section, notify the applicant of any outstanding property tax lien on that vessel of which the department has been notified pursuant to this subdivision.",
    "(c) If the county tax collector has given notice pursuant to subdivisions (a) and (b), the county tax collector shall also provide written notice to the Department of Motor Vehicles when the delinquency has been satisfied."]
  -- CA:2152@RTC2152.1977246
  | .ca2152 =>
    ["The auditor shall then:",
    "(a) Compute and enter in a separate column on the roll the respective sums in dollars and cents, rejecting the fractions of a cent, to be paid as a tax on the property listed. Notwithstanding any contrary provisions elsewhere set forth in the law, all rates applicable to any assessment may be combined into a single figure for purposes of computation and extension of the roll.",
    "(b) Place in other columns the respective amounts due in installments.",
    "(c) Foot each column, showing the totals.",
    "Provided, however, that if the assessment roll is a machine-prepared roll the above prescribed computations and entries may be made and entered upon a newly prepared roll which shall incorporate the adjustments authorized by the local board of equalization."]
  -- CA:2188.2@RTC2188.2.1973467
  | .ca2188x2 =>
    ["Whenever improvements are owned by a person other than the owner of the land on which they are located, the owner of the improvements or the owner of the land may file with the assessor a written statement before the lien date attesting to their separate ownership, in which event the land and improvements shall not be assessed to the same assessee.",
    "Such written statement shall not be required annually following the year in which it has been filed but shall remain in effect until such time as either, or both, of said separate ownerships shall have been transferred or until such written statement of separate ownership shall have been canceled by either the owner of the land or the owner of the improvements."]
  -- CA:2188.4@RTC2188.4.19681282
  | .ca2188x4 =>
    ["Whenever a portion of a parcel of land, other than that used for grazing or other agricultural purposes and property assessed by the State Board of Equalization, is subject to a lease which is recorded or for which a memorandum of lease is recorded and which provides for a term (including options to renew) of 15 years or more from the commencement date of the lease and which requires the lessee to pay, or to reimburse the lessor for, the property taxes (or any portion thereof) on the leased premises, the assessor shall separately assess the land and improvements subject to the lease and the land and improvements not subject to the lease upon application for such separate assessments by the lessor or lessee prior to the lien date; provided the boundaries of the leased area do not pass through any improvement except along a bearing partition; and provided that each parcel as described must have access frontage on a dedicated street. The assessor shall thereafter continue to make such separate assessments until the expiration date of the lease or at an earlier date should the lessor or lessee file a written request that the separate assessments be discontinued.",
    "The assessor may, in his discretion, assess the leased premises to the lessor or the lessee; provided, that if the lessor is assessed, all notices of assessment and tax bills relating to the leased premises shall be mailed to the lessor in care of the lessee at the lessee’s latest address known to the assessor, or a copy of such notices and bills shall be mailed to the lessee at such address."]
  -- CA:2188.5@RTC2188.5.2006538610
  | .ca2188x5 =>
    ["(a) (1) Subject to the limitations set forth in subdivision (b), whenever real property has been divided into planned developments as defined in Section 11003 of the Business and Professions Code, the interests therein shall be presumed to be the value of each separately owned lot, parcel, or area, and the assessment shall reflect this value, which includes all of the following:",
    "(A) The assessment attributable to the value of the separately owned lot, parcel, or area and the improvements thereon.",
    "(B) The assessment attributable to the share in the common area reserved as an appurtenance of the separately owned lot, parcel, or area.",
    "(C) The new base year value of the common area resulting from any change in ownership pursuant to Chapter 2 (commencing with Section 60) or new construction pursuant to Chapter 3 (commencing with Section 70) attributable to the share in the common area reserved as an appurtenance of the separately owned lot, parcel, or area.",
    "(2) For the purposes of this section, “common area” shall mean the land and improvements within a lot, parcel, or area, the beneficial use and enjoyment of which is reserved in whole or in part as an appurtenance to the separately owned lots, parcels, or areas, whether this common area is held in common or through ownership of shares of stock or membership in an owners’ association. The tax on each separately owned lot, parcel, or area shall constitute a lien solely thereon and upon the proportionate interest in the common area appurtenant thereto.",
    "(b) Assessment in accordance with subdivision (a) shall only be required with respect to those planned developments that satisfy both of the following conditions:",
    "(1) The development is located entirely within a single tax code area.",
    "(2) The entire beneficial ownership of the common area is reserved as an appurtenance to the separately owned lots, parcels, or areas.",
    "(c) The amendment to subdivision (b) made by Chapter 407 of the Statutes of 1984 shall apply to real property that has been divided into planned developments, as defined in Section 11003 of the Business and Professions Code, on and after the effective date of Chapter 407 of the Statutes of 1984."]
  -- CA:2188.6@RTC2188.6.201360548
  | .ca2188x6 =>
    ["(a) Unless a request for exemption has been recorded pursuant to subdivision (d), prior to the creation of a condominium as defined in Section 783 of the Civil Code, the county assessor may separately assess each individual unit which is shown on the condominium plan of a proposed condominium project when all of the following documents have been recorded as required by law:",
    "(1) A subdivision final map or parcel map, as described in Sections 66434 and 66445, respectively, of the Government Code.",
    "(2) A condominium plan, as defined in Section 4120 or 6540 of the Civil Code.",
    "(3) A declaration, as defined in Section 4135 or 6546 of the Civil Code.",
    "(b) The tax due on each individual unit shall constitute a lien solely on that unit.",
    "(c) The lien created pursuant to this section shall be a lien on an undivided interest in a portion of real property coupled with a separate interest in space called a unit as described in Section 4125 or 6542 of the Civil Code.",
    "(d) The record owner of the real property may record with the condominium plan a request that the real property be exempt from separate assessment pursuant to this section. If a request for exemption is recorded, separate assessment of a condominium unit shall be made only in accordance with Section 2188.3.",
    "(e) This section shall become operative on January 1, 1990, and shall apply to condominium projects for which a condominium plan is recorded after that date."]
  -- CA:2188.7@RTC2188.7.20052812
  | .ca2188x7 =>
    ["(a) Whenever the assessor receives a written request for separate assessment of a community apartment project, a stock cooperative, or a limited equity housing cooperative as defined in Section 11003.2, 11003.4, or 11004 of the Business and Professions Code, or any other similarly organized housing cooperative, the assessor shall, on the first lien date which occurs more than 60 days following the request, and on each lien date thereafter, separately assess the individual interests described in subdivision (b) held by the owners of the project or shareholders of the corporation if the conditions specified in subdivision (c) have been met. Whenever a community apartment project or cooperative housing corporation is separately assessed, it shall continue to be separately assessed in subsequent fiscal years and once a request for separate assessment is made, it is binding on all future owners and occupants of the project or corporation.",
    "(b) For community apartment projects, and similarly organized projects, the interest that is to be separately assessed pursuant to subdivision (a) is the value of the right of exclusive occupancy in a portion of the real property coupled with an undivided interest in the land. For cooperative housing corporations, limited equity housing cooperatives and similarly organized cooperatives, the interest that is to be separately assessed is the value of the right of exclusive occupancy which is transferable only concurrently with the transfer of the share or shares of stock in the corporation held by the person having such right of occupancy, together with an interest in appurtenant common areas.",
    "(c) Except as provided in subdivision (a), a separate assessment of any interest described in subdivision (b) may not be made by the assessor unless:",
    "(1) The person making the request certifies that the owners or shareholders have been notified and the request for separate assessment has been approved in the manner provided in the organizational documents of the organization involved for approval of matters affecting the affairs of the organization generally; and",
    "(2) A diagrammatic floor plan of the improvements and a survey plot map of the land showing the location of the improvements on the land, prepared in the form required by Chapter 2 (commencing with Section 66425) of Division 2 of Title 7 of the Government Code, has been recorded with the county recorder and filed with the assessor.",
    "(3) Notwithstanding any other provision of law, a separate valuation to divide any existing residential structure into a subdivision, as defined in Section 66424 of the Government Code, shall not be made until a subdivision final map or parcel map, as described in Sections 66434 and 66445, respectively, of the Government Code has been recorded as required by law. If the requirement for a parcel map is waived pursuant to subdivision (b) of Section 66428 of the Government Code, then the assessor shall not assign any parcel numbers or prepare a separate assessment or separate valuation, unless the applicant provides a copy of the finding made by the legislative body or advisory agency, as required by that subdivision.",
    "(d) Notwithstanding the provisions of Section 2605 and regardless of whether the board of supervisors has adopted a resolution in accordance with Section 2700, the tax on interests in a cooperative housing corporation or a limited-equity housing corporation separately assessed pursuant to subdivision (a) shall be entered on the secured roll and may be paid in two installments as provided in Chapter 2.1 (commencing with Section 2700) of Part 5. However, if:",
    "(1) The tax on the separately assessed interest is unpaid when any installment of taxes on the secured roll becomes delinquent, the tax collector may use the procedures applicable to the collection of delinquent taxes on the unsecured roll; and",
    "(2) The tax on the separately assessed interest remains unpaid at the time set for the declaration of default for delinquent taxes, the tax on the separately assessed interest, together with any penalties and costs which may have accrued thereon while on the secured roll, shall be transferred to the unsecured roll.",
    "(e) The tax on an individual interest in a community apartment project, separately assessed pursuant to subdivision (a), shall be a lien solely on that interest and shall be entered on and be subject to all provisions of law applicable to taxes on the secured roll.",
    "(f) The assessor shall provide to the principal office of each community apartment project and cooperative housing corporation within the taxing jurisdiction, at the time and in the manner as he or she deems appropriate, adequate notice of the provisions of this section and other pertinent information relative to the implementation thereof.",
    "(g) The assessor may charge a fee for the initial cost of separately assessing a project or corporation which may be collected on the tax bill."]
  -- CA:2188.8@RTC2188.8.200469720
  | .ca2188x8 =>
    ["(a) Whenever the assessor receives a written request for separate assessment of time-share estates in a time-share project, as defined in Section 11212 of the Business and Professions Code and as specified in subdivision (h) of this section, the assessor shall, on the first lien date that occurs more than 60 days following the request, and on each lien date thereafter, separately assess each time-share estate in the project if the assessor determines that the conditions specified in subdivision (c) have been met. Whenever estates in a time-share project are separately assessed, they shall continue to be separately assessed in subsequent fiscal years and, once a request for separate assessment is made with respect to a project, it is binding on all future time-share estate owners.",
    "(b) The interest that is to be separately assessed is the value of the right of recurrent, exclusive use or occupancy of real property, annually or on some other periodic basis, for a specific period of time that has been, or will be, allotted from the use or occupancy periods into which the project has been divided.",
    "(c) The separate assessment of a time-share estate may not be made by the assessor unless both of the following occur:",
    "(1) The person making the request certifies that the request for separate assessment has been approved in the manner provided in the organizational documents of the organization involved for approval of matters affecting the affairs of the organization generally.",
    "(2) A diagrammatic floor plan of the improvements, a copy of the documents setting forth the procedures for scheduling time and units to each time-share estate owner, and a list of every time-share estate owner, with a date notation thereon showing when, according to the organization’s records, each time-share estate was acquired, have been filed with the assessor. A plot map of the land showing the location of the improvements on the land need not be filed unless requested by the assessor. The organization shall file an annual statement for each succeeding assessment year, on or before April 1, with the assessor setting forth any changes to the required information known to the organization. The list or other information provided pursuant to this section is not a public document and shall not be open to public inspection, except as provided in Section 408.",
    "(d) Notwithstanding subdivision (c), this section shall not be construed to require any person making a request for separate assessment to meet the requirements of the Subdivision Map Act, nor shall the approval of any governmental agency be required for separate assessment.",
    "(e) The tax on a time-share estate that is separately assessed pursuant to this section shall be a lien solely on the time-share estate and shall be entered on and be subject to all provisions of law applicable to taxes on the secured roll, provided:",
    "(1) If the taxes on any time-share estate that is separately assessed remain unpaid at the time set for declaration of default for delinquent taxes, the taxes on the time-share estate, together with any penalties and costs that may have accrued thereon while on the secured roll, may be transferred to the unsecured roll.",
    "(2) Defaulted time-share estate taxes remaining unpaid on any prior year secured tax roll may be transferred to the unsecured roll and collected like any other tax on the unsecured roll.",
    "(f) The assessor shall provide to the principal office of each time-share project within the taxing jurisdiction, at the time and in the manner as he or she deems appropriate, adequate notice of the provisions of this section and other pertinent information relative to the implementation thereof.",
    "(g) The county may charge a fee for processing an application for separate assessment and for the initial and the ongoing costs, not to exceed the actual cost, of the separate assessment and billing, and mailings, with respect to a time-share project. This fee is subject to Chapter 12.5 (commencing with Section 54985) of Part 1 of Division 2 of Title 5 of the Government Code, and shall be proportionately allocated to each of the time-share estate owners. This fee may be collected commencing with the initial separate tax bills, and on subsequent tax bills, and deposited in the county’s general fund.",
    "(h) For purposes of this section, “time-share estate” applies to time-share estates, as defined in Section 11212 of the Business and Professions Code, that include a fee simple interest in the underlying property involved. However, “time-share estate” does not include time-share estates that are coupled with a leasehold interest or an estate for years.",
    "(i) Notwithstanding subdivision (a), when the assessor receives a written request to terminate the separate assessment of time-share estates in a time-share project under subdivision (a), the assessor shall, on the first lien date that occurs more than 60 days following the request, and on each lien date thereafter, prepare a single assessment for all time-share estates in the project. In order to obtain a single assessment, the person making the request shall provide certification that the request for a single consolidated assessment has been approved in the manner provided in the organization’s documents. The person making the request shall also state the name and address of that organization as the organization to receive the single consolidated assessment. On the first lien date, and continuing thereafter, the county shall assess the time-share project. Any lien for taxes shall attach as if the election previously made under subdivision (a) had not been made, and the county shall no longer charge the fees described in subdivision (g)."]
  -- CA:2188.9@RTC2188.9.200469721
  | .ca2188x9 =>
    ["(a) Whenever the assessor receives a written request for separate assessment of a time-share project, as defined in Section 11212 of the Business and Professions Code, the assessor shall, on the first lien date which occurs more than 60 days following the request, and on each lien date thereafter, separately assess the individual interests in the project described in subdivision (b) if the conditions specified in subdivision (c) have been met. Whenever a time-share project becomes subject to separate assessment, it shall continue to be so subject in subsequent fiscal years and once a request for separate assessment is made, it is binding on all future owners and occupants of the project.",
    "(b) The interest in a time-share project that is to be separately assessed is the value of the right of recurrent, exclusive use or occupancy of real property, annually or on some other periodic basis, for a period of time that has been, or will be, allotted from the use or occupancy periods into which the project has been divided.",
    "(c) A separate assessment may not be made by the assessor under this section unless:",
    "(1) The person making the request certifies that the request for separate assessment has been approved in the manner provided in the organizational documents of the organization involved for approval of matters affecting the affairs of the organization generally; and",
    "(2) A diagrammatic floor plan of the improvements, a copy of the documents setting forth the procedures for scheduling time and units to each time-share interest owner, and a list of every time-share interest owner, with a date notation thereon showing when, according to the organization’s records, each interest was acquired, have been filed with the assessor. A plot map of the land showing the location of the improvements on the land need not be filed unless requested by the assessor. The organization shall file an annual statement for each succeeding assessment year, on or before April 1, with the assessor, setting forth any changes to the required information known to the organization. The list or other information provided pursuant to this section is not a public document and shall not be open to public inspection, except as provided in Section 408 of the Revenue and Taxation Code.",
    "(d) Notwithstanding the provisions of subdivision (c), this section shall not be construed to require applicants for separate assessments to meet the requirements of the Subdivision Map Act, nor shall the approval of any governmental agency be required for separate assessment except for the assessor’s approval.",
    "(e) The assessor shall cumulate all the separate assessments in a time-share project and enter the total assessment on the secured roll in the name of the organization or time-share owners’ association. The assessor shall notify each owner of a time-share interest subject to separate assessment under this section of the amount of an increased assessment pursuant to Section 619.",
    "(f) The tax on the total assessment with respect to a time-share project shall be a lien on the entire time-share project and shall be subject to all provisions of law applicable to taxes on the secured roll.",
    "(g) The tax collector shall send a single tax bill, with an itemized breakdown detailing the taxes applicable to each separate assessment, to the time-share project organization or owners’ association.",
    "(h) The assessor shall provide to the principal office of each time-share project within the taxing jurisdiction, at that time and in that manner as he or she deems appropriate, adequate notice of the provisions of this section and other pertinent information relative to the implementation thereof.",
    "(i) The county may charge a fee for processing the application for separate assessment and for the initial and ongoing costs of separate assessment and implementing subdivision (g), not to exceed the actual costs. Fees shall be subject to Chapter 12.5 (commencing with Section 54985) of Part 1 of Division 2 of Title 5 of the Government Code, and may be collected commencing with the initial separate tax bills, and on subsequent tax bills, and shall be deposited in the county’s general fund.",
    "(j) This section shall not apply to time-share estates or to time-share projects that are subject to the provisions of Section 2188.8.",
    "(k) Notwithstanding subdivision (a), when the assessor receives a written request to terminate the separate assessment of a time-share project under subdivision (a), the assessor shall, on the first lien date that occurs more than 60 days following the request, and on each lien date thereafter, prepare a single assessment for the time-share project without an itemized breakdown detailing the taxes applicable to each separate assessment in the time-share project. In order to obtain a single assessment, the person making the request shall provide certification that the request for a single consolidated assessment has been approved in the manner provided in the organization’s documents. The person making the request shall also state the name and address of that organization as the organization to receive the single consolidated assessment. On the first lien date, and continuing thereafter, the county shall assess the time-share project. Any lien for taxes shall attach as if the election previously made under subdivision (a) had not been made, and the county shall no longer charge the fees described in subdivision (i)."]
  -- CA:2188.10@RTC2188.10.19915326
  | .ca2188x10 =>
    ["(a) Whenever the assessor receives a written request for separate assessment of a pro rata portion of the real property of a mobilehome park which changed ownership pursuant to subdivision (c) of Section 62.1 as the result of the transfer of a share or shares of voting stock or other ownership or membership interest or interests, the assessor shall, on the first lien date which occurs more than 60 days following the request, and on each lien date thereafter, separately assess the portion or portions of real property described in subdivision (b) if the conditions specified in subdivision (c) have been met. Whenever a portion of the real property of a mobilehome park becomes subject to separate assessment, it shall continue to be subject to separate assessment in subsequent fiscal years and once a request for separate assessment is made, it is binding on all future owners of the voting stock or other ownership or membership interests in the entity which owns the park.",
    "(b) The interest that is to be separately assessed is the value of the pro rata portion of the real property of the mobilehome park which changed ownership pursuant to subdivision (c) of Section 62.1.",
    "(c) A separate assessment may not be made by the assessor under this section unless the following conditions are met:",
    "(1) The governing board of the mobilehome park makes the request for separate assessment and certifies that the request has been approved in the manner provided in the organizational documents of the entity owning the mobilehome park.",
    "(2) Information is filed with the assessor listing all of the following:",
    "(A) The total number of outstanding shares of voting stock of, or other ownership or membership interests in, the entity which owns the mobilehome park.",
    "(B) The number of shares of voting stock, or other ownership or membership interests, which have been transferred and resulted in the change in ownership of portions of the real property of the park pursuant to subdivision (c) of Section 62.1, together with the names and addresses of the owners of the transferred voting stock or other ownership or membership interests.",
    "(C) Any other information as the assessor may require.",
    "The entity owning the mobilehome park shall file an annual statement for each succeeding assessment year, on or before April 1, with the assessor, setting forth any changes to the required information known to the entity. The information provided pursuant to this section is not a public document and shall not be open to public inspection, except as provided in Section 408.",
    "(d) Nothing in this section shall be construed to require applicants for separate assessments to meet the requirements of the Subdivision Map Act, nor shall the approval of any governmental agency be required for separate assessment except for the assessor’s approval.",
    "(e) The assessor shall cumulate all the separate assessments in a mobilehome park and enter the total assessment on the secured roll in the name of the entity which owns the park. The assessor shall notify each owner of a portion of the real property of the park subject to separate assessment under this section of the amount of an increased assessment pursuant to Section 619.",
    "(f) The tax on the total assessment of the mobilehome park shall be a lien on the real property of the park and shall be subject to all provisions of law applicable to taxes on the secured roll.",
    "(g) The tax collector shall send a single tax bill, with an itemized breakdown detailing the taxes and the allocated portion of any fee imposed pursuant to subdivision (i) applicable to each separate assessment, to the entity owning the mobilehome park.",
    "(h) The assessor shall provide to owners of voting stock or other ownership or membership interest in a mobilehome park entity subject to subdivision (c) of Section 62.1, and to the governing board of the park, at that time and in that manner as the assessor deems appropriate, adequate notice of the provisions of this section and other pertinent information relative to the implementation thereof.",
    "(i) The county may charge a fee for processing the application for separate assessment, and for the initial and ongoing costs of separate assessment and implementing subdivision (g), not to exceed actual costs. This fee shall be subject to Chapter 12.5 (commencing with Section 54985) of Part 1 of Division 2 of Title 5 of the Government Code, and shall be allocated to each owner of a share of voting stock or other ownership or membership interest for which a separate assessment has been made. The fee may be collected commencing with the initial separate tax bills, and on subsequent tax bills, and shall be deposited in the county’s general fund.",
    "(j) The governing board of the entity which owns the mobilehome park shall collect the allocated portion of any fee charged pursuant to subdivision (i) and any itemized taxes applicable to a separate assessment from the owner of the voting stock or other ownership or membership interest whose acquisition of the interest resulted in the separate assessment. The fees and taxes resulting from separate assessment shall be deducted from the proportional cost of the fees and taxes collected from the remaining owners or members."]
  -- CA:2189@RTC2189.19942292
  | .ca2189 =>
    ["(a) A tax on personal property is a lien on any real property on the secured roll also belonging to the owner of the personal property, if the personal property is located upon that real property on the lien date, and if the fact of the lien is shown on the secured roll opposite the description of the real property. However, if that real property is transferred or conveyed to a bona fide purchaser for value after the lien date, but prior to the date upon which the assessment on the personal property is made, and the purchaser of that property did not own, claim, possess, or control the personal property at any time from the lien date until the date upon which that assessment was made, the taxes on the personal property shall be placed on the unsecured roll and shall not be a lien on the real property.",
    "(b) Any failure or omission to show the fact of a lien as described in subdivision (a) for personal property taxes on the secured roll opposite the description of real property shall not operate to invalidate those personal property taxes, but in that case the tax shall be collected in the same manner as taxes on the unsecured roll. However, if the fact of lien is erroneously entered on the secured roll opposite the description of real property belonging to someone other than the owner of the personal property on the lien date, then the delinquency penalty provided for in Chapter 4 of Part 5 shall not attach until December 10 at 5 p.m. or, if December 10th falls on Saturday, Sunday, or a holiday at 5 p.m. on the next business day."]
  -- CA:2189.3@RTC2189.3.19855424
  | .ca2189x3 =>
    ["A tax on personal property belonging to an owner of real property on the secured roll located in the same county as the personal property, where the personal property is not located upon the real property on the lien date, is, on and after the lien date, a lien on the real property, having the force, effect and priority of a judgment lien from and after the lien date, if, on or before the lien date:",
    "(a) The assessor, at his or her discretion, with the approval of the board of supervisors, and at the request of the taxpayer, determines and issues to the taxpayer a certificate that the real property is sufficient to secure the payment of the tax.",
    "(b) The taxpayer records the certificate with the county recorder.",
    "Any tax which becomes a lien on the real property in accordance with this section shall be subject to the provisions of this division relating to the rate and date of payment of taxes on the secured roll for the current year; and in the event of any delinquency in the payment of such tax, the personal property on which it has been levied shall be subject to seizure and sale in accordance with Sections 2951 to 2963, inclusive, of this code.",
    "This section does not apply to any tax which became a lien on the first Monday in March of 1958, and shall first be operative with respect to taxes levied for the fiscal year 1959–60."]
  -- CA:2189.7@RTC2189.7.1986142010
  | .ca2189x7 =>
    ["Except as otherwise provided in subdivision (a), (b), or (c), the assessment of any floating home made pursuant to Section 229 shall be entered on the secured roll and shall be subject to all provisions of law applicable to taxes on the secured roll.",
    "(a) If the taxes on any floating home are not a lien on real property of the owner of the floating home pursuant to Section 2188.1, 2189, or 2189.3 and are unpaid when any installment of taxes on the secured roll becomes delinquent, the tax collector may use the procedures applicable to the collection of delinquent taxes on the unsecured roll.",
    "(b) If the taxes on any floating home which are not a lien on real property of the owner of the floating home remain unpaid at the time set for the declaration of default for delinquent taxes of the floating home on the secured roll, the taxes, together with any penalties and costs which may have accrued thereon while on the secured roll, shall be transferred to the unsecured roll.",
    "(c) The taxes on floating homes may be paid in two installments as provided in Chapter 2.1 (commencing with Section 2700) of Part 5, notwithstanding Section 2605 and whether or not the county board of supervisors has adopted a resolution in accordance with Section 2700."]
  -- CA:2189.5@RTC2189.5.20011211
  | .ca2189x5 =>
    ["Every tax on personal property and improvements, located upon or appurtenant to a leasehold estate for the production of gas, petroleum or other hydrocarbon substances from beneath the surface of the earth, and belonging to the owner of the leasehold estate, may be secured by the leasehold estate, when, in the opinion of the assessor, the leasehold estate is of sufficient value to constitute security for the payment of all taxes upon that personal property or improvements and upon that leasehold estate. In the event of delinquency in the payment of that tax, the personal property, improvements, and leasehold estate shall be subject to seizure and sale in the same manner as provided for the seizure and sale of unsecured personal property, in Sections 2951 to 2962, inclusive, at any time within three years after the delinquency. Suit may be brought against an assessee of those taxes in the event of delinquency in the payment thereof.",
    "If the tax thereon remains unpaid at the time set for the declaration of default for delinquent taxes, the tax together with any penalty and costs as may have accrued thereon while on the secured roll shall be transferred to the unsecured roll.",
    "Those taxes that are delinquent at the time the amendment to this section, enacted at the 1973–74 Regular Session, goes into effect may also be transferred to the current unsecured roll."]
  -- CA:2189.6@RTC2189.6.20011212
  | .ca2189x6 =>
    ["Improvements that constitute component parts of a water distribution system located in whole or in part on property assessed to a person other than the assessee of the land on which they are located shall be assessed as improvements on the secured roll. However, those assessments shall not be a lien on the land on which those improvements are located and that fact shall be noted on the secured roll.",
    "If the tax thereon is unpaid when any installment of secured taxes becomes delinquent, the tax collector may use the same collection procedures available for the collection of taxes on the unsecured roll.",
    "If the tax thereon remains unpaid at the time set for the declaration of default for delinquent taxes, the tax together with any penalty and costs that may have accrued thereon while on the secured roll shall be transferred to the unsecured roll."]
  -- CA:2190@RTC2190.198531614
  | .ca2190 =>
    ["Notwithstanding any provision of law to the contrary, the assessment of any possessory interest in tax-exempt real estate to which the exemption authorized by Section 218 has been applied shall be entered on the secured roll. However, the assessment shall not be a lien on the tax-exempt real estate and that fact shall be noted on the secured roll.",
    "If the tax thereon is unpaid when any installment of taxes on the secured roll becomes delinquent, the tax collector may use the procedures which are applicable to the collection of taxes on the unsecured roll.",
    "If the tax thereon remains unpaid at the time set for the declaration of default for delinquent taxes, the tax applicable to the possessory interest together with any penalties and costs which may have accrued thereon while on the secured roll shall be transferred to the unsecured roll."]
  -- CA:2191.3@RTC2191.3.20071892
  | .ca2191x3 =>
    ["(a) The tax collector may make the filing specified in subdivision (b) where either of the following occurs:",
    "(1) There is a tax on any of the following:",
    "(A) A possessory interest secured only by a lien on that taxed possessory interest.",
    "(B) Goods in transit, not secured by any lien on real property.",
    "(C) Improvements that have been assessed pursuant to Section 2188.2.",
    "(D) Off-roll taxes on escape assessments where the error was not the fault of the assessee and the escape taxes are being paid pursuant to Section 4837.5.",
    "(E) Unsecured property not secured by a lien on any real property, and where the tax has become delinquent or where there are prior unpaid and delinquent taxes with respect to that same property.",
    "(2) A tax has been entered on the unsecured roll pursuant to Section 482, 531.2, or 4836.5, or transferred to the unsecured roll pursuant to any provision of law.",
    "(b) A filing for record without fee in the office of the county recorder of any county of a certificate specifying the amount due, the name, the last four digits of his or her federal social security number, if known, and last known address of the assessee liable for the amount, and compliance with all provisions of this division with respect to the computation and levy of the tax if compliance has in fact occurred. The procedure authorized by this section is cumulative to the procedure provided by Sections 2951 and 3003. The county recorder shall, within 30 days after a filing as described in this subdivision with respect to delinquent taxes on unsecured property, send a notice of the filing to the assessee at the assessee’s last known address. The notice shall contain the information contained in the filing, and shall prominently display on its face the following heading:",
    "“THIS IS TO NOTIFY YOU THAT A TAX LIEN HAS BEEN FILED WITH RESPECT TO UNSECURED PROPERTY”"]
  -- CA:2191.4@RTC2191.4.19975461
  | .ca2191x4 =>
    ["From the time of filing the certificate for record pursuant to Section 2191.3, the amount required to be paid together with interest and penalty constitutes a lien upon all personal and real property in the county owned by and then assessed to and in the same name as the assessee named in the certificate or acquired by him or her in that name before the lien expires, except that the lien upon unsecured property shall not be valid against a purchaser for value or encumbrancer without actual knowledge of the lien when he or she acquires his or her interest in the property. The lien has the force, effect, and priority of a judgment lien and continues for 10 years from the time of the recording of the certificate unless sooner released or otherwise discharged.",
    "Within 10 years from the date of the recording of the certificate or within 10 years from the date of the last extension of the lien, the lien may be extended by filing for record a new certificate in the office of any county recorder and from the time of the filing the lien as obtained under the original certificate shall be extended to all personal and real property in the county owned by the assessee for 10 years unless sooner released or otherwise discharged. Execution shall issue upon the lien upon request of the tax collector or the official collecting taxes on the unsecured roll in the same manner as execution may issue upon other judgments, and sales shall be held under that execution as prescribed in the Code of Civil Procedure."]
  -- CA:2194@RTC2194.19951891
  | .ca2194 =>
    ["(a) Except as otherwise provided in this chapter, the judgment is satisfied and the lien removed when, but not before, either of the following occur:",
    "(1) The tax is paid or legally canceled.",
    "(2) The property is sold to satisfy the tax lien.",
    "(b) For purposes of this section, the tax is not deemed paid or legally canceled by virtue of a sale of a tax certificate for that tax pursuant to Section 4521."]
  -- CA:2196@RTC2196.19984972
  | .ca2196 =>
    ["(a) If the tax collector determines, following the presentation of evidence by the owner or assessee of real property, that a lien on that property for unpaid taxes, assessments, fees, or charges levied by a local public entity has been erroneously filed for recordation, the tax collector shall send a document to the recorder stating the facts that indicate the erroneous filing. The document shall be clearly labeled with the words “Removal of Invalid Lien,” and shall be signed by either the tax collector or his or her deputy.",
    "(b) The recorder shall mail the original “Removal of Invalid Lien” document to the owner of the property after recording the document.",
    "(c) For purposes of this section, “local public entity” means a county, a city, or a district."]
  -- CA:2191.6@RTC2191.6.198531615
  | .ca2191x6 =>
    ["Except as otherwise provided in Section 2191.4, the lien resulting from the recording of the certificate pursuant to Section 2191.3 shall be removed and discharged either:",
    "(a) Upon payment of the tax, any applicable penalty and interest, and a recording fee in the amount required by Section 27361.3 of the Government Code for each release of lien issued for each county in which the certificate was recorded, and upon the recording of a certificate of release or discharge of the lien in the office of the recorder of each county in which the certificate was filed. The recording fee, together with a certificate of release or discharge, shall be transmitted to the county recorder who shall record the certificate; or",
    "(b) When the tax is legally canceled and a certificate of release or discharge is recorded in the office of the county recorder. A recording under this subdivision shall be made without fee."]
  -- CA:2209@RTC2209.1975486
  | .ca2209 =>
    ["“Executive order” means any order, plan, requirement, rule or regulation issued:",
    "(a) By the Governor, or",
    "(b) By any officer or official serving at the pleasure of the Governor, or",
    "(c) By any agency, department, board or commission of state government; provided that the term “executive order” shall not include any order, plan, requirement, rule or regulation issued by the State Water Resources Control Board or by any regional water quality control board pursuant to Division 7 (commencing with Section 13000) of the Water Code.",
    "It is the intent of the Legislature that the State Water Resources Control Board and regional water quality control boards will not adopt enforcement orders against publicly owned dischargers which mandate major waste water treatment facility construction costs unless federal financial assistance and state financial assistance pursuant to the Clean Water Bond Act of 1970 and 1974, is simultaneously made available.",
    "“Major” means either a new treatment facility or an addition to an existing facility, the cost of which is in excess of 20 percent of the cost of replacing the facility."]
  -- CA:2227@RTC2227.202183
  | .ca2227 =>
    ["(a) (1) Annually, the Department of Finance shall transmit to each city and each county an estimate of the percentage change in the population of the city or the county. The estimates shall indicate the percentage change in the resident population, excluding the population in state mental and correctional facilities and in federal correctional and federal military installations, of each city and each county between January 1 of the prior year and January 1 of the current year. Except as provided in paragraph (2), those statements shall be transmitted by May 1.",
    "(2) For the 2021 calendar year, the statement required by paragraph (1) shall be transmitted by May 7.",
    "(b) The Department of Finance may request data from any local agency to be used to prepare the population estimate required by this section. If any local agency fails to supply the requested data, the department is not required to provide an estimate for that agency, but may do so using the method deemed most appropriate by the department."]
  -- CA:2228.1@RTC2228.1.1977915
  | .ca2228x1 =>
    ["(a) Annually, the Department of Finance shall transmit to each community college district an estimate of its annual percentage change in adult population. Such estimates shall indicate the percentage change in the resident population within the geographic boundaries of the district consistent with the geographic boundaries used to determine the assessed valuation for the current and budget fiscal years excluding the population in state and federal correctional institutions and all full-time enrollment associated with four-year educational institutions with an enrollment of 3,000 or more and persons residing in military barracks of each district between January 1 of the prior year and January 1 of the current year if possible, or between the fall school census week of the prior fiscal year and the fall school census week of the current year. Such statements shall be transmitted by May 15.",
    "The Department of Finance may request data from any local agency to be used to prepare the population estimate required by this section. If any local agency fails to supply the requested data, the department is not required to provide an estimate for the school district affected, but may do so using the method deemed most appropriate by the department after first notifying the community college district.",
    "(b) If the total population of a district as currently delineated was within 15 percent of the total population of one or more cities or counties or city and county each of whose population is 50 percent or more within the district as of the most recent federal special or decennial census or local census carried out under the Department of Finance supervision covering the area in question, it may apply to the Department of Finance for a special estimate of the percentage change in total population of the corresponding area for the past year. The department will prepare the estimate in accordance with the data and methods used pursuant to Section 2227 of the Revenue and Taxation Code and the district may use the estimate in lieu of the estimate prepared under subdivision (a) of this section."]
  -- CA:2228@RTC2228.1984193112
  | .ca2228 =>
    ["(a) The annual percentage change in population for special districts shall be the percentage changes established pursuant to Section 2227 and this section:",
    "(1) If a special district is located entirely within a city, the annual percentage change in population for the district shall be that established for the city pursuant to Section 2227.",
    "(2) If a special district is located entirely within the unincorporated area of a county, the annual percentage change in population for the district shall be that established for the county or the unincorporated area of the county.",
    "(3) If a special district is located within a single county or within more than one city or any combination of cities and unincorporated areas within a single county, the annual percentage change in population for the district shall be that established for the county or the weighted average of the percentage change of each city and the unincorporated area.",
    "(4) If a special district is located within more than one county, the annual percentage change in population for the district shall be the weighted average of the percentage change of each county or city or unincorporated area within the district or any combination, provided that the areas selected are mutually exclusive.",
    "(b) The Department of Finance may request data from any local jurisdiction to be used to prepare the percentage change in population required by this section. The Department of Finance shall determine the weights to be used in establishing weighted averages.",
    "(c) If the governing body of a special district determines that the percentage change in population in subdivision (a) will not be accurate for the district, it may, before June 1, request the Department of Finance to prepare a special population change estimate for the district. The department shall comply with the request before September 1, and the estimate prepared by the department shall be used to determine population change for purposes of this chapter. The district shall reimburse the department for the actual cost of preparing the estimate."]
  -- CA:2229@RTC2229.19942293
  | .ca2229 =>
    ["(a) Any classification or exemption of property for purposes of ad valorem property taxation enacted by the Legislature after January 1, 1973, shall be reimbursed by the state for the 1973–1974 fiscal year and for each fiscal year thereafter.",
    "(b) For purposes of this section the actual loss of revenue does not include potential revenue from property of a type which was not being assessed and taxed on January 1, 1973.",
    "(c) Upon appropriation of reimbursement funds by the Legislature, each county auditor shall file a claim with the Controller on or before September 30 for reimbursement of the tax loss attributable to the exemption. The Controller shall pay on or before December 30 of each year one-half of the amount claimed and shall pay the other one-half on or before April 30. The Controller may audit, or may request the State Board of Equalization to audit, any of these claims or payments. This section does not apply to classes of property affected by Sections 988, 1152, 5303, and subdivision (c) of Section 227.",
    "(d) The Legislative Analyst shall review any classification or exemption of property to which this section is applicable and shall report to the Legislature on the general economic effects thereof. This report shall be submitted at least one year prior to the date on which the classification or exemption is scheduled to terminate.",
    "(e) Any claim alleging that the reimbursement requirements of this section have not been complied with shall be presented directly to the Legislature and Sections 905.2 and 945.4 of the Government Code shall not apply thereto."]
  -- CA:2230@RTC2230.1977309
  | .ca2230 =>
    ["The state shall annually reimburse cities and counties for the net loss of revenue from each statute enacted after January 1, 1973, which provides for a sales or use tax exemption. The reimbursement shall be made, when funds have been appropriated by the Legislature, as follows:",
    "(a) Twenty percent of the local net loss shall be distributed to the counties in the same ratio as the total amount of sales and use taxes collected in each county is to the whole. This amount of money shall be deposited by the board of supervisors in the local transportation fund established pursuant to Section 29530 of the Government Code. These moneys shall become part of the local transportation fund and shall be appropriated in the same manner and for the same purposes specified in Section 29531 of the Government Code.",
    "(b) Eighty percent of the local net loss shall be distributed to cities and counties in the same ratio as provided in Section 30462 for the distribution of moneys from the Cigarette Tax Fund.",
    "The distribution of reimbursement moneys pursuant to this section shall be made at the same time and in the same manner as provided in Section 30462 for the distribution of moneys from the Cigarette Tax Fund.",
    "For purposes of this section the Director of Finance shall estimate the annual net loss of revenue to local agencies. In the case of legislative bills which provide for a sales or use tax exemption, the Director of Finance shall prepare an estimate of the annual net loss of revenue to local agencies during the initial fiscal year in which the bill becomes effective. An appropriation consistent with such estimate shall be included in the bill. In subsequent fiscal years an appropriation to reimburse local agencies as required by this section shall be included in the State Budget. The amount included each year in the State Budget shall be changed by the estimated percentage change from the prior year, in the amount of revenue distributed to cities and counties pursuant to Part 1.5 (commencing with Section 7200) of Division 2.",
    "For purposes of this section the net loss of revenue does not include (i) potential revenue from the sale or use of property of a type which was not being taxed on January 1, 1973, or (ii) the amount which would have been deducted by the Board of Equalization pursuant to Section 7204.3 for the cost of administering local sales and use tax ordinances.",
    "In lieu of distributing reimbursement revenue as provided in this section, any statute exempting property from sales or use tax may provide an alternative procedure for such distribution.",
    "Any claim alleging that the reimbursement requirements of this section have not been complied with shall be presented directly to the Legislature and the provisions of Sections 905.2 and 945.4 of the Government Code shall not apply thereto."]
  -- CA:2241@RTC2241.198687930
  | .ca2241 =>
    ["When a bill is introduced in the Legislature, and each time a bill is amended, the Legislative Counsel shall determine whether the bill requires state reimbursement to local agencies or school districts pursuant to Section 2229 or 2230. The Legislative Counsel shall make this determination known in the digest of the bill and shall describe in the digest the basis for this determination.",
    "In making any determination required by this section the Legislative Counsel shall disregard any provision in a bill which would make inoperative the reimbursement requirements of Section 2229 or 2230, and shall make his or her determination irrespective of any provision to that effect."]
  -- CA:2233@RTC2233.198216385
  | .ca2233 =>
    ["(a) The Director of Finance shall include in the Governor’s Budget an appropriation for a statute which has an otherwise minimal fiscal effect on local agencies or school districts if the director determines that the fiscal effect of the statute and other related statutes is, in the aggregate, significant.",
    "(b) No claim shall be made pursuant to Sections 2229 and 2231, nor shall any payment be made on claims submitted pursuant to Sections 2229 and 2231, unless such claims exceed two hundred dollars ($200), provided that a county superintendent of schools or county may submit a combined claim on behalf of direct service districts or special districts within their county if the combined claim exceeds two hundred dollars ($200) even if the individual direct service or special district’s claims do not each exceed two hundred dollars ($200). The county superintendent of schools or county shall determine if the submission of such combined claim is economically feasible and shall be responsible for disbursing such funds to each direct service or special district. Such combined claims may be filed only when the superintendent of schools or county is the fiscal agent for such districts. All subsequent claims based upon the same mandate shall only be filed in such combined form."]
  -- CA:2237.2@RTC2237.2.1982452
  | .ca2237x2 =>
    ["(a) Annually, no later than 90 days following the end of the fiscal year, each local agency (as defined in Section 95) shall report to the Controller any ad valorem property tax levied by or on behalf of the local agency for the current fiscal year at a rate which is in excess of the limitation prescribed by subdivision (a) of Section 1 of Article XIIIA of the Constitution. For purposes of this section, ad valorem property taxes levied by the county or by a special district governed by the board of supervisors at a rate in excess of the limitation prescribed in subdivision (a) of Section 1 of Article XIIIA of the Constitution shall be reported by the county auditor.",
    "(b) The information to be reported pursuant to this section shall be provided on a form to be specified by the Controller and shall include all of the following information:",
    "(1) A description of the local obligation or indebtedness for which the tax is levied.",
    "(2) The reason for the exemption from the limitation prescribed by subdivision (a) of Section 1 of Article XIIIA of the Constitution.",
    "(3) The date of the election authorizing each tax levy, the results of the election, and a copy of the ballot measure, if the levy was authorized by election.",
    "(4) The tax rate and the total revenues expected to be generated in the fiscal year.",
    "(5) Actual revenues, if any, generated from the levy in the prior fiscal year and actual expenditures, if any, made in the prior year for the local obligation or indebtedness for which the tax was levied.",
    "(6) Any other information relating to the levy of property tax at a rate in excess of the limitation prescribed by subdivision (a) of Section 1 of Article XIIIA which the Controller deems relevant.",
    "(c) With respect to ad valorem property tax levies in excess of the rate limitation prescribed in subdivision (a) of Section 1 of Article XIIIA of the Constitution which have been authorized by the voters but not collected during the fiscal year, each local agency shall report the information specified in paragraphs (1), (2), and (3) of subdivision (b).",
    "(d) The official of each local agency responsible for submitting the report required by this section shall certify that the information submitted is, to the best of his or her knowledge, true and accurate.",
    "(e) The Controller shall require that any property tax levied at a rate in excess of the limit prescribed by subdivision (a) of Section 1 of Article XIIIA of the Constitution be reported in the manner specified in this section.",
    "(f) For purposes of this section, an “ad valorem property tax” shall be any tax or assessment imposed on the basis of the value of the real property, including any special ad valorem assessment."]
  -- CA:2261.1@RTC2261.1.1975486
  | .ca2261x1 =>
    ["(a) Any county which was providing structural fire protection services in unincorporated areas of the county during the 1971–1972 or the 1972–1973 fiscal years and which did not levy a property tax for such services as provided in Section 25643 of the Government Code, may establish a maximum property tax rate for such areas as provided in this section. The maximum property tax rate for such areas shall be determined in the manner provided in subdivisions (b) and (c) of Section 2264.",
    "(b) Whenever a maximum property tax rate has been established for an unincorporated area as provided in subdivision (a), such unincorporated area shall be a “special district”, as provided in Section 2216, for all purposes of this chapter."]
  -- CA:2262@RTC2262.1977309
  | .ca2262 =>
    ["The maximum property tax rate which may be levied by any city shall be:",
    "(1) For general law cities, the aggregate of all citywide property tax rates which were levied for general city purposes in either the 1971–1972 or the 1972–1973 fiscal year, at the option of the city council; provided that if the aggregate of such property tax rates was less than one dollar ($1) in both the 1971–1972 and the 1972–1973 fiscal years, the maximum property tax rate for such cities shall be one dollar ($1). In addition, any property tax rate authorized by the voters of a city as provided in Section 43068 of the Government Code which was not levied as part of the aggregate of citywide taxes in the fiscal year selected by the city council pursuant to this subdivision may also be levied.",
    "(2) For charter cities, the maximum rate, or rates, specified in the charter; provided that any rate in excess of such maximum rate which is authorized by Section 43072 of the Government Code or by Section 35 of Chapter 1 of the Statutes of 1968 (First Extraordinary Session) and which was levied during either the 1971–1972 or the 1972–1973 fiscal year may continue to be levied. If no maximum rate is specified in the charter, or if a maximum rate is specified but such rate is applicable only to a portion of the purposes for which such city is levying an ad valorem property tax, the maximum rate shall be the rate levied by the city for either the 1971–1972 or the 1972–1973 fiscal year, at the option of the city council. In addition, if the voters of a charter city, pursuant to provisions of the charter or of general law, have authorized an additional rate, such augmented rate shall be the maximum property tax rate."]
  -- CA:2263.1@RTC2263.1.1973358
  | .ca2263x1 =>
    ["This section shall apply only to special districts formed between January 1, 1972, and the effective date of this section.",
    "(a) For special districts the governing body of which is separately and directly elected by the qualified voters of the district, in the event that a maximum property tax rate cannot be established for such district pursuant to the provisions of Section 2263, the governing body may, by resolution, apply to the board of supervisors of the county in which the district, or the major portion of the assessed value thereof, is located to determine the maximum tax rate. Upon receipt of such a resolution the board of supervisors shall, by resolution, determine the maximum tax rate for the district. Such rate shall be sufficient to permit the district to provide the programs and services for which it was formed.",
    "(b) For special districts the governing body of which is a city council, a board of supervisors or is appointed to office, in the event that a maximum tax rate cannot be established for such district pursuant to the provisions of Section 2263, the governing body may, by resolution, apply to the local agency formation commission in the county in which the district is located to determine the maximum tax rate. Upon receipt of such a resolution the local agency formation commission shall hold a hearing and shall determine the maximum tax rate for the district. Such rate shall be sufficient to permit the district to provide the programs and services for which it was formed. Procedures for holding such a hearing and making such a determination shall follow, as nearly as is practicable, the procedures provided in the District Reorganization Act (Division 1 (commencing with Section 56000) of Title 6 of the Government Code) for hearing and determination by a local agency formation commission."]
  -- CA:2263@RTC2263.1977309
  | .ca2263 =>
    ["The maximum property tax rate which may be levied by, or on behalf of, a special district formed prior to January 1, 1972, shall be:",
    "(1) The maximum property tax rate authorized by the enabling statute under which the district is organized; provided that any rate in excess of such maximum rate which is authorized by Section 35 of Chapter 1 of the Statutes of 1968 (First Extraordinary Session) and which was levied during either the 1971–1972 or the 1972–1973 fiscal year may continue to be levied.",
    "(2) If no such maximum property tax rate is provided by statute, or if a maximum property tax rate is provided but such rate is applicable only to a portion of the purposes for which such district is levying an ad valorem property tax, the maximum rate shall be the rate levied by, or on behalf of, the district for either the 1971–1972 or the 1972–1973 fiscal year, at the option of the governing body of the district. If a district operates on a calendar year, the maximum rate which may be levied pursuant to this subdivision shall be that levied in either calendar 1972 or calendar 1973, at the option of the governing body of the district.",
    "(3) In addition, if the voters of a district, pursuant to provisions of the enabling statute under which the district is organized, have authorized an additional rate, such augmented rate shall be the maximum property tax rate."]
  -- CA:2263.4@RTC2263.4.1980120882
  | .ca2263x4 =>
    ["Notwithstanding paragraph (2) of Section 2263, the maximum property tax rate which may be levied by, or on behalf of, a harbor district shall be the greater of three cents ($0.03) per one hundred dollars ($100) of assessed valuation or the rate levied by, or on behalf of, the district for either the 1971–1972 or the 1972–1973 fiscal year, at the option of the governing body of the district. If a district operates on a calendar year, the maximum rate which may be levied pursuant to this subdivision shall be the greater of three cents ($0.03) per one hundred dollars ($100) of assessed valuation or that levied in either calendar 1972 or calendar 1973, at the option of the governing body of the district. Beginning in the 1981–82 fiscal year, the maximum property tax rate which may be levied shall be the greater of 75/10,000 of 1 percent of assessed valuation or the rate levied by, or on behalf of, the district for either the 1971–72 or the 1972–73 fiscal year, at the option of the governing body of the district. If a district operates on a calendar year, the maximum rate which may be levied pursuant to this section shall be greater of 75/10,000 of 1 percent of assessed valuation or that levied in either calendar year 1972 or calendar year 1973, at the option of the governing body of the district.",
    "In addition, if the voters of a district, pursuant to provisions of the enabling statute under which the district is organized, have authorized an additional rate, such augmented rate shall be the maximum property tax rate."]
  -- CA:2264@RTC2264.1973358
  | .ca2264 =>
    ["In the event that a local agency elects to follow the provisions of Part 3.5 (commencing with Section 2131) of this division, for levying a property tax rate in certain special districts, the maximum property tax rate for such districts shall be determined as provided in this section. For all purposes of this chapter, such maximum property tax rate shall be applied to the total assessed value within such district. In such situations the actual property tax rate for such a district shall be levied in each county in which the district is situated as provided in Part 3.5 without regard to the limitations provided elsewhere in this article.",
    "(a) If a maximum property tax rate is provided in the enabling statute under which the district is organized, the maximum property tax rate for the district shall be the rate provided by statute.",
    "(b) If no maximum property tax rate is provided by statute, the maximum property tax rate for such a district shall be the rate determined by dividing the receivable property tax revenue of the district by the total assessed value within the district. The governing body of a district may elect, at its option, to use either the 1971–1972 or the 1972–1973 fiscal year as the basis for determining the maximum property tax rate pursuant to this subdivision.",
    "(c) As used in this section:",
    "(1) “Receivable property tax revenue” means the amount of revenue from ad valorem property taxation which a district would have received in any fiscal year if the district’s ad valorem property taxes for such year had been collected for all taxable property within the district, without regard to delinquencies, penalties or other modifications or adjustments.",
    "(2) “Total assessed value within the district” means all assessed value in each county in which the district is located which is subject to ad valorem property taxation by, or on behalf of, such district; plus the assessed value in each such county which is attributable to the homeowners’ property tax exemption and to the business inventory property tax exemption and which otherwise would have been subject to ad valorem property taxation by, or on behalf of, such district."]
  -- CA:2266@RTC2266.1977309
  | .ca2266 =>
    ["This section shall provide an alternate procedure to the other provisions of this chapter for establishing maximum property tax rates.",
    "The maximum property tax rate which may be levied by, or on behalf of, a local agency shall be a rate equivalent to the following:",
    "(1) The maximum property tax rate which could have been levied for such agency pursuant to any provision of this chapter for the prior fiscal year, plus",
    "(2) A property tax rate, not less than zero, on the secured roll which would produce an amount of property tax revenue equal to the following:",
    "(a) The amount of property tax revenue which would be received by such agency in the current fiscal year by levying the rate identified in subparagraph (1) of this paragraph against the agency’s total assessed value for the current fiscal year, subtracted from",
    "(b) The amount of property tax revenue which would be received by such agency in the current fiscal year if its property tax revenue from the prior year were to change by a percentage equal to the following: the percentage change in the population of the agency (as determined pursuant to Section 2227 or 2228) plus the percentage change in the cost of living (as determined pursuant to Section 2212) which is applicable to the agency.",
    "As used in this section “property tax revenue from the prior year” means the revenue which would have been received by a local agency in the prior fiscal year by levying the maximum property tax rate authorized by this chapter against the total assessed value for such year.",
    "As used in this section “total assessed value” means all assessed value subject to ad valorem property taxation by a local agency plus assessed value attributable to the homeowners’ property tax exemption and to the business inventory property tax exemption.",
    "Any property tax rate established pursuant to this section shall be the maximum property tax rate for a local agency until such rate is subsequently changed or adjusted pursuant to the provisions of this section or other provisions of this chapter."]
  -- CA:2266.5@RTC2266.5.1975631
  | .ca2266x5 =>
    ["This section shall provide an alternate procedure to the other provisions of this article for establishing maximum property tax rates.",
    "In the event that a chartered city assesses property and collects taxes and transfers such functions to the county in which such city is located, the maximum tax rate for such city in the first fiscal year in which the transfer is effective shall be determined by multiplying the city’s maximum tax rate for the preceding fiscal year by the same factor established by the State Board of Equalization to determine the public utility roll supplied to the city for such preceding fiscal year."]
  -- CA:2266.1@RTC2266.1.1973358
  | .ca2266x1 =>
    ["In the event that a special district employs a system of ad volorem property taxation in which the district assessment roll is not based upon the full cash value of the assessed property, the provisions of Section 2266 shall not apply to such district, and this section shall provide an alternate procedure to the other provisions of this article for establishing the maximum property tax rate of such district.",
    "The maximum property tax rate which may be levied by, or on behalf of, a special district subject to the provisions of this section shall be a rate equivalent to the following:",
    "(1) The rate established for such special district pursuant to the provisions of Section 2263, plus",
    "(2) A rate obtained by multiplying the rate determined pursuant to subdivision (1) by the percentage change in the total assessed value of property within the district as shown on the current equalized secured assessment roll of the county, and the total assessed value of property within the district as shown on the equalized secured assessment roll of the county for the 1972–1973 fiscal year.",
    "As used in the section, “total assessed value” shall have the same meaning as in Section 2266."]
  -- CA:2271@RTC2271.1977309
  | .ca2271 =>
    ["A local agency may levy, or have levied on its behalf, a rate in addition to the maximum property tax rate established pursuant to this chapter (commencing with Section 2201) to pay costs mandated by the federal government or costs mandated by the courts or costs mandated by initiative enactment, which are not funded by federal or state government.",
    "The Controller may audit any rate imposed under this section and any data related to the establishment thereof. If the Controller determines that such rate exceeds a rate which would be necessary to meet the federally mandated, initiative-mandated or court-mandated costs, or if the Controller determines that such rate has been levied to pay any cost mandated by a court which has resulted from litigation entered into in order to avoid the property tax rate limits established by this chapter, or if the Controller determines that a local agency has erroneously concluded that it is subject to costs mandated by the courts or costs mandated by the federal government, he shall immediately notify the local agency of such determination, and the local agency shall reduce its property tax rate by an appropriate amount for the next succeeding fiscal year. In the event that a local agency fails to make such a reduction in its property tax rate, the Controller shall request the Attorney General to bring an action under Chapter 2 (commencing with Section 1084) of Title 1 of Part 3 of the Code of Civil Procedure to force a reduction in the rate."]
  -- CA:2271.1@RTC2271.1.1975486
  | .ca2271x1 =>
    ["An additional property tax heretofore or hereafter levied pursuant to the provisions of Section 2271 shall not be invalidated and may continue to be levied to meet recurring costs resulting from any program or activity undertaken or implemented by a local agency in order to comply with a mandate by the federal government, by initiative enactment or the courts, notwithstanding the reversal, repeal, stay, or invalidation of such mandate, if the reversal, repeal, stay, or invalidation of the mandate occurred or occurs after the local agency has made such additional levy to satisfy continuing contractual obligations entered into in order to undertake, implement or continue the mandated program or activity.",
    "The additional rate shall not continue to be levied if the reversal, repeal, stay, or invalidation of the mandate is upheld by a final court order."]
  -- CA:2273@RTC2273.1980120883
  | .ca2273 =>
    ["(a) A local agency may levy, or have levied on its behalf, a rate in addition to the maximum property tax rate established pursuant to this chapter (commencing with Section 2201) for the purpose of meeting the costs of written contractual obligations, leases and agreements, including determinations made pursuant to the Meyers-Milias-Brown Act (Chapter 10 (commencing with Section 3500) of Division 4 of Title 1 of the Government Code), which were entered into, or authorized by the governing body or by the voters of such agency, prior to January 1, 1973, if:",
    "(1) The local agency incurred no costs or budgeted no expenditures under the contractual obligation or agreement during the 1972–1973 fiscal year but will incur such costs in subsequent fiscal years, or",
    "(2) The local agency did incur costs pursuant to the contractual obligation or agreement in the 1972–1973 fiscal year, but in subsequent fiscal years such costs increase in an amount which exceeds either the growth rate in the local agency’s assessed value or its growth rate in population and cost of living as determined pursuant to Section 2212 and Sections 2227 or 2228.",
    "(b) The additional rate which may be levied to meet costs described in paragraph (1) of subdivision (a) shall be that rate in each fiscal year which produces the amount of revenue needed to meet the actual annual costs of the contract or obligation.",
    "(c) The additional rate which may be levied in each fiscal year to meet costs described in paragraph (2) of subdivision (a) shall be that rate which produces an amount of revenue equal to the difference between (i) the cost of the contract for the current year and (ii) the adjusted base year cost of the contract. Such adjusted base year cost shall be determined as follows: (i) for the 1973–1974 fiscal year, the actual cost of the contract in the 1972–1973 fiscal year shall be multiplied by either the percentage increase in population and the cost of living or the percentage increase in assessed value which is applicable to the local agency, whichever is greater. The product of such multiplication plus the actual cost of the contract during the 1972–1973 fiscal year shall be the adjusted base cost of the contract; (ii) for each subsequent fiscal year, the adjusted base year cost of the contract of the prior year shall be multiplied by either the percentage increase in the cost of living and population or the percentage increase in assessed value which is applicable to the local agency, whichever is greater. The product of such multiplication plus the adjusted base year cost of the contract in the prior fiscal year shall be the adjusted base cost of the contract in the current year. For the 1981–82 fiscal year, the assessed value for the 1980–81 fiscal year shall be multiplied by four prior to calculating the percentage increase in assessed value.",
    "(d) No local agency may levy an additional rate as provided in this section after the termination of the contractual obligation or agreement described in subdivision (a); provided that a local agency may continue to levy an additional rate equal to the rate levied for the entire last year of such a contract or agreement if (i) the local agency enters a new contractual obligation which provides for substantially similar kinds of services or goods as the terminated contract, and (ii) the new contractual obligation concerns personal services, consumable goods or personal property and does not in any manner involve real property as defined in Section 104.",
    "The additional property tax rate authorized by this section shall apply (i) to contractual obligations arising from the exercise of options and (ii) to contractual obligations arising from contingent promises. Except as specifically provided by this section, the additional property tax rate authorized by this section does not apply to contractual obligations incurred by mutual agreement of the contracting parties after January 1, 1973."]
  -- CA:2273.1@RTC2273.1.1973358
  | .ca2273x1 =>
    ["The provisions of Section 2273 shall apply to a contract or lease signed after January 1, 1973, if a local agency, in anticipation of such contract, shall have taken formal action prior to January 1, 1973, to implement one or more projects to be acquired or constructed pursuant to such contract.",
    "“Formal action to implement any one or more projects” means:",
    "(a) The incurring of a liability for a substantial portion of an architectural or engineering contract relating to the project; or",
    "(b) The acquisition of land or improvements for the project."]
  -- CA:2274@RTC2274.1974457
  | .ca2274 =>
    ["(a) In the event of an emergency which constitutes a danger to the public health, safety or welfare, or of a general disaster, which requires a local agency to incur additional costs which cannot be met under the maximum property tax rates provided by this chapter (commencing with Section 2201), a local agency may levy, or have levied on its behalf, an additional rate which will produce 1 percent of the amount produced by its maximum property tax rate. Such a rate shall be authorized by a two-thirds vote of the governing body and shall be levied for one year only.",
    "In the event that the property tax rate has been set when an additional rate is authorized pursuant to this subdivision, such additional rate may be levied in the next following fiscal year.",
    "(b) If the additional rate authorized by subdivision (a) is not sufficient to meet the costs incurred as a result of the emergency or general disaster, a local agency may, by resolution, request the Controller to authorize an additional amount of ad valorem property taxation in excess of that authorized pursuant to subdivision (a).",
    "The local agency shall, upon request of the Controller, provide the Controller with such facts and evidence as will enable him to authorize an additional amount pursuant to the provisions of this subdivision.",
    "Upon receipt of the resolution requesting the authorization of an additional amount, the Controller shall hold a public hearing within the jurisdiction of the local agency or as near thereto as is practicable. At the conclusion of the hearing he shall authorize an additional amount if he makes the following findings: (1) An emergency or general disaster does exist the costs of which cannot be met under the agency’s maximum property tax rate and under the additional tax rate provided in subdivision (a). (2) Such costs are the responsibility of the local agency and cannot be met from revenue sources other than the property tax. (3) Such costs are not within the immediate control of the local agency but are due rather to general economic, environmental, or social conditions, or any of them, or acts of God. Environmental conditions shall include orders of the State Water Resources Control Board or regional water quality control boards. (4) The emergency or general disaster endangers public health, safety or welfare.",
    "The additional amount authorized pursuant to this subdivision may be raised during a single fiscal year or, at the discretion of the local agency, a portion of such amount may be raised in each of several fiscal years.",
    "In any fiscal year a local agency may levy, or have levied on its behalf, a rate in addition to the maximum property tax rate established pursuant to this chapter which will be sufficient to produce the amount authorized pursuant to this subdivision, or the portion thereof which the local agency has determined will be raised in such fiscal year."]
  -- CA:2280@RTC2280.1976461
  | .ca2280 =>
    ["A special district may levy, or have levied on its behalf, a rate in addition to the maximum property tax rate established pursuant to this chapter in order to pay the extraordinary costs of purchasing electricity for use for street lighting which was in operating condition in the 1972–73 fiscal year. This section shall apply only to special districts that were in existence on January 1, 1976, and which have as their sole and exclusive purpose the provision of street lighting services. Such additional rate shall be determined in the following manner:",
    "(1) The special district shall determine the actual cost of electricity used for street lighting purposes during the 1972–73 fiscal year.",
    "(2) The special district shall then determine the property tax rate which, applied to such district’s assessed valuation in the 1972–73 fiscal year, would have produced an amount of revenue equivalent to the costs determined pursuant to subdivision (1).",
    "(3) Annually, the special district shall determine whether the property tax rate determined pursuant to subdivision (2) would be increased if such rate were adjusted as provided in Section 2266. If such property tax rate would be increased, it shall be adjusted in the manner provided in Section 2266.",
    "(4) The property tax rate determined pursuant to subdivision (2), as such rate may have been adjusted pursuant to subdivision (3), shall then be applied to the district’s assessed valuation for the current fiscal year. The resulting amount shall represent the cost of electricity for street lighting purposes which shall be funded, during the current fiscal year, out of such district’s maximum property tax rate.",
    "(5) The amount determined pursuant to subdivision (4) shall be subtracted from the actual cost to the district for the current fiscal year of electricity for street lighting which was in operating condition in the 1972–73 fiscal year. The amount resulting from such subtraction shall represent such district’s extraordinary cost of purchasing electricity for street lighting purposes and the special district may levy such additional property tax rate as may be necessary to produce an amount of revenue equivalent to such extraordinary costs. If the amount resulting from such subtraction is a negative amount, the special district shall reduce its property tax rate as may be necessary to produce an amount of revenue which, when deducted from the actual cost to the district for the current fiscal year of electricity for street lighting, will not result in a negative balance."]
  -- CA:2285@RTC2285.1977309
  | .ca2285 =>
    ["For the purposes of this article, the term “qualified voter of the local agency” means a voter who meets the specific qualifications, if any, set forth for voters of that local agency for other purposes. If no such specific qualifications exist, the term means a registered voter, as defined in the Elections Code, residing within the area within which the election will be held; if there are no registered voters within that area, the term means a landowner, in which case each landowner shall have one vote. If such landowner is a partnership, joint tenancy or tenancy in common, the vote to which such landowner is entitled may be cast by any of the partners, joint tenants or tenants in common; provided that only one such vote shall be cast on behalf of the landowner. If such landowner is a corporation, the vote to which such corporation is entitled may be cast by any officer of such corporation who is empowered to act on behalf of the corporation.",
    "As used in this section “landowner” means any person or corporation shown on the last equalized assessment roll as the owner of land; provided that where such person or corporation is no longer the owner, the term shall mean any person or corporation entitled to be shown as the owner on the next assessment roll."]
  -- CA:2286@RTC2286.19771136
  | .ca2286 =>
    ["(a) No local agency formed after the effective date of this chapter shall levy, or have levied on its behalf, any property tax rate, except an additional property tax rate authorized pursuant to Article 5 (commencing with Section 2270) of this chapter, unless a maximum property tax rate has been approved for such agency. If an election is held on the formation of a local agency, the maximum property tax rate for such agency shall be included in describing the local agency on the ballot in the formation question.",
    "(b) In the event that a local agency which was in existence on the effective date of this chapter desires to change its maximum property tax rate, the governing body of such agency shall call a special election, pursuant to the provisions of this article, to approve a new maximum property tax rate for the agency.",
    "(c) No maximum property tax rate described in subdivision (a) or (b) shall be approved except by a majority vote of the qualified voters of that local agency voting on the issue.",
    "(d) Subdivisions (a), (b) and (c) of this section shall not apply to an improvement district formed prior to, or after, the effective date of this chapter for the purpose of levying an ad valorem tax as defined in Section 2202 of the Revenue and Taxation Code for the purpose of apportioning the costs of facilities and services made available by a local agency, so long as the total property tax rate within such improvement district does not exceed the maximum rate which could be levied upon the property therein by a local agency without regard to the existence of such improvement district.",
    "(e) Subdivisions (a), (b) and (c) shall not apply to an improvement district formed for the purpose of issuing bonds if the issuance of such bonds has been approved by the electorate of such improvement district."]
  -- CA:2280.01@RTC2280.01.1979516
  | .ca2280x01 =>
    ["(a) A local agency may levy, or have levied on its behalf, a rate in addition to the maximum property tax rate established pursuant to this chapter for purposes authorized by this section.",
    "(b) In the event that a local agency desires to levy a property tax rate for a specified purpose, it shall submit a proposal to levy such a tax to the qualified voters thereof for approval. The proposal shall specify the maximum rate to be levied.",
    "(c) An election held pursuant to this section shall be called, held and conducted in the same manner as required by Article 6 (commencing with Section 2285).",
    "(d) In the event that the qualified voters of a local agency approve an additional property tax rate as provided in this section, such tax rate may be levied for the purpose specified in the ballot proposition.",
    "(e) Once the purpose for which the additional property tax rate was authorized has been accomplished, the additional rate shall terminate.",
    "(f) The proposal may specify a date on which the special property tax rate shall terminate."]
  -- CA:2287.5@RTC2287.5.197845
  | .ca2287x5 =>
    ["Whenever a local agency is formed without an election, there may be submitted to the agency declaring the formation, at the time of formation or within 30 days thereafter, consents to maximum property tax rate from all of the qualified voters of the local agency and, upon receipt of all consents, the maximum tax rate shall be declared approved by the agency declaring formation.",
    "All consents to maximum tax rate shall be on forms provided by the agency declaring formation and shall contain substantially the language that would appear on the ballot if a maximum property tax rate election were to be held. Each consent shall show the name and address of the qualified voter, whose signature must be notarized. All consents shall be for the same maximum property tax rate. The county clerk shall verify the signatures on all consents and that the consents constitute all of the qualified voters in the local agency prior to a declaration of approval of the maximum property tax rate."]
  -- CA:2288@RTC2288.2007508122
  | .ca2288 =>
    ["A maximum property tax rate election held by a local agency formed under a law that does not provide a procedure for elections shall be conducted by the county elections official, as follows:",
    "(a) The election shall be held not less than 74 days nor more than 120 days following the call of the election by the governing body of the local agency. The call of the election shall specify whether the election shall be by mailed ballots or not.",
    "(b) Not less than 15 days nor more than 30 days before the election, the county elections official shall compile the index of voters eligible to vote in the election as of the 30th day preceding the election, establish the election board, precinct boards, and precincts, as needed, and mail out the ballots or sample ballots.",
    "(c) Except as provided herein, an election subject to this section shall be called, conducted, and canvassed as provided in the Elections Code for the calling, conducting, and canvassing of general elections.",
    "(d) The local agency shall reimburse the county in full for the services performed by the county clerk upon presentation of a bill to the local agency.",
    "(e) If the governing body of a local agency authorizes the use of mailed ballots pursuant to Section 2287, the procedure to be used in mailing and canvassing the ballots shall be the procedure prescribed in Chapter 1 (commencing with Section 3000) of Division 3 and in Chapter 1 (commencing with Section 15000) of Division 15 of the Elections Code for the mailing and canvassing of vote by mail ballots. However, a ballot shall be mailed to each qualified voter and an application for a ballot shall not be required."]
  -- CA:2307@RTC2307.1973358
  | .ca2307 =>
    ["The local agency which transfers a program or service shall reduce its maximum property tax rate as provided in this section. Such reduction shall be effective beginning with the fiscal year after the transfer has occurred.",
    "(a) The local agency shall determine the actual cost of providing the transferred program or service during the last full fiscal year in which such function or service was provided.",
    "(b) The local agency shall determine the amount of the costs determined pursuant to subdivision (a) which are attributable to expenses for general administration and capital outlay and which cannot be transferred to the agency assuming the responsibility for providing the program or service; provided that such amount shall not exceed 10 percent of the amount determined pursuant to subdivision (a).",
    "(c) The local agency shall subtract the amount determined pursuant to subdivision (b) from the amount determined pursuant to subdivision (a).",
    "(d) The local agency shall determine the property tax rate which would have been required to produce the amount determined pursuant to subdivision (c) during the last full fiscal year in which the transferred program or service was provided and shall reduce its maximum property tax rate thereby."]
  -- CA:2308@RTC2308.1977309
  | .ca2308 =>
    ["The maximum property tax rate for a local agency assuming the responsibility for providing a program or service and for levying a tax to pay the cost thereof, as a result of a functional consolidation, shall be the maximum property tax rate for such agency established prior to the functional consolidation plus such additional rate as may be necessary to pay the actual costs of providing such program or service.",
    "The Controller may audit any rate imposed under this section and if he determines that the rate exceeds a rate which would be necessary to pay the actual costs incurred as a result of functional consolidation, he shall immediately notify the local agency of such determination and the local agency shall reduce its property tax rate by an appropriate amount for the next succeeding fiscal year. In the event that a local agency fails to make such a reduction in its property tax rate, the Controller shall request the Attorney General to bring an action under Chapter 2 (commencing with Section 1084) of Title 1 of Part 3 of the Code of Civil Procedure to force a reduction in the rate."]
  -- CA:1603@RTC1603.20071951
  | .ca1603 =>
    ["(a) A reduction in an assessment on the local roll shall not be made unless the party affected or his or her agent makes and files with the county board a verified, written application showing the facts claimed to require the reduction and the applicant’s opinion of the full value of the property. The form for the application shall be prescribed by the State Board of Equalization.",
    "(b) (1) The application shall be filed within the time period from July 2 to September 15, inclusive. An application that is mailed and postmarked September 15 or earlier within that period shall be deemed to have been filed within the time period beginning July 2 and continuing through and including September 15.",
    "(2) Notwithstanding paragraph (1), if the taxpayer does not receive the notice of assessment described in Section 619 at least 15 calendar days prior to the deadline to file the application described in this subdivision, the party affected, or his or her agent, may file an application within 60 days of receipt of the notice of assessment or within 60 days of the mailing of the tax bill, whichever is earlier, along with an affidavit declaring under penalty of perjury that the notice was not timely received.",
    "(3) Notwithstanding paragraph (1), the last day of the filing period shall be extended to November 30 in the case of an assessee or party affected with respect to all property located in a county where the county assessor does not provide, by August 1, a notice, as described in Section 619, to all assessees of real property on the local secured roll of the assessed value of their real property as it shall appear or does appear on the completed local roll, including the annual increases in assessed value caused solely by increases in the valuation of property that reflect the inflation rate, not to exceed 2 percent, pursuant to the authority of subdivision (b) of Section 2 of Article XIIIA of the California Constitution.",
    "(A) The county assessor shall notify the clerk of the county board of equalization and the county tax collector by April 1 of each year as to whether the notice specified in this paragraph will be provided by August 1.",
    "(B) The clerk shall certify the last day of the filing period and shall immediately notify the State Board of Equalization as to whether the last day of the filing period for the county will be September 15 or November 30.",
    "(C) The State Board of Equalization shall maintain a statewide listing of the time period to file an application in each county.",
    "(D) The provisions of Section 621 may not be substituted as a means of providing the notice specified in this paragraph.",
    "(4) If a final filing date specified in this subdivision falls on Saturday, Sunday, or a legal holiday, an application that is mailed and postmarked on the next business day shall be deemed to have been filed within the requisite time period specified in this subdivision. If on any final filing date specified in this subdivision, the county’s offices are closed for business prior to 5 p.m. or for that entire day, that day shall be considered a legal holiday for purposes of this section.",
    "(c) The application may be filed within 12 months following the month in which the assessee is notified of the assessment, if the party affected or his or her agent and the assessor stipulate that there is an error in the assessment as the result of the exercise of the assessor’s judgment in determining the full cash value of the property and a written stipulation as to the full cash value and assessed value is filed in accordance with Section 1607.",
    "(d) Upon the recommendation of the assessor and the clerk of the county board of equalization, the board of supervisors may adopt a resolution providing that an application may be filed within 60 days of the mailing of the notice of the assessor’s response to a request for reassessment pursuant to paragraph (2) of subdivision (a) of Section 51, if all of the following conditions are met:",
    "(1) The request for reassessment was submitted in writing to the assessor in the form prescribed by the State Board of Equalization and includes all information that is prescribed by the State Board of Equalization.",
    "(2) The request for reassessment was made on or before the immediately preceding March 15.",
    "(3) The assessor’s response to the request for reassessment was mailed on or after September 1 of the calendar year in which the request for reassessment was made.",
    "(4) The assessor did not reduce the assessment in question in the full amount as requested.",
    "(5) The application for changed assessment is filed on or before December 31 of the year in which the request for reassessment was filed.",
    "(6) The application for reduction in assessment is accompanied by a copy of the assessor’s response to the request for reassessment.",
    "(e) In the form provided for making an application pursuant to this section, there shall be a notice that written findings of facts of the local equalization hearing will be available upon written request at the requester’s expense and, if not so requested, the right to those written findings is waived. The form shall provide appropriate space for the applicant to request written findings of facts as provided by Section 1611.5.",
    "(f) The form provided for making an application pursuant to this section shall contain the following language in the signature block:",
    "I certify (or declare) under penalty of perjury under the laws of the State of California that the foregoing and all information hereon, including any accompanying statements or documents, is true, correct, and complete to the best of my knowledge and belief and that I am (1) the owner of the property or the person affected (i.e., a person having a direct economic interest in the payment of the taxes on that property—“The Applicant,” (2) an agent authorized by the applicant under Item 2 of this application, or (3) an attorney licensed to practice law in the State of California, State Bar No. ____, who has been retained by the applicant and has been authorized by that person to file this application.",
    "(g) The clerk of a county board of equalization may accept an electronically filed application for changed assessment containing an electronic signature if all of the following criteria are met:",
    "(1) The application complies with all other requirements for filing the application.",
    "(2) The electronic signature is accompanied by the certification described in subdivision (f).",
    "(3) The electronic signature is authenticated in a manner that is approved by the county board of supervisors, which manner may include, but is not limited to, the use of personal identification numbers the clerk has assigned to applicants."]
  -- CA:1603.5@RTC1603.5.19963883
  | .ca1603x5 =>
    ["(a) In the event a duplicate application for reduction in assessment is filed with the county board, the clerk may accept only the first application for reduction filed by or on behalf of the taxpayer, and may reject any duplicate application for reduction.",
    "(b) For purposes of this section, “duplicate application for reduction” means an application for reduction filed by an applicant, or by his or her agent or attorney on his or her behalf, subsequent to an application for reduction previously filed by or on behalf of the same applicant, that seeks the same relief with respect to the same property for the same year in issue. A subsequent application for reduction that seeks to amend a previously filed application for reduction shall not be considered a duplicate application for reduction for purposes of this section."]
  -- CA:1604@RTC1604.20217731
  | .ca1604 =>
    ["(a) (1) In counties of the first class, annually, on the fourth Monday in September, the county board shall meet to equalize the assessment of property on the local roll. It shall continue to meet for that purpose, from time to time, until the business of equalization is disposed of.",
    "(2) In all other counties, annually, on the third Monday in July, the county board shall meet to equalize the assessment of property on the local roll. It shall continue to meet for that purpose, from time to time, until the business of equalization is disposed of.",
    "(b) (1) An application for a reduction in an assessment filed pursuant to Section 1603 shall also constitute a sufficient claim for refund, if the applicant states in the application that the application is also intended to constitute a claim for refund pursuant to the provisions of Section 5097.",
    "(2) The county board shall have no power to receive or hear any application for a reduction in an escaped assessment made pursuant to Section 531.1 nor a penal assessment levied in respect thereto, nor to reduce those assessments.",
    "(c) If the county board fails to hear evidence and fails to make a final determination on the application for reduction in assessment of property within two years of the timely filing of the application, the applicant’s opinion of value as reflected on the application for reduction in assessment shall be the value upon which taxes are to be levied for the tax year or tax years covered by the application, unless either of the following occurs:",
    "(1) The applicant and the county board mutually agree in writing, or on the record, to an extension of time for the hearing.",
    "(2) The application for reduction is consolidated for hearing with another application by the same applicant with respect to which an extension of time for the hearing has been granted pursuant to paragraph (1). In no case shall the application be consolidated without the applicant’s written agreement after the two-year time period has passed or after an extension of the two-year time period previously agreed to by the applicant has expired.",
    "The reduction in assessment reflecting the applicant’s opinion of value shall not be made, however, until two years after the close of the filing period during which the timely application was filed. Further, this subdivision shall not apply to applications for reductions in assessments of property where the applicant has failed to provide full and complete information as required by law or where litigation is pending directly relating to the issues involved in the application.",
    "(d) (1) When the applicant’s opinion of value, as stated on the application, has been placed on the assessment roll pursuant to subdivision (c), and the application requested a reduction in the base year value of an assessment, the applicant’s opinion of value shall remain on the roll until the county board makes a final determination on the application. The value so determined by the county board, plus appropriate adjustments for the inflation factor, shall be entered on the assessment roll for the fiscal year in which the value is determined. No increased or escape taxes other than those required by a purchase, change in ownership, or new construction, or resulting from application of the inflation factor to the applicant’s opinion of value shall be levied for the tax years during which the county board failed to act.",
    "(2) When the applicant’s opinion of value has been placed on the assessment roll pursuant to subdivision (c) for any application other than an application requesting a reduction in base year value, the applicant’s opinion of value shall be enrolled on the assessment roll for the tax year or tax years covered by that application.",
    "(e) The county board shall notify the applicant in writing of any decision by that board not to hold a hearing on the applicant’s application for reduction in assessment within the two-year period specified in subdivision (c) or, if applicable, within the period as modified by subdivision (f). This notice shall also inform the applicant that the applicant’s opinion of value as reflected on the application for reduction in assessment shall, as a result of the county board’s failure to hold a hearing within the prescribed time period, be the value upon which taxes are to be levied in the absence of the application of either paragraph (1) or (2) of subdivision (c).",
    "(f) (1) Notwithstanding subdivision (c) or any other law, the two-year deadline by which a county board is required under subdivision (c) to render a final determination on a qualified application shall be extended until December 31, 2021. This extension of the two-year deadline shall apply retroactively to all qualified applications that have a two-year deadline under subdivision (c) occurring during the period beginning on March 4, 2020, through December 31, 2021, inclusive.",
    "(2) For purposes of this subdivision, “qualified application” means a pending application for reduction in assessment of property as described in subdivision (c) that is timely filed with the county board and has a two-year deadline under subdivision (c) occurring during the period beginning on March 4, 2020, through December 31, 2021, inclusive."]
  -- CA:1605@RTC1605.20017445
  | .ca1605 =>
    ["(a) An assessment made outside of the regular assessment period is not effective for any purpose, including its review, equalization and adjustment by the county board, until the assessee has been notified thereof personally or by United States mail at the assessee’s address as contained in the official records of the county assessor. For purposes of this subdivision, for counties in which the board of supervisors has adopted the provisions of subdivision (c) and the County of Los Angeles, receipt by the assessee of a tax bill based on that assessment shall suffice as the notice.",
    "(b) Upon application for reduction in assessment pursuant to subdivision (a) of Section 1603, the assessment shall be subject to review, equalization, and adjustment by the county board. In the case of an assessment made pursuant to Article 2 (commencing with Section 75.10) of Chapter 3.5 of Part 0.5, or Article 3 (commencing with Section 501) of Chapter 3 of Part 2 that is made outside the regular assessment period as defined in subdivision (f), or an assessment made pursuant to Article 4 (commencing with Section 531) of Chapter 3 of Part 2, the application shall be filed with the clerk in accordance with the applicable of the following:",
    "(1) In a county other than the County of Los Angeles or a county in which the board of supervisors has adopted a resolution in accordance with subdivision (c), no later than 60 days after the date of mailing printed on the notice of assessment, or the postmark therefor, whichever is later. If the taxpayer does not receive the notice of assessment described in Section 75.31 or 534 at least 15 calendar days prior to the deadline established in the foregoing sentence, the party affected, or his or her agent, may file the application within 60 days of the date of mailing printed on the tax bill or the postmark therefor, whichever is later, along with an affidavit declaring under penalty of perjury that the notice of assessment was not timely received.",
    "(2) In the County of Los Angeles or any county in which the board of supervisors has adopted a resolution in accordance with subdivision (c), an application subject to this subdivision shall be filed within the period specified in that subdivision.",
    "(c) The board of supervisors of any county may by resolution require that the application for reduction pursuant to subdivision (a) of Section 1603 be filed with the clerk no later than 60 days after the date of mailing printed on the tax bill or the postmark therefor, whichever is later.",
    "(d) In counties where assessment appeals boards have not been created and are not in existence, at any regular meeting, the board of supervisors, on the request of the assessor or any taxpayer, shall sit as the county board to equalize any assessments made by the assessor outside the regular assessment period for those assessments. Notwithstanding any other provision of law to the contrary, in any county in which assessment appeals boards have been created and are in existence, the time for equalization of assessments made outside the regular assessment period for those assessments, including assessments made pursuant to Sections 501, 503, 504, 531, and 531.5, shall be prescribed by rules adopted by the board of supervisors.",
    "(e) If an audit of the books and records of any profession, trade, or business pursuant to Section 469 discloses property subject to an escaped assessment for any year, then the original assessment of all property of the assessee at the location of the profession, trade, or business for that year shall be subject to review, equalization and adjustment by the county board of equalization or assessment appeals board pursuant to this chapter, except in those instances when that property had previously been equalized for the year in question by the county board of equalization or assessment appeals board. The application shall be filed with the clerk no later than 60 days after the date on which the assessee was notified. Receipt by the assessee of a tax bill based upon that assessment shall suffice as that notice.",
    "(f) For purposes of subdivision (a), “regular assessment period” means January 1 to and including July 1 of the calendar year in which the assessment, other than escape assessments, should have been enrolled if it had been timely made."]
  -- CA:1605.5@RTC1605.5.19933875
  | .ca1605x5 =>
    ["(a) (1) The county board shall hear applications for a reduction in an assessment in cases in which the issue is whether or not property has been subject to a change in ownership, as defined in Chapter 2 (commencing with Section 60) of Part 0.5, or has been newly constructed, as defined in Chapter 3 (commencing with Section 70) of Part 0.5.",
    "(2) In any county that has established an assessment appeals board, the board of supervisors may, by ordinance, provide that it shall act as the county board of equalization for the purpose of hearing applications pursuant to this subdivision.",
    "(3) This subdivision shall not be construed to alter, modify, or eliminate the right of an applicant under existing law to have a trial de novo in superior court with regard to the legal issue of whether or not that property has undergone a change in ownership or has been newly constructed so as to require reassessment.",
    "(b) The county board shall hear and decide issues with respect to penalties assessed under Section 463, 482, or 504 where those issues arise in connection with an application timely filed under Section 1603 or 1605. The county board shall hear and decide penalty issues under this subdivision regardless of whether the taxpayer has filed an application for reduction disputing only penalty amounts or, during the appeal process, all nonpenalty issues are resolved."]
  -- CA:1606@RTC1606.20014077
  | .ca1606 =>
    ["(a) (1) Any applicant for a change of an assessment on the local roll or the assessor, in those cases where the assessed value of the property involved, as shown on the current assessment roll, exceeds one hundred thousand dollars ($100,000) without regard to any exemptions, may initiate an exchange of information with the other party by submitting the following data to the other party and the clerk in writing:",
    "(A) Information stating the basis of the party’s opinion of value.",
    "(B) When the opinion of value is to be supported with evidence of comparable sales, information identifying the properties with sufficient certainty such as by assessor parcel number, street address or legal description of the property, the approximate date of sale, the applicable zoning, the price paid, and the terms of the sale, if known.",
    "(C) When the opinion of value is to be supported with evidence based on an income study, information relating to income, expenses and the capitalization method.",
    "(D) When the opinion of value is to be supported with evidence of replacement costs, information relating to date of construction, type of construction, replacement cost of construction, obsolescence, allowance for extraordinary use of machinery and equipment, and depreciation allowances.",
    "(2) To initiate an exchange of information, the initiating party shall submit the data required by paragraph (1) at least 30 days before the commencement of the hearing on the application. For purposes of determining the date upon which the exchange was deemed initiated, the date of postmark as affixed by the United States Postal Service, or the date certified by a bona fide private courier service on the envelope or package containing the information shall control.",
    "(b) (1) Notwithstanding any limitation on assessed value contained in subdivision (a), if the initiating party has submitted the data required by subdivision (a) within the specified time, the other party shall submit to the initiating party and the clerk the following data:",
    "(A) Information stating the basis of the other party’s opinion of value.",
    "(B) When the opinion of value is to be supported with evidence of comparable sales, information identifying the properties with sufficient certainty such as by assessor parcel number, street address or legal description of the property, the approximate date of sale, the applicable zoning, the price paid, and the terms of the sale, if known.",
    "(C) When the opinion of value is to be supported with evidence based on an income study, information relating to income, expenses and the capitalization method.",
    "(D) When the opinion of value is to be supported with evidence of replacement cost, information relating to date of construction, type of construction, replacement cost of construction, obsolescence, allowance for extraordinary use of machinery and equipment, and depreciation allowance.",
    "(2) The other party shall submit the data required by this subdivision at least 15 days prior to the hearing. For purposes of determining the date upon which the other party responded to the exchange, the date of postmark as affixed by the United States Postal Service, or the date certified by a bona fide private courier service on the envelope or package containing the information shall control.",
    "(c) (1) The person assigning a hearing date shall provide adequate notice to the parties of the date, so that the exchange of information permitted by this section can be made without requiring a continuance of the hearing.",
    "(2) The initiating party and the other party shall use adequate methods of submission to ensure to the best of their ability that the exchange of information process is completed at least 10 days prior to the hearing.",
    "(d) Whenever information has been exchanged pursuant to this section the parties may not introduce evidence on matters not so exchanged unless the other party consents to the introduction. However, at the hearing, each party may introduce new material relating to the information received from the other party. If a party introduces new material at the hearing, the other party, upon his or her request, shall be granted a continuance for a reasonable period of time.",
    "(e) Nothing in this section may be construed as an intent of the Legislature to change, alter or modify generally acceptable methods of using the sales approach, income approach, or replacement cost approach to determine full cash value."]
  -- CA:1609.4@RTC1609.4.1974180
  | .ca1609x4 =>
    ["On the hearing of the application, the county board may subpoena witnesses and books, records, maps, and documents and take evidence in relation to the inquiry. The assessor may introduce new evidence of full cash value of a parcel of property at the hearing and may also introduce information obtained pursuant to Section 441. If the assessor proposes to introduce evidence to support a higher assessed value than he placed on the roll, he shall, at least 10 days prior to the hearing, inform the applicant of the higher assessed value and the evidence proposed to be introduced and he may thereafter introduce such evidence at the hearing.",
    "No subpoena to take depositions shall be issued nor shall depositions be considered for any purpose by the county board or the assessment appeals board."]
  -- CA:1601@RTC1601.1974180
  | .ca1601 =>
    ["(a) For purposes of this article, “county board” shall mean a county board of supervisors meeting as a county board of equalization or an assessment appeals board.",
    "(b) In counties of the first class, the clerk shall give notice of the time the county board will meet to equalize assessments by publication in a newspaper.",
    "(c) In all other counties, immediately upon delivery of the roll to the auditor, the clerk shall give notice of the period during which assessment protests will be accepted, the place where they may be filed, and the time the county board will meet to equalize assessments by publication in a newspaper, if any is printed in the county, or, if none, as directed by the board of supervisors."]
  -- CA:1610.8@RTC1610.8.20036049
  | .ca1610x8 =>
    ["After giving notice as prescribed by its rules, the county board shall equalize the assessment of property on the local roll by determining the full value of an individual property, by assessing any taxable property that has escaped assessment, correcting the amount, number, quantity, or description of property on the local roll, canceling improper assessments, and by reducing or increasing an individual assessment, as provided in this section. The full value of an individual property shall be determined without limitation by reason of the applicant’s opinion of value stated in the application for reduction in assessment pursuant to subdivision (a) of Section 1603.",
    "The applicant for a reduction in an assessment on the local roll shall establish the full value of the property by independent evidence. The records of the assessor may be used as part of such evidence.",
    "The county board shall make a determination of the full value of each parcel for which an application for equalization is made."]
  -- CA:1611.5@RTC1611.5.198561732
  | .ca1611x5 =>
    ["Written findings of fact of the county board shall be made if requested in writing by a party up to or at the commencement of the hearing, and if payment of any fee or deposit which may be required to cover the expense of preparing the findings is made by the party prior to the conclusion of the hearing. However, the party requesting findings may abandon the request and waive findings at the conclusion of the hearing. If the requesting party abandons his or her request at this time, his or her fee or deposit shall be returned if no findings have yet been prepared. If the request is abandoned, the other party may orally or in writing renew the request upon payment of the required fee or deposit, and becomes responsible for any costs for the preparation of findings. A reasonable fee may be imposed by the county to cover the expense of preparing findings and conclusions. The written findings of fact shall fairly disclose the board’s determination of all material points raised by the party in his or her petition and at the hearing, including a statement of the method or methods of valuation used in appraising the property.",
    "At the hearing the final determinations by the board shall be supported by the weight of the evidence and, with regard to questions of value, its determinations shall be made without limitation by reason of the applicant’s opinion of value stated in the application for reduction in assessment pursuant to subdivision (a) of Section 1603.",
    "If written findings of fact have been requested, the board shall transmit those findings to the requesting party accompanied by a notice that any request for a transcript of the proceedings must be made within 60 days following the date of the final determination of the board."]
  -- CA:1614@RTC1614.20031994
  | .ca1614 =>
    ["(a) The clerk of the county board shall keep an accurate record of all changes to the roll and all orders made by the county board. No later than the second Monday of each month the clerk shall deliver the statement of all changes to the roll made by the county board during the preceding calendar month to the auditor.",
    "(b) This section does not prohibit the clerk from transmitting to the auditor changes to the roll more frequently than once per month.",
    "(c) This section shall not be construed to require the clerk to deliver the statement described in subdivision (a) for a month in which the county board has made no changes to the roll."]
  -- CA:1616@RTC1616.202026423
  | .ca1616 =>
    ["(a) Nothing in this chapter or in any other law shall be construed to prohibit a county board from conducting hearings remotely. Remotely conducted hearings include, but are not limited to, the use of video, audio, and telephonic means for remote appearances; the electronic exchange and authentication of documentary evidence; e-filing and e-service; the use of remote interpreting; and the use of remote reporting and electronic recording to make the official record of an action or proceeding.",
    "(b) If a county board conducts a hearing remotely, it shall ensure compliance with the provisions of this chapter and any rules and procedures adopted by the county board of supervisors pursuant to Section 16 of Article XIII of the California Constitution."]
  -- CA:1630@RTC1630.1966147
  | .ca1630 =>
    ["(a) Any real property owner the use of whose land is subject to an enforceable restriction placed upon it by a local agency may apply to the governing body of the local agency for a written statement declaring the present intention of the governing body to refrain from removing or modifying any such restriction in the predictable future.",
    "(b) The written statement of intention may be granted or denied by the governing body at its discretion. A reasonable fee not to exceed ten dollars ($10) may be charged for each such statement.",
    "(c) The written statement may be presented to the county board of equalization as evidence that a restriction on the use of the taxpayer’s land exists and that such restriction should be considered in assessing the value of the land.",
    "(d) The written statement shall constitute a rebuttable presumption that the governing body does not intend to remove or modify the restriction in the predictable future."]
  -- CA:1752.4@RTC1752.4.202026424
  | .ca1752x4 =>
    ["(a) Nothing in this chapter or in any other law shall be construed to prohibit a multijurisdictional assessment appeals board from conducting hearings remotely. Remotely conducted hearings include, but are not limited to, the use of video, audio, and telephonic means for remote appearances; the electronic exchange and authentication of documentary evidence; e-filing and e-service; the use of remote interpreting; and the use of remote reporting and electronic recording to make the official record of an action or proceeding.",
    "(b) If a board conducts a hearing remotely, it shall ensure compliance with the provisions of this chapter and any rules and procedures adopted by the county board of supervisors pursuant to Section 16 of Article XIII of the California Constitution."]
end TaxLaw.StateProcedureJudicialParcelRefundsLaw
