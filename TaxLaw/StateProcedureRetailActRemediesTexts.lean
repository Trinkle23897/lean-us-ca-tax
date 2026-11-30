import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.StateProcedureRetailActRemediesLaw
open Lean

inductive Code where
  | ca7056x6
  | ca7094
  | ca7094x1
  | ca7096
  | ca7099
  | ca7099x1
  | ca6593x5
  | ca6596
  | ca6597
  | ca7060
  | ca6814
  | ca6829
  | ca6829x5
  | ca6832
  | ca6833
  | ca6834
  | ca6902x4
  | ca6964
  | ca6933
  | ca6902x2
  | ca6903
  | ca6909
  | ca6961
  | ca7153x6
  | ca7155
  | ca6902x8
  | ca6902x10
  | ca6902x7
  | ca6902x9
  | ca6902x5
  | ca7102
  | ca7102x1
  | ca7103
  | ca7104
  | ca7104x2
  | ca7104x3
  | ca7104x4
  | ca7105x1
  | ca7105
  | ca7106
  | ca2801
  | ca2802
  | ca4131
  | ca4132
  | ca2821
  | ca4151
  | ca2823
  | ca4153
  | ca2811
  | ca2825
  | ca2826
  | ca4141
  | ca4154
  | ca4155
  | ca4156
  | ca4157
  | ca4102
  | ca4103
  | ca3704x7
  | ca4112
  | ca4114
  | ca4115
  | ca4143
  | ca4186
  | ca4216
  | ca4217
  | ca4218
  | ca4220
  | ca4221
  | ca4225
  | ca4222x5
  | ca2781x5
  | ca2852
  | ca2855
  | ca4377
  | ca4104
  | ca4105x2
  | ca4106
  | ca4109
  | ca4109x5
  | ca4108
  | ca4108x5
  | ca3691
  | ca3691x1
  | ca3691x2
  | ca3692x4
  | ca3772x5
  | ca3351
  | ca3352
  | ca3371
  | ca3372
  | ca3361
  | ca3362
  | ca3363
  | ca3373
  | ca3381
  | ca3382
  | ca3385
  | ca3702
  | ca3365
  | ca3701
  | ca3704
  | ca3799
  | ca3375
  | ca3376
  | ca3452
  | ca3456
  | ca3441
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .ca7056x6 => "7056.6"
  | .ca7094 => "7094"
  | .ca7094x1 => "7094.1"
  | .ca7096 => "7096"
  | .ca7099 => "7099"
  | .ca7099x1 => "7099.1"
  | .ca6593x5 => "6593.5"
  | .ca6596 => "6596"
  | .ca6597 => "6597"
  | .ca7060 => "7060"
  | .ca6814 => "6814"
  | .ca6829 => "6829"
  | .ca6829x5 => "6829.5"
  | .ca6832 => "6832"
  | .ca6833 => "6833"
  | .ca6834 => "6834"
  | .ca6902x4 => "6902.4"
  | .ca6964 => "6964"
  | .ca6933 => "6933"
  | .ca6902x2 => "6902.2"
  | .ca6903 => "6903"
  | .ca6909 => "6909"
  | .ca6961 => "6961"
  | .ca7153x6 => "7153.6"
  | .ca7155 => "7155"
  | .ca6902x8 => "6902.8"
  | .ca6902x10 => "6902.10"
  | .ca6902x7 => "6902.7"
  | .ca6902x9 => "6902.9"
  | .ca6902x5 => "6902.5"
  | .ca7102 => "7102"
  | .ca7102x1 => "7102.1"
  | .ca7103 => "7103"
  | .ca7104 => "7104"
  | .ca7104x2 => "7104.2"
  | .ca7104x3 => "7104.3"
  | .ca7104x4 => "7104.4"
  | .ca7105x1 => "7105.1"
  | .ca7105 => "7105"
  | .ca7106 => "7106"
  | .ca2801 => "2801"
  | .ca2802 => "2802"
  | .ca4131 => "4131"
  | .ca4132 => "4132"
  | .ca2821 => "2821"
  | .ca4151 => "4151"
  | .ca2823 => "2823"
  | .ca4153 => "4153"
  | .ca2811 => "2811"
  | .ca2825 => "2825"
  | .ca2826 => "2826"
  | .ca4141 => "4141"
  | .ca4154 => "4154"
  | .ca4155 => "4155"
  | .ca4156 => "4156"
  | .ca4157 => "4157"
  | .ca4102 => "4102"
  | .ca4103 => "4103"
  | .ca3704x7 => "3704.7"
  | .ca4112 => "4112"
  | .ca4114 => "4114"
  | .ca4115 => "4115"
  | .ca4143 => "4143"
  | .ca4186 => "4186"
  | .ca4216 => "4216"
  | .ca4217 => "4217"
  | .ca4218 => "4218"
  | .ca4220 => "4220"
  | .ca4221 => "4221"
  | .ca4225 => "4225"
  | .ca4222x5 => "4222.5"
  | .ca2781x5 => "2781.5"
  | .ca2852 => "2852"
  | .ca2855 => "2855"
  | .ca4377 => "4377"
  | .ca4104 => "4104"
  | .ca4105x2 => "4105.2"
  | .ca4106 => "4106"
  | .ca4109 => "4109"
  | .ca4109x5 => "4109.5"
  | .ca4108 => "4108"
  | .ca4108x5 => "4108.5"
  | .ca3691 => "3691"
  | .ca3691x1 => "3691.1"
  | .ca3691x2 => "3691.2"
  | .ca3692x4 => "3692.4"
  | .ca3772x5 => "3772.5"
  | .ca3351 => "3351"
  | .ca3352 => "3352"
  | .ca3371 => "3371"
  | .ca3372 => "3372"
  | .ca3361 => "3361"
  | .ca3362 => "3362"
  | .ca3363 => "3363"
  | .ca3373 => "3373"
  | .ca3381 => "3381"
  | .ca3382 => "3382"
  | .ca3385 => "3385"
  | .ca3702 => "3702"
  | .ca3365 => "3365"
  | .ca3701 => "3701"
  | .ca3704 => "3704"
  | .ca3799 => "3799"
  | .ca3375 => "3375"
  | .ca3376 => "3376"
  | .ca3452 => "3452"
  | .ca3456 => "3456"
  | .ca3441 => "3441"

def Code.words : Code → List String
  -- CA:7056.6@RTC7056.6.200010525
  | .ca7056x6 =>
    ["(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 5 (commencing with Section 6451), or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined not more than one thousand dollars ($1,000) or imprisoned no more than one year, or both, together with the costs of prosecution:",
    "(1) Discloses any information furnished to him or her for, or in connection with, the preparation of the return.",
    "(2) Uses that information for any purpose other than to prepare, or assist in preparing, the return.",
    "(b) Subdivision (a) shall not apply to disclosure of information if that disclosure is made pursuant to the person’s consent or pursuant to a subpoena, court order, or other compulsory legal process."]
  -- CA:7094@RTC7094.20181811
  | .ca7094 =>
    ["(a) The California Department of Tax and Fee Administration shall release any levy or notice to withhold issued pursuant to this part on any property in the event that the expense of the sale process exceeds the liability for which the levy is made.",
    "(b) (1) (A) The Taxpayers’ Rights Advocate may order the release of any levy or notice to withhold issued pursuant to this part or, within 90 days from the receipt of funds pursuant to a levy or notice to withhold, order the return of any amount up to two thousand three hundred dollars ($2,300) of moneys received, upon his or her finding that the levy or notice to withhold threatens the health or welfare of the taxpayer or his or her spouse and dependents or family.",
    "(B) The amount the Taxpayers’ Rights Advocate may return to each taxpayer subject to a levy or notice to withhold, is limited to two thousand three hundred dollars ($2,300), or the adjusted amount as specified in paragraph (2), in any monthly period.",
    "(C) The Taxpayers’ Rights Advocate may order amounts returned in the case of a seizure of property as a result of a jeopardy determination, subject to the amounts set or adjusted pursuant to this section and if the ultimate collection of the amount due is no longer in jeopardy.",
    "(2) (A) The California Department of Tax and Fee Administration shall adjust the two-thousand-three-hundred-dollar ($2,300) amount specified in paragraph (1) as follows:",
    "(i) On or before March 1, 2016, and on or before March 1 each year thereafter, the California Department of Tax and Fee Administration shall multiply the amount applicable for the current fiscal year by the inflation factor adjustment calculated based on the percentage change in the Consumer Price Index, as recorded by the California Department of Industrial Relations for the most recent year available, and the formula set forth in paragraph (2) of subdivision (h) of Section 17041. The resulting amount will be the applicable amount for the succeeding fiscal year only when the applicable amount computed is equal to or exceeds a new operative threshold, as defined in subparagraph (B).",
    "(ii) When the applicable amount equals or exceeds an operative threshold specified in subparagraph (B), the resulting applicable amount, rounded to the nearest multiple of one hundred dollars ($100), shall be operative for purposes of paragraph (1) beginning July 1 of the succeeding fiscal year.",
    "(B) For purposes of this paragraph, “operative threshold” means an amount that exceeds by at least one hundred dollars ($100) the greater of either the amount specified in paragraph (1) or the amount computed pursuant to subparagraph (A) as the operative adjustment to the amount specified in paragraph (1).",
    "(c) The California Department of Tax and Fee Administration shall not sell any seized property until it has first notified the taxpayer in writing of the exemptions from levy under Chapter 4 (commencing with Section 703.010) of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure.",
    "(d) Except as provided in subparagraph (C) of paragraph (1) of subdivision (b), this section does not apply to the seizure of any property as a result of a jeopardy determination."]
  -- CA:7094.1@RTC7094.1.19986128
  | .ca7094x1 =>
    ["(a) Except in any case where the board finds collection of the tax to be in jeopardy, if any property has been levied upon, the property or the proceeds from the sale of the property shall be returned to the taxpayer if the board determines any one of the following:",
    "(1) The levy on the property was not in accordance with the law.",
    "(2) The taxpayer has entered into and is in compliance with an installment payment agreement pursuant to Section 6832 to satisfy the tax liability for which the levy was imposed, unless that or another agreement allows for the levy.",
    "(3) The return of the property will facilitate the collection of the tax liability or will be in the best interest of the state and the taxpayer.",
    "(b) Property returned under paragraphs (1) and (2) of subdivision (a) is subject to the provisions of Section 7096."]
  -- CA:7096@RTC7096.20132531
  | .ca7096 =>
    ["(a) A taxpayer may file a claim with the board for reimbursement of bank charges and any other reasonable third-party check charge fees incurred by the taxpayer as the direct result of an erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action by the board. Bank and third-party charges include a financial institution’s or third party’s customary charge for complying with the levy or notice to withhold instructions and reasonable charges for overdrafts that are a direct consequence of the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action. The charges are those paid by the taxpayer and not waived or reimbursed by the financial institution or third party. Each claimant applying for reimbursement shall file a claim with the board that shall be in the form as may be prescribed by the board. In order for the board to grant a claim, the board shall determine that both of the following conditions have been satisfied:",
    "(1) The erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action was caused by board error.",
    "(2) Prior to the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action, the taxpayer responded to all contacts by the board and provided the board with any requested information or documentation sufficient to establish the taxpayer’s position. This provision may be waived by the board for reasonable cause.",
    "(b) Claims pursuant to this section shall be filed within 90 days from the date the bank and third-party charges were incurred by the taxpayer. Within 30 days from the date the claim is received, the board shall respond to the claim. If the board denies the claim, the taxpayer shall be notified in writing of the reason or reasons for the denial of the claim."]
  -- CA:7099@RTC7099.198815741
  | .ca7099 =>
    ["(a) If any officer or employee of the board recklessly disregards board-published procedures, a taxpayer aggrieved by that action or omission may bring an action for damages against the State of California in superior court.",
    "(b) In any action brought under subdivision (a), upon a finding of liability on the part of the State of California, the state shall be liable to the plaintiff in an amount equal to the sum of all of the following:",
    "(1) Actual and direct monetary damages sustained by the plaintiff as a result of the actions or omissions.",
    "(2) Reasonable litigation costs, as defined for purposes of Section 7156.",
    "(c) In the awarding of damages under subdivision (b), the court shall take into consideration the negligence or omissions, if any, on the part of the plaintiff which contributed to the damages.",
    "(d) Whenever it appears to the court that the taxpayer’s position in the proceedings brought under subdivision (a) is frivolous, the court may impose a penalty against the plaintiff in an amount not to exceed ten thousand dollars ($10,000). A penalty so imposed shall be paid upon notice and demand from the board and shall be collected as a tax imposed under this part."]
  -- CA:7099.1@RTC7099.1.20094111
  | .ca7099x1 =>
    ["(a) (1) With respect to tax advice, the protections of confidentiality that apply to a communication between a client and an attorney, as set forth in Article 3 (commencing with Section 950) of Chapter 4 of Division 8 of the Evidence Code, also shall apply to a communication between a taxpayer and any federally authorized tax practitioner to the extent the communication would be considered a privileged communication if it were between a client and an attorney. A federally authorized tax practitioner has the legal obligation and duty to maintain confidentiality with respect to such communication.",
    "(2) Paragraph (1) may only be asserted in any noncriminal tax matter before the State Board of Equalization.",
    "(3) For purposes of this section:",
    "(A) “Federally authorized tax practitioner” means any individual who is authorized under federal law to practice before the Internal Revenue Service if the practice is subject to federal regulation under Section 330 of Title 31 of the United States Code, as provided by federal law as of January 1, 2000.",
    "(B) “Tax advice” means advice given by an individual with respect to a state tax matter, which may include federal tax advice if it relates to the state tax matter. For purposes of this subparagraph, “federal tax advice” means advice given by an individual within the scope of his or her authority to practice before the federal Internal Revenue Service on noncriminal tax matters.",
    "(C) “Tax shelter” means a partnership or other entity, any investment plan or arrangement, or any other plan or arrangement if a significant purpose of that partnership, entity, plan, or arrangement is the avoidance or evasion of federal income tax.",
    "(b) The privilege under subdivision (a) shall not apply to any written communication between a federally authorized tax practitioner and a director, shareholder, officer, or employee, agent, or representative of a corporation in connection with the promotion of the direct or indirect participation of the corporation in any tax shelter, or in any proceeding to revoke or otherwise discipline any license or right to practice by any governmental agency.",
    "(c) This section shall be operative for communications made on or after the effective date of the act adding this section."]
  -- CA:6593.5@RTC6593.5.20224746
  | .ca6593x5 =>
    ["(a) The department, in its discretion, may relieve all or any part of the interest imposed on a person by this part under the following circumstances:",
    "(1) Where the failure to pay tax is due in whole or in part to an unreasonable error or delay by an employee of the department acting in their official capacity.",
    "(2) Where failure to pay sales or use tax was the direct result of an error or delay by a state agency that collects the tax on behalf of the California Department of Tax and Fee Administration.",
    "(b) For purposes of this section, an error or delay shall be deemed to have occurred only if no significant aspect of the error or delay is attributable to an act of, or a failure to act by, the taxpayer.",
    "(c) Any person seeking relief under this section shall file with the department a statement under penalty of perjury setting forth the facts on which the claim for relief is based and any other information which the department may require.",
    "(d) The department may grant relief only for interest imposed on tax liabilities that arise during taxable periods commencing on or after July 1, 1999."]
  -- CA:6596@RTC6596.19914021
  | .ca6596 =>
    ["(a) If the board finds that a person’s failure to make a timely return or payment is due to the person’s reasonable reliance on written advice from the board, the person may be relieved of the taxes imposed by Sections 6051 and 6201 and any penalty or interest added thereto.",
    "(b) For the purpose of this section, a person’s failure to make a timely return or payment shall be considered to be due to reasonable reliance on written advice from the board, only if the board finds that all of the following conditions are satisfied:",
    "(1) The person requested in writing that the board advise him or her whether a particular activity or transaction is subject to tax under this part. The specific facts and circumstances of the activity or transaction shall be fully described in the request.",
    "(2) The board responded in writing to the person regarding the written request for advice, stating whether or not the described activity or transaction is subject to tax, or stating the conditions under which the activity or transaction is subject to tax.",
    "(3) In reasonable reliance on the board’s written advice, the person did not do either of the following:",
    "(A) Charge or collect from his or her customers amounts designated as sales tax reimbursement or use tax for the described activity or transaction.",
    "(B) Pay a use tax on the storage, use, or other consumption in this state of tangible personal property.",
    "(4) The liability for taxes applied to a particular activity or transaction which occurred before either of the following:",
    "(A) Before the board rescinded or modified the advice so given, by sending written notice to the person of the rescinded or modified advice.",
    "(B) Before a change in statutory or constitutional law, a change in the board’s regulations, or a final decision of a court, which renders the board’s earlier written advice no longer valid.",
    "(c) Any person seeking relief under this section shall file with the board:",
    "(1) A copy of the person’s written request to the board and a copy of the board’s written advice.",
    "(2) A statement under penalty of perjury setting forth the facts on which the claim for relief is based.",
    "(3) Any other information which the board may require.",
    "(d) Only the person making the written request shall be entitled to rely on the board’s written advice to that person."]
  -- CA:6597@RTC6597.202449913
  | .ca6597 =>
    ["(a) (1) Any person who knowingly collects sales tax reimbursement, as defined in Section 1656.1 of the Civil Code, or who knowingly collects use tax pursuant to Chapter 3 (commencing with Section 6201), and who fails to timely remit that sales tax reimbursement or use tax to the California Department of Tax and Fee Administration, shall be liable for a penalty of 40 percent of the amount not timely remitted.",
    "(2) (A) This subdivision shall not apply to any person whose liability for the unremitted sales tax reimbursement or use tax described in paragraph (1) averages one thousand five hundred dollars ($1,500) or less per month or does not exceed 25 percent of the total amount of tax liability for which the sales tax reimbursement or use tax was collected for the period in which tax was due, whichever is greater.",
    "(B) If a person’s failure to make a timely remittance of sales tax reimbursement or use tax is due to a reasonable cause or circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person shall be relieved of the penalty imposed by this subdivision.",
    "(b) For purposes of this section:",
    "(1) “Reasonable cause or circumstances beyond the person’s control” includes, but is not limited to, any of the following:",
    "(A) The occurrence of a death or serious illness of the person or the person’s next of kin that caused the person’s failure to make a timely remittance.",
    "(B) The occurrence of an emergency, as defined in Section 8558 of the Government Code that caused the person’s failure to make a timely remittance.",
    "(C) A natural disaster or other catastrophe directly affecting the business operations of the person that caused the person’s failure to make a timely remittance.",
    "(D) The California Department of Tax and Fee Administration failed to send returns or other information to the correct address of record, that caused the person’s failure to make a timely remittance.",
    "(E) The person’s failure to make a timely remittance occurred only once over a three-year period, or once during the period in which the person was engaged in business, whichever time period is shorter.",
    "(F) The person voluntarily corrected errors in remitting sales tax reimbursement or use tax collected that were made in previous reporting periods and remitted payment of the liability owed as a result of those errors prior to being contacted by the California Department of Tax and Fee Administration regarding possible errors or discrepancies.",
    "(2) “Sales tax reimbursement” shall also include any sales tax that is advertised, held out, or stated to the public or to any customer, directly or indirectly, that the tax or any part thereof will be assumed or absorbed by the retailer.",
    "(c) This section shall apply to any determination made by the California Department of Tax and Fee Administration pursuant to Article 2 (commencing with Section 6481), Article 3 (commencing with Section 6511), and Article 4 (commencing with Section 6536).",
    "(d) The amendments made by the act adding this subdivision shall apply to determinations made on or after January 1, 2025."]
  -- CA:7060@RTC7060.19926711
  | .ca7060 =>
    ["(a) The board, under regulations prescribed by the board, may establish a reward program for information resulting in the identification of underreported or unreported taxes due under this part. Any reward may not exceed 10 percent of the taxes collected as a result of the information provided. Any person employed by or under contract with any state or federal tax collection agency shall not be eligible for a reward provided pursuant to this section.",
    "(b) Within 21/2 years of the effective date of the act adding this subdivision or within 21/2 years of the commencement of a program pursuant to subdivision (a), whichever is later, the board shall report to the Legislature on all of the following:",
    "(1) The number of informant letters and telephone calls received during the 2-year period following the effective date of the act adding this subdivision or following the commencement of a program pursuant to subdivision (a), whichever is later.",
    "(2) The amount of additional taxes and penalties assessed and collected as a result of this program and the amount of rewards distributed.",
    "(3) The administrative costs incurred in implementing and operating this program.",
    "(c) Rewards paid pursuant to this section shall be paid from amounts appropriated by the Legislature for that purpose."]
  -- CA:6814@RTC6814.19897684
  | .ca6814 =>
    ["(a) The obligation of the successor shall be enforced by serving a notice of successor liability on the person. The notice shall be served in the manner prescribed for service of a notice of a deficiency determination, not later than three years after the date the board is notified of the purchase of the business or stock of goods. The successor may petition for reconsideration in the manner provided in Article 5 (commencing with Section 6561) of Chapter 5 of this part. The notice shall become final and the amount due and payable in the manner provided in that article except that no additional penalty shall apply if not paid when due and payable. The provisions of this chapter with respect to the collection of any amount required to be paid under this part shall apply when the notice becomes final.",
    "(b) (1) If the board finds that a successor’s failure to withhold a sufficient amount of the purchase price to cover the amount owed by the former owner is due to reasonable cause and circumstances beyond the successor’s control, and occurred notwithstanding the exercise of ordinary care and in the absence of willful neglect, the successor may be relieved of any penalty included in the notice of successor liability.",
    "(2) Any successor seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which he or she bases his or her claim for relief."]
  -- CA:6829@RTC6829.202449915
  | .ca6829 =>
    ["(a) Upon the termination, dissolution, or abandonment of the business of a corporation, partnership, limited partnership, limited liability partnership, or limited liability company, any officer, member, manager, partner, or other person having control or supervision of, or who is charged with the responsibility for the filing of returns or the payment of tax, or who is under a duty to act for the corporation, partnership, limited partnership, limited liability partnership, or limited liability company in complying with any requirement of this part, shall, notwithstanding any provision in the Corporations Code to the contrary, be personally liable for any unpaid taxes and interest and penalties on those taxes, if the officer, member, manager, partner, or other person willfully fails to pay or to cause to be paid any taxes due from the corporation, partnership, limited partnership, limited liability partnership, or limited liability company pursuant to this part.",
    "(b) The officer, member, manager, partner, or other person shall be liable only for taxes that became due during the period they had the control, supervision, responsibility, or duty to act for the corporation, partnership, limited partnership, limited liability partnership, or limited liability company described in subdivision (a), plus interest and penalties on those taxes.",
    "(c) Personal liability may be imposed pursuant to this section, only if the department can establish that the corporation, partnership, limited partnership, limited liability partnership, or limited liability company had included tax reimbursement in the selling price of, or added tax reimbursement to the selling price of, tangible personal property sold in the conduct of its business, or when it can be established that the corporation, partnership, limited partnership, limited liability partnership, or limited liability company consumed tangible personal property and failed to pay the tax to the seller or has included use tax on the billing and collected the use tax or has issued a receipt for the use tax and failed to report and pay use tax.",
    "(d) For purposes of this section, “willfully fails to pay or to cause to be paid” means that the failure was the result of an intentional, conscious, and voluntary course of action.",
    "(e) Except as provided in subdivision (f), the sum due for the liability under this section may be collected by determination and collection in the manner provided in Chapter 5 (commencing with Section 6451) and Chapter 6 (commencing with Section 6701).",
    "(f) A notice of deficiency determination under this section shall be served within three years after the last day of the calendar month following the quarterly period in which the department obtains actual knowledge, through its audit or compliance activities, or by written communication by the business or its representative, of the termination, dissolution, or abandonment of the business of the corporation, partnership, limited partnership, limited liability partnership, or limited liability company, or, within eight years after the last day of the calendar month following the quarterly period in which the corporation, partnership, limited partnership, limited liability partnership, or limited liability company business was terminated, dissolved, or abandoned, whichever period expires earlier. If a business or its representative files a notice of termination, dissolution, or abandonment of its business with a state or local agency other than the department, this filing shall not constitute actual knowledge by the department under this section."]
  -- CA:6829.5@RTC6829.5.202610363
  | .ca6829x5 =>
    ["(a) Any officer, manager, partner, beneficial owner, or member of a shell company, as that term is defined in Section 6248, shall, notwithstanding any provision in the Corporations Code, be personally liable for any unpaid taxes, and any interest and penalties on those taxes, due under this part on the purchase of a vehicle, vessel, or aircraft.",
    "(b) Personal liability may be imposed pursuant to this section only if the department can establish that the shell company stored, used, or otherwise consumed the vehicle, vessel, or aircraft in this state within 12 months from the date of purchase and failed to pay the tax to the seller or to remit the tax to the department or the Department of Motor Vehicles.",
    "(c) Except as provided in subdivision (d), the sum due for the liability under this section may be collected by determination and collection in the manner provided in Chapter 5 (commencing with Section 6451) and Chapter 6 (commencing with Section 6701).",
    "(d) A notice of deficiency determination under this section shall be served within three years after the last day of the calendar month following the quarterly period in which the department obtains actual knowledge, through its audit or compliance activities, that the shell company stored, used, or consumed the vehicle, vessel, or aircraft in this state."]
  -- CA:6832@RTC6832.200010523.5
  | .ca6832 =>
    ["(a) The board may, in its discretion, enter into a written installment payment agreement with a person for the payment of any taxes due, together with interest thereon and any applicable penalties, in installments over an agreed period. With mutual consent, the board and the taxpayer may alter or modify the agreement.",
    "(b) Upon failure of a person to fully comply with the terms of an installment payment agreement with the board, the board may terminate the agreement by mailing a notice of termination to the person. The notice shall include an explanation of the basis for the termination and inform the person of his or her right to request an administrative review of the termination. Fifteen days after the mailing of the notice, the installment payment agreement shall be void, and the total amount of the tax, interest, and penalties due shall be immediately payable.",
    "(c) The board shall establish procedures for an administrative review for persons requesting that review whose installment payment agreements are terminated under subdivision (b). The collection of taxes, interest, and penalties that are the subject of the terminated installment payment agreement may not be stayed during this administrative review process.",
    "(d) Subdivision (b) shall not apply to any case where the board finds collection of the tax to be in jeopardy.",
    "(e) Except in the case of fraud, if an installment payment agreement is entered into within 45 days from the due date of the tax, and the person complies with the terms of the installment payment agreement, the board shall relieve the penalty imposed pursuant to Section 6565."]
  -- CA:6833@RTC6833.202143215
  | .ca6833 =>
    ["(a) A collection cost recovery fee shall be imposed on any person that fails to pay an amount of tax, interest, penalty, or other amount due and payable under this part. The collection cost recovery fee shall be in an amount less than or equal to the California Department of Tax and Fee Administration costs for collection, as reasonably determined by the California Department of Tax and Fee Administration. The collection cost recovery fee shall be imposed only if the California Department of Tax and Fee Administration has mailed its demand notice, to that person for payment, that advises that continued failure to pay the amount due may result in collection action, including the imposition of a collection cost recovery fee.",
    "(b) Interest shall not accrue with respect to the collection cost recovery fee provided by this section.",
    "(c) The collection cost recovery fee imposed pursuant to this section shall be collected in the same manner as the collection of any other tax imposed by this part.",
    "(d) (1) If the California Department of Tax and Fee Administration finds that a person’s failure to pay any amount under this part is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person shall be relieved of the collection cost recovery fee provided by this section.",
    "(2) Any person seeking to be relieved of the collection cost recovery fee shall file with the California Department of Tax and Fee Administration a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(e) Subdivision (a) shall be operative with respect to a demand notice for payment which is mailed on or after January 1, 2011.",
    "(f) Collection cost recovery fee revenues shall be deposited in the same manner as revenues derived from any other tax imposed by this part."]
  -- CA:6834@RTC6834.20235112
  | .ca6834 =>
    ["(a) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, and 706.105 of the Code of Civil Procedure, the California Department of Tax and Fee Administration may serve earnings withholding orders for taxes and any other notice or document required to be served or provided in connection with an earnings withholding order for taxes according to Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure to government and private employers by electronic transmission or other electronic technology.",
    "(b) Upon consent of the employer, the California Department of Tax and Fee Administration may provide service by electronic transmission or other electronic technology under this section.",
    "(c) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, 706.125, and 706.126 of the Code of Civil Procedure, the California Department of Tax and Fee Administration may receive the employer’s return, as described in Section 706.126 of the Code of Civil Procedure, by electronic transmission or other electronic technology.",
    "(d) This section shall apply in the same manner and with the same force and effect and to the full extent as if this section had been incorporated in full into Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure.",
    "(e) This section shall apply to notices served or provided on or after the effective date of the act adding this section."]
  -- CA:6902.4@RTC6902.4.19999291.7
  | .ca6902x4 =>
    ["(a) The limitation period specified in Section 6902 shall be suspended during any period of a person’s life that the person is financially disabled.",
    "(b) (1) For purposes of subdivision (a), a person is financially disabled if the person is unable to manage his or her financial affairs by reason of medically determinable physical or mental impairment of the person that can be expected to result in death or that has lasted or can be expected to last for a continuous period of not less than 12 months. A person shall not be considered to have an impairment unless proof of the existence thereof is furnished in the form and manner as the board may require.",
    "(2) A person shall not be treated as financially disabled during any period that the person’s spouse or any other person is authorized to act on behalf of the person in financial matters.",
    "(c) This section applies to periods of disability commencing before, on, or after the effective date of the act adding this section, but does not apply to any claim for refund that, without regard to this section, is barred by operation or rule of law, including res judicata, as of the effective date of the act adding this section."]
  -- CA:6964@RTC6964.202449916
  | .ca6964 =>
    ["(a) Notwithstanding any other provision of this part, if the department finds that neither the person liable for payment of tax nor any party related to that person has in any way caused an erroneous refund for which an action for recovery is provided under Section 6961, no interest shall be imposed on the amount of that erroneous refund until 30 days after the date on which the department serves a notice of determination for repayment of the erroneous refund to the person. The act of filing a claim for refund shall not be considered as causing the erroneous refund.",
    "(b) This section is operative for any action for recovery under Section 6961 on or after July 1, 1999."]
  -- CA:6933@RTC6933.1984144192
  | .ca6933 =>
    ["Within 90 days after the mailing of the notice of the board’s action upon a claim filed pursuant to Article 1 (commencing with Section 6901), the claimant may bring an action against the board on the grounds set forth in the claim in a court of competent jurisdiction in any city or city and county of this state in which the Attorney General has an office for the recovery of the whole or any part of the amount with respect to which the claim has been disallowed.",
    "Failure to bring action within the time specified constitutes a waiver of any demand against the state on account of alleged overpayments."]
  -- CA:6902.2@RTC6902.2.20036061
  | .ca6902x2 =>
    ["(a) (1) In lieu of claiming the credit allowed by Section 17053.49 or 23649, a person who has paid sales tax reimbursement to a retailer or use tax on a purchase or purchases of property for which a credit may be allowed pursuant to those sections, may file a claim for refund equal to the credit amount that would otherwise be allowed pursuant to those sections. Any claim so filed shall be submitted to the board on a form prescribed by the board, shall be filed no earlier than the date a claim could have been made for a tax credit or carryover of a credit under Section 17053.49 or 23649, whichever is applicable, and shall be for an amount not in excess of the amount of the credit that could have been used to reduce the “net tax,” as defined in Section 17039, or the “tax,” as defined in Section 23036. Any credit carried over pursuant to Section 17053.49 or Section 23649 may not be refunded under this section until the credit carried over could be applied to reduce the “net tax” (as defined in Section 17039) or the “tax” (as defined in Section 23036), as applicable. Under no circumstances may any claim for refund exceed the “net tax,” as defined by Section 17039, or the “tax,” as defined by Section 23036, after the allowance of any credits authorized by Section 17039 or 23036. A claim for refund shall, unless the sale or use of the property is otherwise exempt under this part, be accompanied by proof of payment of the tax to a retailer, including, but not limited to, a copy of an invoice or purchase contract that indicates the following:",
    "(A) The date on which the purchase occurred.",
    "(B) A description of the property purchased.",
    "(C) The price paid for the property.",
    "(D) The amount of tax paid with respect to the purchase.",
    "(2) In the case of a person who has self-reported use tax to the board, the claim for refund shall also indicate the amount of use tax paid and the period for which that tax was remitted.",
    "(3) Any person who claims a refund under this section shall make an irrevocable election to waive the equivalent amount of credit allowed under Section 17053.49 or 23649. Any refund claimed under this section shall be in lieu of claiming any credit under Section 17053.49 or 23649. Any person electing to file a claim for refund pursuant to this section shall provide a copy of the personal or corporation tax return on which the tax liability was assessed for which the in-lieu refund is being claimed under this section.",
    "(b) No interest shall be paid on any refund made pursuant to this section.",
    "(c) Notwithstanding Section 6961, the board may recover any refund or part thereof that is erroneously made pursuant to this section. In recovering any erroneous refund made pursuant to this section, the board, in its discretion, may issue a deficiency determination in accordance with Article 2 (commencing with Section 6481) or Article 4 (commencing with Section 6536) of Chapter 5. Except in the case of fraud, that determination shall be made within three years from the last day of the month following the quarterly period in which the board approved the refund.",
    "(d) The board shall provide an annual listing to the Franchise Tax Board, in a form and manner agreed upon by the board and the Franchise Tax Board, of the persons who during the year have claimed a refund of sales or use tax under this section and the amount of the refund issued to each person.",
    "(e) Any refund approved by the board pursuant to this section shall be payable from the General Fund."]
  -- CA:6903@RTC6903.19897685
  | .ca6903 =>
    ["(a) No credit or refund of any amount paid pursuant to Chapter 3 (commencing with Section 6201) shall be allowed to any person on the ground that the storage, use, or other consumption of the property is exempted under Section 6401 unless the person establishes to the satisfaction of the board that his or her vendor has paid the sales tax to the state with respect to the sale of the property.",
    "(b) For purposes of this section, “amount paid pursuant to Chapter 3 (commencing with Section 6201)” does not include any payment or payments made pursuant to a determination made by the board under Articles 2 (commencing with Section 6481) and 3 (commencing with Section 6511) of Chapter 5."]
  -- CA:6909@RTC6909.2000325
  | .ca6909 =>
    ["(a) The Controller shall transfer the amount of six hundred sixty-five million two hundred sixty-one thousand dollars ($665,261,000) from the General Fund to the Smog Impact Fee Refund Account, which is hereby created in the Special Deposit Fund.",
    "(b) Notwithstanding Section 13340 of the Government Code, the moneys in the Smog Impact Fee Refund Account in the Special Deposit Fund are hereby continuously appropriated, without regard to fiscal years, to the Department of Motor Vehicles for the purpose of making refunds to persons who paid the smog impact fee formerly required by Chapter 3.3 (commencing with Section 6261) upon registering a vehicle in California. Each refund shall also include the amount of any penalties incurred by the payer with respect to the fee, and shall also include interest as specified in Sections 1673.2 and 1673.4 of the Vehicle Code. In addition, the appropriate level of court costs, fees, and expenses in the settlement of the case of Jordan v. Department of Motor Vehicles (1999) 75 Cal.App.4th 449, shall be determined through binding arbitration, and all of those fees, costs, or expenses shall be paid with funds from the account.",
    "(c) The amount of any refund made under Section 1673.2 or Section 1673.4 of the Vehicle Code that is returned to the Department of Motor Vehicles because the recipient’s mailing address as shown by the records of the department is incorrect shall be retained in the Smog Impact Fee Refund Account in the Special Deposit Fund until either of the following occurs:",
    "(1) The department is able to ascertain the correct address of the recipient, at which time the refund shall be mailed to that address.",
    "(2) The date upon which those funds are transferred from the Smog Impact Fee Refund Account in the Special Deposit Fund back to the General Fund.",
    "(d) Any unencumbered balance remaining in the account on or after June 30, 2004, shall revert to the General Fund.",
    "(e) The Legislature hereby finds and declares that the amount appropriated under subdivision (b) is a refund of taxes, as described in subdivision (a) of Section 8 of Article XIII of the Constitution, and, as a result, is not included within the “appropriations subject to limitation” of the state, as defined in that subdivision (a)."]
  -- CA:6961@RTC6961.19949038
  | .ca6961 =>
    ["(a) The Controller may recover any refund or part thereof that is erroneously made and any credit or part thereof that is erroneously allowed in an action brought in a court of competent jurisdiction in the County of Sacramento in the name of the people of the State of California.",
    "(b) As an alternative to subdivision (a), the board may recover any refund or part thereof that is erroneously made and any credit or part thereof that is erroneously allowed. In recovering any erroneous refunds or credits, the board, in its discretion, may issue a deficiency determination in accordance with Article 2 (commencing with Section 6481) or Article 4 (commencing with Section 6536) of Chapter 5. Except in the case of fraud, the determination shall be made within three years from the last day of the month following the quarterly period in which the board made its certification to the Controller that the amount collected was in excess of the amount legally due."]
  -- CA:7153.6@RTC7153.6.20135321
  | .ca7153x6 =>
    ["(a) Notwithstanding any other provision of this part, any person who purchases, installs, or uses in this state any automated sales suppression device or zapper or phantom-ware with the intent to defeat or evade the determination of an amount due pursuant to this part is guilty of a misdemeanor.",
    "(b) (1) Any person who, for commercial gain, sells, purchases, installs, transfers, or possesses in this state any automated sales suppression device or zapper or phantom-ware with the knowledge that the sole purpose of the device is to defeat or evade the determination of an amount due pursuant to this part is guilty of an offense punishable by a fine as specified in paragraph (2), by imprisonment in a county jail for not more than one year, or, pursuant to subdivision (h) of Section 1170 of the Penal Code, for 16 months, or two or three years, or by both that fine and imprisonment. In addition, any person who uses an automated sales suppression device or zapper or phantom-ware shall be liable for all taxes, interest, and penalties due as a result of the use of that device.",
    "(2) (A) Where a person is guilty of the offense described in paragraph (1) and the person sold, installed, transferred, or possessed three or fewer automated sales suppression devices or zappers or phantom-ware, that person shall be guilty of an offense punishable by a fine of not more than five thousand dollars ($5,000).",
    "(B) Where a person is guilty of the offense described in paragraph (1) and the person sold, installed, transferred, or possessed more than three automated sales suppression devices or zappers or phantom-ware, that person shall be guilty of an offense punishable by a fine of not more than ten thousand dollars ($10,000).",
    "(3) This subdivision shall not apply to a person that is a corporation that possesses any automated sales suppression device or zapper or phantom-ware for the sole purpose of developing hardware or software to combat the evasion of taxes by use of automated sales suppression devices or zappers or phantom-ware.",
    "(c) For purposes of this section:",
    "(1) “Automated sales suppression device” or “zapper” means a software program carried on a memory stick or removable compact disc, accessed through an Internet link, or accessed through any other means, that falsifies the electronic records of electronic cash registers and other point-of-sale systems, including, but not limited to, transaction data and transaction reports.",
    "(2) “Electronic cash register” means a device that keeps a register or supporting documents through the means of an electronic device or computer system designed to record transaction data for the purpose of computing, compiling, or processing retail sales transaction data in whatever manner.",
    "(3) “Phantom-ware” means a hidden, preinstalled, or installed at a later time programming option embedded in the operating system of an electronic cash register or hardwired into the electronic cash register that can be used to create a virtual second till or may eliminate or manipulate transaction records that may or may not be preserved in digital formats to represent the true or manipulated record of transactions in the electronic cash register.",
    "(4) “Transaction data” includes information regarding items purchased by a customer, the price for each item, a taxability determination for each item, a segregated tax amount for each of the taxed items, the amount of cash or credit tendered, the net amount returned to the customer in change, the date and time of the purchase, the name, address, and identification number of the vendor, and the receipt or invoice number of the transaction.",
    "(d) This section shall not preclude prosecution under any other law."]
  -- CA:7155@RTC7155.1984149016
  | .ca7155 =>
    ["(a) Any person who, for the purpose of evading the payment of taxes due under this part, knowingly fails to obtain a valid permit prior to the date on which the first tax return is due shall be liable for a penalty of 50 percent of any tax determined to be due for the period during which the person engaged in business in this state as a seller without a valid permit.",
    "(b) This section shall not apply to any person whose measure of tax liability over the period during which he or she was engaged in business in this state as a seller without a valid permit averaged one thousand dollars ($1,000) or less per month.",
    "(c) This section shall not apply to the amount of taxes due on the sale or use of a vehicle, vessel, or aircraft, if the amount is subject to the penalty imposed by Section 6485.1 or Section 6514.1."]
  -- CA:6902.8@RTC6902.8.2020412
  | .ca6902x8 =>
    ["(a) Unless the context otherwise requires, the definitions set forth in Sections 17053.72 and 23627 govern the construction of this section.",
    "(b) A qualified small business employer shall submit an application to the department in a form and manner prescribed by the department for a tentative credit reservation amount for the small business hiring tax credit allowed to a qualified small business employer pursuant to Section 17053.72 or 23627, or both.",
    "(c) The application shall include the following:",
    "(1) The net increase in qualified employees, as determined in subdivision (c) of Section 17053.72 or subdivision (c) of Section 23627.",
    "(2) (A) Whether the credit will be applied under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001), or both.",
    "(B) Whether the qualified small business employer makes an irrevocable election to apply the credit against qualified sales and use taxes pursuant to Section 6902.7 in lieu of claiming the credit allowed by Section 17053.72 or 23627. The election shall not be amended.",
    "(3) Any other information as deemed necessary by the department.",
    "(d) (1) Qualified small business employers shall submit, and the department shall accept, applications for tentative credit reservation amounts during the period beginning December 1, 2020, and ending January 15, 2021, or any earlier date determined by the department when the maximum cumulative total allocation limit in subdivision (e) is reached.",
    "(2) Applications shall not be accepted by the department after January 15, 2021, or any other date determined by the department.",
    "(3) The date and time an application is received shall be determined by the department. The determination of the department with respect to the date and time an application is received may not be reviewed in any administrative or judicial proceeding.",
    "(e) (1) The aggregate amount of credit that may be allocated pursuant to Sections 6902.7, 17053.72, and 23627 shall not exceed the cumulative total of one hundred million dollars ($100,000,000).",
    "(2) The department shall allocate a tentative credit reservation to qualified small business employers on a first-come, first-served basis. For each application received, the total amount of credit available for allocation shall be reduced by an amount equal to the allocated tentative credit reservation amount.",
    "(3) The tentative credit reservation amount shall be equal to the net increase in qualified employees as reported on the application multiplied by one thousand dollars ($1,000) and shall not exceed one hundred thousand dollars ($100,000) per qualified small business employer.",
    "(4) The department shall promptly, no more than 30 days after the application is received, notify the applicant of the tentative credit reservation amount. The amount allocated shall not constitute a determination by the department with respect to any of the requirements of this section or eligibility for the credit authorized by Section 6902.7, 17053.72, or 23627.",
    "(5) The department shall periodically provide on its website the aggregate allocated tentative credit reservation amount under Sections 6902.7, 17053.72, and 23627, and remaining credit amount available for allocation.",
    "(f) Notwithstanding Section 7056, the department shall provide the Franchise Tax Board, in the form and manner agreed upon by the department and the Franchise Tax Board, any and all information provided by each applicant pursuant to subdivision (c) and any other information deemed necessary by the department and the Franchise Tax Board to administer and enforce this section, and Sections 17053.72 and 23267.",
    "(g) The department may prescribe, adopt, and enforce any emergency regulations as necessary to implement, administer, and enforce its duties under this section. Any emergency regulation prescribed, adopted, or enforced pursuant to this section shall be adopted in accordance with Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code, and, for purposes of that chapter, including Section 11349.6 of the Government Code, the adoption of the regulation is an emergency and shall be considered by the Office of Administrative Law as necessary for the immediate preservation of the public peace, health and safety, and general welfare. Notwithstanding any other law, the emergency regulations adopted by the department may remain in effect for two years from adoption."]
  -- CA:6902.10@RTC6902.10.2021826
  | .ca6902x10 =>
    ["(a) Unless the context otherwise requires, the definitions set forth in Sections 17053.71 and 23628 govern the construction of this section.",
    "(b) A qualified small business employer shall submit an application to the department in a form and manner prescribed by the department for a tentative credit reservation amount for the small business hiring tax credit allowed to a qualified small business employer pursuant to Section 17053.71 or 23628, or both.",
    "(c) The application shall include all of the following:",
    "(1) The net increase in qualified employees, as determined pursuant to subdivision (c) of Section 17053.71 or subdivision (c) of Section 23628.",
    "(2) (A) If the credit will be applied under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001), or both.",
    "(B) If the qualified small business employer makes an irrevocable election to apply the credit against qualified sales and use taxes pursuant to Section 6902.9 in lieu of claiming the credit allowed by Section 17053.71 or 23628. An election under this subparagraph shall be allowed only for a qualified small business employer with an active seller’s permit or active certificate of registration-use tax. The election shall not be amended by the qualified small business employer or converted entity.",
    "(3) If the applicant makes the election to apply the credit against qualified sales and use taxes as described in subparagraph (B) of paragraph 2, the qualified small business employer’s active seller’s permit number or active certificate of registration-use tax number.",
    "(4) Valid state employer identification number of the qualified small business employer.",
    "(5) Any other information and documentation as deemed necessary by the department.",
    "(d) (1) Qualified small business employers shall submit, and the department shall accept, applications for tentative credit reservation amounts during the period beginning November 1, 2021, and ending November 30, 2021, or an earlier date determined by the department when the maximum cumulative total allocation limit in subdivision (e) is reached.",
    "(2) Applications shall not be accepted by the department after November 30, 2021, or any other date determined by the department.",
    "(3) The date and time an application is received shall be determined by the department. The determination of the department with respect to the date and time an application is received shall not be reviewed in any administrative or judicial proceeding.",
    "(e) (1) The aggregate amount of credit that may be allocated pursuant to Sections 6902.9, 17053.71, and 23628 shall not exceed the cumulative total of seventy million dollars ($70,000,000) plus any amount of credit not allocated, and not required to be allocated, pursuant to subdivision (e) of Section 6902.8.",
    "(2) The department shall allocate a tentative credit reservation to qualified small business employers on a first-come-first-served basis. For each application received, the total amount of credit available for allocation shall be reduced by an amount equal to the allocated tentative credit reservation amount.",
    "(3) The tentative credit reservation amount per qualified small business employer shall be equal to the amount calculated pursuant to subparagraph (A) minus the amount calculated pursuant to subparagraph (B).",
    "(A) The amount, not exceeding one hundred fifty thousand dollars ($150,000), that is equal to the net increase in qualified employees, as reported on the application, multiplied by one thousand dollars ($1,000).",
    "(B) If the qualified small business employer received a tentative credit reservation amount pursuant to Section 6902.8, either of the following:",
    "(i) For a qualified small business employer that made an irrevocable election pursuant to Section 6902.8 to apply the credit against qualified sales and use taxes pursuant to Section 6902.7, the credit amounts allocated to the qualified small business employer pursuant to Sections 6902.7 and 6902.8.",
    "(ii) For a qualified small business employer that elected to apply the credit under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001), or both, the tentative credit reservation amount received by the qualified small business employer pursuant to Section 6902.8.",
    "(4) The department shall, within 30 days of receiving the application, notify the applicant of the tentative credit reservation amount. The amount allocated shall not constitute a determination by the department with respect to any of the requirements of this section or eligibility for the credit authorized by Section 6902.9, 17053.71, or 23628.",
    "(5) The department shall periodically provide on its website the aggregate allocated tentative credit reservation amount under Sections 6902.9, 17053.71, and 23628 and the remaining credit amount available for allocation.",
    "(6) The department may revise, on or before March 30, 2022, a qualified small business employer’s election to apply a credit against qualified sales and use taxes and instead apply the credit to taxes administered pursuant to Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001), or both, if the qualified small business employer’s seller’s permit or certificate of registration-use tax has been suspended, revoked, canceled, or closed.",
    "(7) (A) The department shall cancel or reduce a qualified small business employer’s tentative credit reservation amount if the qualified small business employer fails to provide application information or documentation required by subdivision (c) to the department within 15 calendar days after the department requests the information.",
    "(B) Notwithstanding subparagraph (A), the department may reduce a qualified small business employer’s tentative credit reservation amount for clerical errors or upon request by the applicant.",
    "(8) (A) Tentative credit reservation amounts that become available on and after December 1, 2021, and before April 1, 2022, shall be made available to qualified small business employers and converted entities that applied for a tentative credit reservation amount pursuant to subdivision (a) but did not receive a tentative credit reservation amount because the aggregate amount of tentative credit reservations applied for pursuant to Sections 6902.9, 17053.71, and 23628 exceeded the cumulative total described in paragraph (1).",
    "(B) Tentative credit reservation amounts made available pursuant to subparagraph (A) shall be made available to qualified small business employers and converted entities on a first-come-first-served basis based on the order in which the application was received.",
    "(f) Notwithstanding Section 7056, the department shall provide the Franchise Tax Board, in the form and manner agreed upon by the department and the Franchise Tax Board, any and all information provided by each applicant pursuant to subdivision (c) and any other information deemed necessary by the department and the Franchise Tax Board to administer and enforce this section and Sections 17053.71 and 23268.",
    "(g) The department may prescribe, adopt, and enforce emergency regulations as necessary to implement, administer, and enforce its duties under this section. Any emergency regulation prescribed, adopted, or enforced pursuant to this section shall be adopted in accordance with Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code, and, for purposes of that chapter, including Section 11349.6 of the Government Code, the adoption of the regulation is an emergency and shall be considered by the Office of Administrative Law as necessary for the immediate preservation of the public peace, health and safety, and general welfare. Notwithstanding any other law, the emergency regulations adopted by the department may remain in effect for two years from adoption."]
  -- CA:6902.7@RTC6902.7.2021824
  | .ca6902x7 =>
    ["(a) For purposes of this section:",
    "(1) “Qualified small business employer” means a person that is a qualified small business employer within the meaning of paragraph (3) of subdivision (b) of Section 17053.72 or paragraph (3) of subdivision (b) of Section 23627.",
    "(2) “Credit amount” means an amount equal to the credit amount that would otherwise be allowed to a qualified small business employer pursuant to Section 17053.72 or 23627, but for the irrevocable election made pursuant to Section 6902.8.",
    "(3) “Qualified sales or use taxes” means any sales and use taxes imposed by Part 1 (commencing with Section 6001) and Section 35 of Article XIII of the California Constitution, local sales and use taxes imposed in accordance with the Bradley-Burns Uniform Local Sales and Use Tax Law (Part 1.5 (commencing with Section 7200)), and local transactions and use taxes imposed in accordance with the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)).",
    "(b) The department shall allow a qualified small business employer that received a tentative credit reservation pursuant to Section 6902.8 and that made an irrevocable election pursuant to Section 6902.8 to apply the small business hiring credit amount against qualified sales and use taxes imposed on the qualified small business employer, as follows:",
    "(1) For monthly filers, the credit shall apply to amounts due and payable for the month commencing on March 1, 2021, ending on March 31, 2021, and due April 30, 2021.",
    "(2) For quarterly filers, the credit shall apply to amounts due and payable for the quarter commencing on January 1, 2021, ending on March 31, 2021, and due April 30, 2021.",
    "(3) For annual filers, fiscal year filers, or a qualified small business owner on any other reporting basis, the credit shall apply to amounts due and payable on the first return due on or after April 30, 2021.",
    "(c) Any excess credit shall be carried over and shall not be refunded, as follows:",
    "(1) In the case where the credit amount exceeds the sales and use taxes due and payable as described in subdivision (b), the department shall apply the excess credit against amounts due and payable for periods following those described in subdivision (b) on returns due and filed on or before April 30, 2026.",
    "(2) Any remaining excess credit amount after April 30, 2026, shall not be refunded and shall be forfeited.",
    "(d) No interest shall be paid on any amount credited pursuant to subdivisions (b) or (c).",
    "(e) Section 6961 shall apply to any credit, or part thereof, that is erroneously allowed pursuant to this section.",
    "(f) Notwithstanding Section 7056, the department shall provide information to the Franchise Tax Board, in a form and manner agreed upon by the department and the Franchise Tax Board, regarding the qualified small business employers that have been assigned a credit allowed under Sections 17053.72 and 23627, and have made an irrevocable election pursuant to Section 6902.8, and the credit amount claimed by each qualified small business employer.",
    "(g) The department may prescribe, adopt, and enforce any emergency regulations as necessary to implement, administer, and enforce its duties under this section. Any emergency regulation prescribed, adopted, or enforced pursuant to this section shall be adopted in accordance with Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code, and, for purposes of that chapter, including Section 11349.6 of the Government Code, the adoption of the regulation is an emergency and shall be considered by the Office of Administrative Law as necessary for the immediate preservation of the public peace, health and safety, and general welfare. Notwithstanding any other law, the emergency regulations adopted by the department may remain in effect for two years from adoption.",
    "(h) The Small Business Hiring Credit Fund is hereby created in the State Treasury for the sole purpose of applying the small business hiring credits allowed by this section and Section 6902.9. Any unused money remaining in the fund shall be transferred to the General Fund by June 1, 2027."]
  -- CA:6902.9@RTC6902.9.2021825
  | .ca6902x9 =>
    ["(a) For purposes of this section:",
    "(1) “Converted entity” means a qualified small business employer that changed its business form to a different entity type and continues its operation.",
    "(2) “Credit amount” means an amount equal to the credit amount that would otherwise be allowed to a qualified small business employer pursuant to Section 17053.71 or 23628 but for the irrevocable election made pursuant to Section 6902.10.",
    "(3) “Qualified sales or use taxes” means sales and use taxes imposed by Part 1 (commencing with Section 6001) and Section 35 of Article XIII of the California Constitution, local sales and use taxes imposed in accordance with the Bradley-Burns Uniform Local Sales and Use Tax Law (Part 1.5 (commencing with Section 7200)), and local transactions and use taxes imposed in accordance with the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)).",
    "(4) “Qualified small business employer” has the same meaning as defined in Section 17053.71 or 23628.",
    "(b) The department shall allow a qualified small business employer that received a tentative credit reservation pursuant to Section 6902.10 and that made an irrevocable election pursuant to Section 6902.10 to apply the small business hiring credit amount against qualified sales and use taxes imposed on the qualified small business employer as follows:",
    "(1) For monthly filers, the credit shall apply to amounts due and payable for the month commencing on March 1, 2022, ending on March 31, 2022, and due on April 30, 2022.",
    "(2) For quarterly filers, the credit shall apply to amounts due and payable for the quarter commencing on January 1, 2022, ending on March 31, 2022, and due on April 30, 2022, including prepayments for the quarter required pursuant to Article 1.1 (commencing with Section 6470) of Chapter 5.",
    "(3) For annual filers, fiscal year filers, or a qualified small business employer or converted entity on any other reporting basis, the credit shall apply to amounts due and payable on the first return due on or after April 30, 2022.",
    "(c) Any excess credit shall be carried over and shall not be refunded as follows:",
    "(1) If the credit amount exceeds the sales and use taxes due and payable, as described in subdivision (b), the department shall apply the excess credit against amounts due and payable for periods following those described in subdivision (b) on returns due and filed on or before April 30, 2027, including prepayments required pursuant to Article 1.1 (commencing with Section 6470) of Chapter 5.",
    "(2) Any remaining excess credit amount after April 30, 2027, shall not be refunded and shall be forfeited.",
    "(d) A qualified small business employer that becomes a converted entity subsequent to making the election to apply the credit against qualified sales and use taxes pursuant to Section 6902.10 may transfer any small business hiring credit and excess credit amounts to the converted entity and apply those amounts against the qualified sales and use taxes of the converted entity as specified in subdivisions (b) and (c).",
    "(e) Interest shall not be paid on an amount credited pursuant to subdivision (b), (c), or (d).",
    "(f) Section 6961 shall apply to a credit, or part thereof, that is erroneously allowed pursuant to this section.",
    "(g) Notwithstanding Section 7056, the department shall provide information to the Franchise Tax Board, in a form and manner agreed upon by the department and the Franchise Tax Board, regarding both of the following:",
    "(1) The qualified small business employers and converted entities that have been assigned a credit allowed under Sections 17053.71 and 23628 and have made an irrevocable election pursuant to Section 6902.10.",
    "(2) The credit amount claimed by each qualified small business employer and converted entity.",
    "(h) (1) Notwithstanding Section 13018 of the Unemployment Insurance Code, the Employment Development Department shall, upon request, provide the department in the form and manner agreed upon by the department and the Employment Development Department, any and all information deemed necessary by the department to administer and enforce this section and Section 6902.10.",
    "(2) The department may share information provided pursuant to this subdivision with the Franchise Tax Board, upon request, as necessary to administer and enforce Sections 17053.71 and 23628.",
    "(i) The department may prescribe, adopt, and enforce emergency regulations as necessary to implement, administer, and enforce its duties under this section. Any emergency regulation prescribed, adopted, or enforced pursuant to this section shall be adopted in accordance with Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code, and, for purposes of that chapter, including Section 11349.6 of the Government Code, the adoption of the regulation is an emergency and shall be considered by the Office of Administrative Law as necessary for the immediate preservation of the public peace, health and safety, and general welfare. Notwithstanding any other law, the emergency regulations adopted by the department may remain in effect for two years from adoption."]
  -- CA:6902.5@RTC6902.5.2024425
  | .ca6902x5 =>
    ["(a) For the purposes of this section:",
    "(1) “Qualified taxpayer” means a person who is a qualified taxpayer within the meaning of paragraph (17) of subdivision (b) of Section 17053.85, 17053.95, 23685, or 23695, paragraph (19) of subdivision (b) of Section 17053.98 or 23698, or paragraph (20) of subdivision (b) of Section 17053.98.1 or 23698.1.",
    "(2) “Affiliate” means a qualified taxpayer’s affiliated corporation that has been assigned any portion of the credit amount by the qualified taxpayer pursuant to subdivision (c) of Section 23685, subdivision (c) of Section 23695, subdivision (c) of Section 23698, or subdivision (c) of Section 23698.1.",
    "(3) “Credit amount” means an amount equal to the tax credit amount that would otherwise be allowed to a qualified taxpayer pursuant to Section 17053.85, 17053.95, 17053.98, 17053.98.1, 23685, 23695, 23698, or 23698.1, but for the election made pursuant to this section.",
    "(4) “Production period” means the production period as defined in paragraph (12) of subdivision (b) of Section 17053.85, 17053.95, 23685, or 23695, in paragraph (14) of subdivision (b) of Section 17053.98 or 23698, or in paragraph (15) of subdivision (b) of Section 17053.98.1 or Section 23698.1.",
    "(5) (A) “Qualified sales and use taxes” means any state sales and use taxes imposed by Part 1 (commencing with Section 6001), on the operative date of the act adding this section.",
    "(B) Notwithstanding subparagraph (A), “qualified sales and use taxes” does not mean taxes imposed by Section 6051.2, 6051.5, 6201.2, 6201.5, Part 1.5 (commencing with Section 7200), Part 1.6 (commencing with Section 7251), or Section 35 of Article XIII of the California Constitution.",
    "(b) (1) A qualified taxpayer may, in lieu of claiming the credit allowed by Section 17053.85, 17053.95, 17053.98, 17053.98.1, 23685, 23695, 23698, or 23698.1, make an irrevocable election to apply the credit amount against qualified sales and use taxes imposed on the qualified taxpayer in accordance with this section.",
    "(2) An affiliate may, in lieu of claiming the assigned portion of the credit allowed by Section 23685, 23695, 23698, or 23698.1, make an irrevocable election to apply the assigned portion of the credit amount against qualified sales and use taxes imposed on the affiliate in accordance with this section.",
    "(c) (1) A qualified taxpayer or affiliate shall submit to the California Department of Tax and Fee Administration an irrevocable election, in a form as prescribed by the California Department of Tax and Fee Administration, which shall include, but not be limited to, the following information:",
    "(A) Representation that the claimant is a qualified taxpayer or an affiliate.",
    "(B) Statement of the dates on which the production period began and ended.",
    "(C) The credit amount, and if an affiliate, the portion of the credit amount assigned to it and documentation supporting the assignment of that portion of the credit amount.",
    "(D) The amount of qualified sales and use taxes the claimant remitted to the California Department of Tax and Fee Administration during the period commencing on the first day of the calendar quarter commencing immediately before the beginning of the production period, and ending on the date the claimant was required to file its most recent sales and use tax return with the California Department of Tax and Fee Administration.",
    "(E) A copy of the credit certificate issued pursuant to subparagraph (C) of paragraph (2) of subdivision (g) of Section 17053.85 or 23685 or subparagraph (D) of paragraph (3) of subdivision (g) of Section 17053.95, 17053.98, 23695, 23698, or subparagraph (C) of paragraph (3) of subdivision (g) of Section 17053.98.1 or 23698.1.",
    "(2) The election shall be filed on or before the date on which the qualified taxpayer or affiliate would first be allowed to claim a credit pursuant to Section 17053.85, 17053.95, 17053.98, 17053.98.1, 23685, 23695, 23698, or 23698.1 on its tax return.",
    "(3) (A) For those amounts for which an irrevocable election is made in lieu of tax credits allowed pursuant to Section 17053.85, 17053.95, 17053.98, 23685, 23695, or 23698 that would otherwise be allowed for any taxable year beginning on or after January 1, 2020, and before January 1, 2022, subdivision (d) and paragraph (1) of subdivision (e) shall only apply to those in-lieu credit amounts that do not exceed five million dollars ($5,000,000) for that taxable year.",
    "(B) For those amounts for which an irrevocable election is made in lieu of tax credits allowed pursuant to Section 17053.85, 17053.95, 17053.98, 23685, 23695, or 23698 that would otherwise be allowed for any taxable year beginning on or after January 1, 2020, and before January 1, 2022, that are in excess of five million dollars ($5,000,000) for that taxable year, subdivision (f) shall apply.",
    "(d) (1) The claimant may elect to obtain a refund of qualified sales and use taxes paid during the period described in subparagraph (D) of paragraph (1) of subdivision (c). If the claimant elects to obtain a refund of qualified sales and use taxes, the claimant shall file a claim for refund with the irrevocable election described in subdivision (c). The refund amount shall not exceed, for a qualified taxpayer, the credit amount, or for an affiliate, the portion of the credit amount assigned to it.",
    "(2) No interest shall be paid on any amount refunded or credited pursuant to paragraph (1).",
    "(e) (1) If the claimant does not elect to obtain a refund or in the case where the credit amount, or assigned portion, exceeds the amount of its claim for refund for the qualified sales and use taxes, the claimant may, for the reporting periods in the five years following the last reporting period as described in subparagraph (D) of paragraph (1) of subdivision (c), offset any remaining credit amount, or assigned portion, against the qualified sales and use taxes imposed during those reporting periods.",
    "(2) Notwithstanding paragraph (1), the total amount of refunds or credit offsets claimed under subdivision (d) and paragraph (1) of this subdivision in lieu of tax credits allowed pursuant to Section 17053.85, 17053.95, 17053.98, 23685, 23695, or 23698 that would otherwise be allowed for a taxable year beginning on or after January 1, 2020, and before January 1, 2022, shall not exceed five million dollars ($5,000,000).",
    "(f) Notwithstanding subdivision (d) and paragraph (1) of subdivision (e), for those amounts for which an irrevocable election is made in lieu of tax credits allowed pursuant to Section 17053.85, 17053.95, 17053.98, 23685, 23695, or 23698 that would otherwise be allowed for any taxable year beginning on or after January 1, 2020, and before January 1, 2022, that are in excess of five million dollars ($5,000,000) for that taxable year, both of the following shall apply:",
    "(1) The claimant may elect to obtain a refund of the qualified sales and use taxes paid or offset that excess credit amount, or assigned portion against the qualified sales and use taxes imposed, during the reporting periods that occur during the 2021 calendar year. The total amount of refunds or credit offsets claimed under this paragraph, subdivision (d), and paragraph (1) of subdivision (e) shall not exceed five million dollars ($5,000,000) in the 2021 calendar year for each claimant.",
    "(2) If the claimant has not exhausted the excess credit amount, or assigned portion, as provided by paragraph (1), the claimant may offset the remaining excess credit amount, or assigned portion, against the qualified sales and use taxes imposed during the reporting periods in the five years following and including the reporting period beginning on and after January 1, 2022.",
    "(g) Notwithstanding any other provision of this section or any other law, for the 2024, 2025, and 2026 calendar years, all of the following shall apply:",
    "(1) The total amount of refunds or credit offsets under subdivision (d) and paragraph (1) of subdivision (e) in lieu of tax credits allowed pursuant to Sections 17053.85, 17053.95, 17053.98, 17053.98.1, 23685, 23695, 23698, and 23698.1 shall not exceed five million dollars ($5,000,000) in each of the 2024, 2025, and 2026 calendar years for each claimant.",
    "(2) For refunds or credit offsets claimed under subdivision (d) and paragraph (1) of subdivision (e) for which an irrevocable election is made in lieu of tax credits allowed pursuant to Sections 17053.85, 17053.95, 17053.98, 17053.98.1, 23685, 23695, 23698, and 23698.1 that are in excess of five million dollars ($5,000,000), both of the following shall apply:",
    "(A) The claimant may elect to obtain a refund of the qualified sales and use taxes paid or offset that excess credit amount, or assigned portion against the qualified sales and use taxes imposed, during the reporting periods that occur during the 2024, 2025, and 2026 calendar years. The total amount of refunds or credit offsets claimed under this paragraph, subdivision (d), and paragraph (1) of subdivision (e), shall not exceed five million dollars ($5,000,000) in each of the 2024, 2025, and 2026 calendar years for each claimant.",
    "(B) If the claimant has not exhausted the excess credit amount, or assigned portion, as provided by subparagraph (A), the claimant may offset the remaining excess credit amount, or assigned portion, against the qualified sales and use taxes imposed during the reporting periods in the five years following and including the reporting period beginning on and after January 1, 2027.",
    "(3) For purposes of this subdivision, “claimant” means a qualified taxpayer together with its affiliates.",
    "(h) Section 6961 shall apply to any refund, or part thereof, that is erroneously made and any credit, or part thereof, that is erroneously allowed pursuant to this section.",
    "(i) The California Department of Tax and Fee Administration shall provide an annual listing to the Franchise Tax Board, in a form and manner agreed upon by the California Department of Tax and Fee Administration and the Franchise Tax Board, of the qualified taxpayers, or affiliates that have been assigned a portion of the credit allowed under Section 23685 pursuant to subdivision (c) of Section 23685, Section 23695 pursuant to subdivision (c) of Section 23695, Section 23698 pursuant to subdivision (c) of Section 23698, or Section 23698.1 pursuant to subdivision (c) of Section 23698.1, who, during the year, have made an irrevocable election pursuant to this section and the credit amount, or portion of the credit amount, claimed by each qualified taxpayer or affiliate.",
    "(j) The California Department of Tax and Fee Administration may prescribe rules and regulations for the administration of this section.",
    "(k) The amendments made to this section by Chapter 8 of the Statutes of 2020 shall not apply to irrevocable elections made before June 29, 2020.",
    "(l) The amendments made to this section by Chapter 3 of the Statutes of 2022 shall apply to irrevocable elections made on and after June 29, 2020.",
    "(m) (1) The limitations set forth in subdivision (g) for the 2025 calendar year only shall not apply if, pursuant to paragraph (1) of subdivision (k) of Section 17039.4 and paragraph (1) of subdivision (j) of Section 23036.4, the Director of Finance determines that General Fund money over the multiyear forecast is sufficient without the revenue impact of the net operating loss suspension and credit limitation, and pursuant to legislation in the annual Budget Act to not apply the limitations set forth in subdivision (g).",
    "(2) The limitations set forth in subdivision (g) for the 2026 calendar year only shall not apply if, pursuant to paragraph (2) of subdivision (k) of Section 17039.4 and paragraph (2) of subdivision (j) of Section 23036.4, the Director of Finance determines that General Fund money over the multiyear forecast is sufficient without the revenue impact of the net operating loss suspension and credit limitation, and pursuant to legislation in the annual Budget Act to not apply the limitations set forth in subdivision (g).",
    "(n) The amendments made to this section by the act adding this subdivision shall not apply to irrevocable elections made before the operative date of the act adding this section."]
  -- CA:7102@RTC7102.201892186
  | .ca7102 =>
    ["The money in the fund shall, upon order of the Controller, be drawn therefrom for refunds under this part, credits or refunds pursuant to Section 60202, and refunds pursuant to Section 1793.25 of the Civil Code, or be transferred in the following manner:",
    "(a) (1) All revenues, less refunds, derived under this part at the 43/4-percent rate, including the imposition of sales and use taxes with respect to the sale, storage, use, or other consumption of motor vehicle fuel that would not have been received if the sales and use tax rate had been 5 percent and if motor vehicle fuel, as defined for purposes of the Motor Vehicle Fuel License Tax Law (Part 2 (commencing with Section 7301)), had been exempt from sales and use taxes, shall be estimated by the State Board of Equalization, with the concurrence of the Department of Finance, and shall be transferred quarterly to the Public Transportation Account, a trust fund in the State Transportation Fund, except as modified as follows:",
    "(A) For the 2001–02 fiscal year, those transfers may not be more than eighty-one million dollars ($81,000,000) plus one-half of the amount computed pursuant to this paragraph that exceeds eighty-one million dollars ($81,000,000).",
    "(B) For the 2002–03 fiscal year, those transfers may not be more than thirty-seven million dollars ($37,000,000) plus one-half of the amount computed pursuant to this paragraph that exceeds thirty-seven million dollars ($37,000,000).",
    "(C) For the 2003–04 fiscal year, no transfers shall be made pursuant to this paragraph, except that if the amount to be otherwise transferred pursuant to this paragraph is in excess of eighty-seven million four hundred fifty thousand dollars ($87,450,000), then the amount of that excess shall be transferred.",
    "(D) For the 2004–05 fiscal year, no transfers shall be made pursuant to this paragraph, and of the amount that would otherwise have been transferred, one hundred forty million dollars ($140,000,000) shall instead be transferred to the Traffic Congestion Relief Fund as partial repayment of amounts owed by the General Fund pursuant to Item 2600-011-3007 of the Budget Act of 2002 (Chapter 379 of the Statutes of 2002).",
    "(E) For the 2005–06 fiscal year, no transfers shall be made pursuant to this paragraph.",
    "(F) For the 2006–07 fiscal year, the revenues estimated pursuant to this paragraph shall, notwithstanding any other provision of this paragraph or any other provision of law, be transferred and allocated as follows:",
    "(i) The first two hundred million dollars ($200,000,000) shall be transferred to the Transportation Deferred Investment Fund as partial repayment of the amounts owed by the General Fund to that fund pursuant to Section 7106.",
    "(ii) The next one hundred twenty-five million dollars ($125,000,000) shall be transferred to the Bay Area Toll Account for expenditure pursuant to Section 188.6 of the Streets and Highways Code.",
    "(iii) Of the remaining revenues, thirty-three million dollars ($33,000,000) shall be transferred to the Public Transportation Account to support appropriations from that account in the Budget Act of 2006.",
    "(iv) The remaining revenues shall be transferred to the Public Transportation Account for allocation as follows:",
    "(I) Twenty percent to the Department of Transportation for purposes of Section 99315 of the Public Utilities Code.",
    "(II) Forty percent to the Controller, for allocation pursuant to Section 99314 of the Public Utilities Code.",
    "(III) Forty percent to the Controller, for allocation pursuant to Section 99313 of the Public Utilities Code.",
    "(G) For the 2007–08 fiscal year, the first one hundred fifty-five million four hundred ninety-one thousand eight hundred thirty-seven dollars ($155,491,837) in revenue estimated pursuant to this paragraph each quarter shall, notwithstanding any other provision of this paragraph or any other provision of law, be transferred quarterly to the Mass Transportation Fund. If revenue in any quarter is less than that amount, the transfer in the subsequent quarter or quarters shall be increased so that the total transferred for the fiscal year is six hundred twenty-one million nine hundred sixty-seven thousand three hundred forty-eight dollars ($621,967,348).",
    "(H) For the 2008–09 fiscal year and every fiscal year thereafter, 50 percent of the revenue estimated pursuant to this paragraph each quarter shall, notwithstanding any other provision of this paragraph or any other provision of law, and except as provided in subparagraph (I), be transferred to the Mass Transportation Fund. Notwithstanding this requirement, for the 2008–09 fiscal year, the amount of three hundred eight million seven hundred thirty-five thousand dollars ($308,735,000) for each of the first three quarters, and the amount of one hundred fifteen million twenty-nine thousand dollars ($115,029,000) for the fourth quarter, shall be transferred to the Mass Transportation Fund. If revenue for any quarter is less than the specified amount, the transfer in the subsequent quarter or quarters shall be increased so that the total transfer for the fiscal year is one billion forty-one million two hundred thirty-four thousand dollars ($1,041,234,000).",
    "(I) For the 2009–10 to 2012–13 fiscal years, inclusive, all revenue estimated pursuant to this paragraph shall, notwithstanding any other provision of this paragraph or any other provision of law, be transferred quarterly to the Mass Transportation Fund.",
    "(2) All revenues, less refunds, derived under this part at the 43/4-percent rate, resulting from increasing, after December 31, 1989, the rate of tax imposed pursuant to the Motor Vehicle Fuel License Tax Law on motor vehicle fuel, as defined for purposes of that law, shall be transferred quarterly to the Public Transportation Account, a trust fund in the State Transportation Fund.",
    "(3) All revenues, less refunds, derived under this part at the 43/4-percent rate from the imposition of sales and use taxes on fuel, as defined for purposes of the Use Fuel Tax Law (Part 3 (commencing with Section 8601)) and the Diesel Fuel Tax Law (Part 31 (commencing with Section 60001)), shall be estimated by the California Department of Tax and Fee Administration with the concurrence of the Department of Finance, and shall be transferred quarterly to the Public Transportation Account, a trust fund in the State Transportation Fund.",
    "(4) (A) All revenues, less refunds, derived under this part from the taxes imposed pursuant to Sections 6051.2 and 6201.2 shall be transferred to the Sales Tax Account of the Local Revenue Fund for allocation to cities and counties as prescribed by statute.",
    "(B) Notwithstanding subparagraph (A), if the Director of Finance determines that the California Department of Tax and Fee Administration has allocated more revenue to the Local Revenue Fund for taxable sales that occurred during the period of July 1, 2011, through June 30, 2016, than required by subparagraph (A), the total amount of revenue credited to the Local Revenue Fund for taxable sales that occurred during the period of July 1, 2011, through June 30, 2016, for allocation to cities and counties as prescribed by statute shall be considered to have fulfilled the requirements of subparagraph (A), and an allocation adjustment for this period shall not be made.",
    "(5) All revenues, less refunds, derived from the taxes imposed pursuant to Section 35 of Article XIII of the California Constitution shall be transferred to the Public Safety Account in the Local Public Safety Fund created in Section 30051 of the Government Code for allocation to counties as prescribed by statute.",
    "(6) Notwithstanding paragraph (5), if the Director of Finance determines that the California Department of Tax and Fee Administration has allocated more revenue to the Public Safety Account for taxable sales that occurred during the period of July 1, 2011, through June 30, 2016, than required by paragraph (5), the total amount of revenue credited to the Public Safety Account for taxable sales that occurred during the period of July 1, 2011, through June 30, 2016, shall be considered to have fulfilled the requirements of paragraph (5), and an allocation adjustment for this period shall not be made.",
    "(b) The balance shall be transferred to the General Fund.",
    "(c) The estimates required by subdivision (a) shall be based on taxable transactions occurring during a calendar year, and the transfers required by subdivision (a) shall be made during the fiscal year that commences during that same calendar year. Transfers required by paragraphs (1), (2), and (3) of subdivision (a) shall be estimated by the California Department of Tax and Fee Administration, with the concurrence of the Department of Finance, and shall be made quarterly.",
    "(d) Notwithstanding the designation of the Public Transportation Account as a trust fund pursuant to subdivision (a), the Controller may use the Public Transportation Account for loans to the General Fund as provided in Sections 16310 and 16381 of the Government Code. The loans shall be repaid with interest from the General Fund at the Pooled Money Investment Account rate.",
    "(e) The Legislature may amend this section, by statute passed in each house of the Legislature by rollcall vote entered in the journal, two-thirds of the membership concurring, if the statute is consistent with, and furthers the purposes of this section."]
  -- CA:7102.1@RTC7102.1.2022553
  | .ca7102x1 =>
    ["(a) On and after April 1, 2023, and before April 1, 2024, the California Department of Tax and Fee Administration, with the concurrence of the Department of Finance, shall, on a quarterly basis, estimate the revenues, less refunds, that, if not for Section 6357.4, would have been derived under this part at the 43/4-percent rate, excluding the portion of the 43/4-percent rate that is deposited in the State Treasury and credited to the Local Revenue Fund 2011 pursuant to Section 6051.15 or 6201.15, from the imposition of sales and use taxes on fuel, as defined for purposes of the Diesel Fuel Tax Law (Part 31 (commencing with Section 60001)).",
    "(b) The Controller shall, on a quarterly basis, transfer the estimated amount from the Retail Sales Tax Fund to the Public Transportation Account, a trust fund in the State Transportation Fund.",
    "(c) The quarterly estimates required by subdivision (a) shall be based on taxable transactions from October 1, 2022, to September 30, 2023, inclusive."]
  -- CA:7103@RTC7103.20243414
  | .ca7103 =>
    ["(a) For purposes of this section:",
    "(1) “City” means a city within the geographic boundaries of a county.",
    "(2) “Confirmed historic venue” means a historic venue that has received a confirmation by the department pursuant to subdivision (g).",
    "(3) “County” means the County of Alameda, the County of Santa Clara, and the County of Los Angeles.",
    "(4) “Fund” means the Historic Venue Restoration and Resiliency Fund created pursuant to subdivision (c).",
    "(5) “Historic venue” means a venue in the state that meets all of the following criteria:",
    "(A) The venue meets any of the following criteria:",
    "(i) The venue contains a structure built before 1940.",
    "(ii) The venue contains a structure officially designated by the United States National Park Service or the United States Department of the Interior as a National Historic Landmark.",
    "(iii) The venue is located at a site continuously used for live, ticketed events for more than 50 years.",
    "(B) The venue has total fixed seating capacity of at least 15,000 people.",
    "(C) The venue hosts live entertainment or sporting events.",
    "(D) The venue is owned by a public entity.",
    "(6) “Qualified event” means a live event at a confirmed historic venue to which tickets are offered for public sale.",
    "(b) Notwithstanding any other law, a return filed with the department to report gross receipts for sales tax purposes shall, for each confirmed historic venue, segregate the taxable sales made at a qualified event on a line or a separate form, as prescribed by the department, if the place of sale in this state is on or within the real property of a confirmed historic venue on the day of a qualified event that occurred on or before June 30, 2029.",
    "(c) (1) The Historic Venue Restoration and Resiliency Fund is hereby created in the State Treasury.",
    "(2) Notwithstanding Section 13340 of the Government Code, moneys in the fund shall be continuously appropriated without regard to fiscal year and allocated pursuant to subdivisions (e) and (f).",
    "(d) (1) The department shall, for each confirmed historic venue, report the total amount of taxable sales made at a qualified event that were segregated on the returns filed for the prior fiscal year pursuant to subdivision (b) to the Department of Finance on or before November 1 of each year.",
    "(2) (A) The total taxable sales made at a qualified event that were reported pursuant to paragraph (1) shall be subject to review, which may be a review of a sample of returns, by the department for errors.",
    "(B) The department shall note any errors identified in the review and the approximate impact of those errors on the total taxable sales made at a qualified event that were in the report to the Department of Finance required by this subdivision to allow an adjusted total taxable sales amount to be determined.",
    "(e) (1) An amount equal to 5 percent of the total amount of taxable sales, or adjusted taxable sales, for the prior fiscal year reported to the Department of Finance by the department pursuant to subdivision (d) shall be included in the next annual Governor’s Budget for deposit into the fund for the Controller to allocate to cities and counties pursuant to subdivision (f).",
    "(2) (A) No later than 15 days after enactment of the annual Budget Act, the Department of Finance shall, for each confirmed historic venue located within the geographic boundaries of a city or county, report to the Controller the amounts to be allocated from the fund to each city and county.",
    "(B) The amounts to be allocated pursuant to subparagraph (A) to each city and county shall be in proportion to the taxable sales subject to subdivision (b) derived from qualified events at each confirmed historic venue identified by that city or county.",
    "(3) No later than 30 days after the enactment of the annual Budget Act, the amount appropriated by the Legislature to the Controller pursuant to this subdivision shall be transferred by the Controller to the fund.",
    "(f) (1) Beginning January 1, 2025, the Controller shall annually allocate, as promptly as feasible, the moneys in the fund to each city or county pursuant to the report required by paragraph (2) of subdivision (e).",
    "(2) (A) A city or county shall distribute funds received pursuant to this subdivision only for any of the following purposes and pursuant to subparagraph (B):",
    "(i) Capital infrastructure improvements and preservation of a confirmed historic venue.",
    "(ii) Preventive maintenance of a confirmed historic venue related to patrons safety.",
    "(iii) Technological improvements at a confirmed historic venue.",
    "(iv) Security enhancements at a confirmed historic venue.",
    "(v) Bringing a confirmed historic venue into compliance with the federal Americans with Disabilities Act of 1990 (42 U.S.C. Sec. 12101 et seq.).",
    "(vi) Energy efficiency improvements at a confirmed historic venue.",
    "(vii) Upgrades related to implementation of federal and state policies at a confirmed historic venue.",
    "(B) A city or county shall distribute funds to each confirmed historic venue within the geographic boundaries of that city or county in accordance with the amounts allocated by the Controller for that purpose pursuant to paragraph (1).",
    "(g) (1) (A) A city or county shall identify a historic venue within its jurisdiction to the department, in a form and manner prescribed by the department, for a confirmation as a historic venue.",
    "(B) (i) Subject to clause (ii), if the venue identified pursuant to subparagraph (A) is a historic venue, the department shall issue a confirmation to the city or county as promptly as feasible.",
    "(ii) The department shall not issue a confirmation pursuant to clause (i) if a city or county is currently receiving revenue transmitted pursuant to subdivision (f) with respect to the historic venue.",
    "(2) A city or county, or its designee, that receives a confirmation from the department pursuant to paragraph (1) shall, at least 10 days before a qualified event scheduled to take place at a confirmed historic venue within the geographic boundaries of that city or county, notify any retailers subject to subdivision (b) that the city or county, or its designee, knows, or has reason to know, will be making sales during that qualified event of their reporting obligation pursuant to subdivision (b).",
    "(h) On or before November 1 of each year, the department shall deliver a report to the Assembly Committee on Revenue and Taxation and the Senate Committee on Governance and Finance concerning both of the following:",
    "(1) The identity of any confirmed historic venue and the city or county that identified that venue pursuant to subdivision (g).",
    "(2) (A) The amount of revenue allocated in the preceding fiscal year pursuant to this section to a city or county with respect to each confirmed historic venue.",
    "(B) On or before September 1 of each year, the Controller shall provide to the department the information required to be included in the report pursuant to subparagraph (A).",
    "(i) This section shall remain operative only until November 1, 2030, and as of that date is repealed."]
  -- CA:7104@RTC7104.2011296274
  | .ca7104 =>
    ["(a) The Transportation Investment Fund (hereafter the fund) is hereby created in the State Treasury. Notwithstanding Section 13340 of the Government Code, the moneys in the fund are continuously appropriated without regard to fiscal years for disbursement in the manner and for the purposes set forth in this section.",
    "(b) All of the following shall occur on a quarterly basis:",
    "(1) The State Board of Equalization, in consultation with the Department of Finance, shall estimate the amount that is transferred to the General Fund under subdivision (b) of Section 7102 that is attributable to revenue collected for the sale, storage, use, or other consumption in this state of motor vehicle fuel, as defined in Section 7326.",
    "(2) The State Board of Equalization shall inform the Controller, in writing, of the amount estimated under paragraph (1).",
    "(3) Commencing with the 2003–04 fiscal year, the Controller shall transfer the amount estimated under paragraph (1) from the General Fund to the fund.",
    "(c) For each quarter during the period commencing on July 1, 2003, and ending on June 30, 2008, the Controller shall make all of the following transfers and apportionments from the funds identified for transfer under paragraph (2) of subdivision (b) in the following order:",
    "(1) To the Traffic Congestion Relief Fund created in the State Treasury by Section 14556.5 of the Government Code, the sum of one hundred sixty-nine million five hundred thousand dollars ($169,500,000), except that the transfer for the final quarter shall be ninety-three million four hundred thousand dollars ($93,400,000), for a total transfer of three billion three hundred thirteen million nine hundred thousand dollars ($3,313,900,000).",
    "(2) To the Public Transportation Account, a trust fund in the State Transportation Fund, 20 percent of the amount remaining after the transfer required under paragraph (1). Funds transferred under this paragraph shall be made available as follows:",
    "(A) To the Department of Transportation, 50 percent for purposes of subdivision (a) or (b) of Section 99315 of the Public Utilities Code, subject to appropriation by the Legislature.",
    "(B) To the Controller, 25 percent for allocation pursuant to Section 99314 of the Public Utilities Code. Funds allocated under this subparagraph shall be subject to all of the provisions governing funds allocated under Section 99314 of the Public Utilities Code. For the 2007–08 fiscal year, these funds are continuously appropriated to the Controller for purposes of this subparagraph.",
    "(C) To the Controller, 25 percent for allocation pursuant to Section 99313 of the Public Utilities Code. Funds allocated under this subparagraph shall be subject to all of the provisions governing funds allocated under Section 99313 of the Public Utilities Code. For the 2007–08 fiscal year, these funds are continuously appropriated to the Controller for purposes of this subparagraph.",
    "(3) To the Department of Transportation for expenditure for programming for transportation capital improvement projects subject to all of the provisions governing the State Transportation Improvement Program, 40 percent of the amount remaining after the transfer required under paragraph (1), except that in the 2006–07 and 2007–08 fiscal years, the transfer shall be 80 percent of the amount remaining after the transfer required under paragraph (1).",
    "(4) To the Controller for apportionment to the counties, including a city and county, 20 percent of the amount remaining after the transfer required under paragraph (1), except that in the 2006–07 and 2007–08 fiscal years, no transfer may be made under this paragraph. Funds transferred under this paragraph shall be allocated in accordance with the following formulas:",
    "(A) Seventy-five percent of the funds payable under this paragraph shall be apportioned among the counties in the proportion that the number of fee-paid and exempt vehicles that are registered in the county bears to the number of fee-paid and exempt vehicles registered in the state.",
    "(B) Twenty-five percent of the funds payable under this paragraph shall be apportioned among the counties in the proportion that the number of miles of maintained county roads in each county bears to the total number of miles of maintained county roads in the state. For the purposes of apportioning funds under this subparagraph, any roads within the boundaries of a city and county that are not state highways shall be deemed to be county roads.",
    "(5) To the Controller for apportionment to cities, including a city and county, 20 percent of the amount remaining after the transfer required under paragraph (1), except that in the 2006–07 and 2007–08 fiscal years, no transfer may be made under this paragraph. Funds transferred under this paragraph shall be apportioned among the cities in the proportion that the total population of the city bears to the total population of all the cities in the state.",
    "(d) Funds received under paragraph (4) or (5) of subdivision (c) shall be deposited as follows in order to avoid the commingling of those funds with other local funds:",
    "(1) In the case of a city, into the city account that is designated for the receipt of state funds allocated for transportation purposes.",
    "(2) In the case of a county, into the county road fund.",
    "(3) In the case of a city and county, into a local account that is designated for the receipt of state funds allocated for transportation purposes.",
    "(e) Funds allocated to a city, county, or city and county under paragraph (4) or (5) of subdivision (c) shall be used only for street and highway maintenance, rehabilitation, reconstruction, and storm damage repair. For purposes of this section, the following terms have the following meanings:",
    "(1) “Maintenance” means either or both of the following:",
    "(A) Patching.",
    "(B) Overlay and sealing.",
    "(2) “Reconstruction” includes any overlay, sealing, or widening of the roadway, if the widening is necessary to bring the roadway width to the desirable minimum width consistent with the geometric design criteria of the department for 3R (reconstruction, resurfacing, and rehabilitation) projects that are not on a freeway, but does not include widening for the purpose of increasing the traffic capacity of a street or highway.",
    "(3) “Storm damage repair” is repair or reconstruction of local streets and highways and related drainage improvements that have been damaged due to winter storms and flooding, and construction of drainage improvements to mitigate future roadway flooding and damage problems, in those jurisdictions that have been declared disaster areas by the President of the United States, where the costs of those repairs are ineligible for emergency funding with Federal Emergency Relief (ER) funds or Federal Emergency Management Administration (FEMA) funds.",
    "(f) (1) Cities and counties shall maintain their existing commitment of local funds for street and highway maintenance, rehabilitation, reconstruction, and storm damage repair in order to remain eligible for the allocation of funds pursuant to paragraph (4) or (5) of subdivision (c).",
    "(2) In order to receive any allocation pursuant to paragraph (4) or (5) of subdivision (c), the city or county shall annually expend from its general fund for street, road, and highway purposes an amount not less than the annual average of its expenditures from its general fund during the 1996–97, 1997–98, and 1998–99 fiscal years, as reported to the Controller pursuant to Section 2151 of the Streets and Highways Code. For purposes of this paragraph, in calculating a city’s or county’s annual general fund expenditures and its average general fund expenditures for the 1996–97, 1997–98, and 1998–99 fiscal years, any unrestricted funds that the city or county may expend at its discretion, including vehicle in-lieu tax revenues and revenues from fines and forfeitures, expended for street and highway purposes shall be considered expenditures from the general fund. One-time allocations that have been expended for street and highway purposes, but which may not be available on an ongoing basis, including revenue provided under the Teeter Plan Bond Law of 1994 (Chapter 6.6 (commencing with Section 54773) of Part 1 of Division 2 of Title 5 of the Government Code), may not be considered when calculating a city’s or county’s annual general fund expenditures.",
    "(3) For any city incorporated after July 1, 1996, the Controller shall calculate an annual average of expenditure for the period between July 1, 1996, and December 31, 2000, inclusive, that the city was incorporated.",
    "(4) For purposes of paragraph (2), the Controller may request fiscal data from cities and counties in addition to data provided pursuant to Section 2151, for the 1996–97, 1997–98, and 1998–99 fiscal years. Each city and county shall furnish the data to the Controller not later than 120 days after receiving the request. The Controller may withhold payment to cities and counties that do not comply with the request for information or that provide incomplete data.",
    "(5) The Controller may perform audits to ensure compliance with paragraph (2) when deemed necessary. Any city or county that has not complied with paragraph (2) shall reimburse the state for the funds it received during that fiscal year. Any funds withheld or returned as a result of a failure to comply with paragraph (2) shall be reallocated to the other counties and cities whose expenditures are in compliance.",
    "(6) If a city or county fails to comply with the requirements of paragraph (2) in a particular fiscal year, the city or county may expend during that fiscal year and the following fiscal year a total amount that is not less than the total amount required to be expended for those fiscal years for purposes of complying with paragraph (2).",
    "(7) The allocation made under paragraph (4) or (5) of subdivision (c) shall be expended not later than the end of the fiscal year following the fiscal year in which the allocation was made, and any funds not expended within that period shall be returned to the Controller and shall be reallocated to the other cities and counties pursuant to the allocation formulas set forth in paragraph (4) or (5) of subdivision (c).",
    "(g) The Los Angeles County Metropolitan Transportation Authority shall give first priority for using its share of the funds made available under subparagraphs (B) and (C) of paragraph (2) of subdivision (c) to providing the levels of bus service mandated under the consent decree entered into by the authority on October 29, 1996, in the case of Labor/Community Strategy Center, et al. v. Los Angeles County Metropolitan Transportation Authority.",
    "(h) (1) For the purpose of allocating funds under paragraph (4) or (5) of subdivision (c) to counties, cities, and a city and county, the Controller shall use the most recent population estimates prepared by the Demographic Research Unit of the Department of Finance. For a city that incorporated after January 1, 1998, that does not appear on the most recent population estimates prepared by the Demographic Research Unit, the Controller shall use the population determined for that city under Section 11005.3 of the Revenue and Taxation Code.",
    "(2) The amendments made to Section 11005.3 by the act adding this paragraph shall not apply to a population determination under paragraph (1).",
    "(i) This section shall become inoperative on the date that all encumbrances incurred for the projects funded under paragraph (3) of subdivision (c) have been liquidated or on June 30, 2008, whichever date is later, and as of the January 1 immediately following that date is repealed."]
  -- CA:7104.2@RTC7104.2.201215
  | .ca7104x2 =>
    ["(a) The Transportation Investment Fund (hereafter the fund) in the State Treasury is hereby continued in existence. All revenues transferred to the fund pursuant to Article XIXB of the California Constitution beginning with the 2008–09 fiscal year shall be available for expenditure as provided in this section. Notwithstanding Section 13340 of the Government Code or any other provision of law, moneys in the fund are continuously appropriated without regard to fiscal years for disbursement in the manner and for the purposes set forth in this section.",
    "(b) All of the following shall occur on a quarterly basis:",
    "(1) The State Board of Equalization, in consultation with the Department of Finance, shall estimate the amount that is transferred to the General Fund under subdivision (b) of Section 7102 that is attributable to revenue collected for the sale, storage, use, or other consumption in this state of motor vehicle fuel, as defined in Section 7326.",
    "(2) The State Board of Equalization shall inform the Controller, in writing, of the amount estimated under paragraph (1).",
    "(3) Commencing with the 2008–09 fiscal year, the Controller shall transfer the amount estimated under paragraph (1) from the General Fund to the fund.",
    "(c) For each quarter, commencing with the 2008–09 fiscal year, the Controller shall make all of the following transfers and apportionments from the fund:",
    "(1) To the Public Transportation Account, a trust fund in the State Transportation Fund, 20 percent of the revenues deposited in the fund. Funds transferred under this paragraph shall be made available as follows:",
    "(A) Twenty-five percent for purposes of Section 99315 of the Public Utilities Code, subject to appropriation by the Legislature.",
    "(B) Thirty-seven and one-half percent to the Controller, for allocation pursuant to Section 99314 of the Public Utilities Code. Funds allocated under this subparagraph shall be subject to all of the provisions governing funds allocated under Section 99314 of the Public Utilities Code. These funds are continuously appropriated to the Controller for purposes of this subparagraph.",
    "(C) Thirty-seven and one-half percent to the Controller, for allocation pursuant to Section 99313 of the Public Utilities Code. Funds allocated under this subparagraph shall be subject to all of the provisions governing funds allocated under Section 99313 of the Public Utilities Code. These funds are continuously appropriated to the Controller for purposes of this subparagraph.",
    "(D) Notwithstanding subparagraphs (A), (B), and (C), for the 2009–10 to 2012–13 fiscal years, inclusive, all funds transferred under this paragraph shall be made available only for purposes of Section 99315 of the Public Utilities Code, subject to appropriation by the Legislature.",
    "(2) To the Department of Transportation for expenditure for transportation capital improvement projects subject to all of the rules governing the State Transportation Improvement Program, 40 percent of the revenues deposited in the fund.",
    "(3) To the Controller for apportionment pursuant to subparagraphs (A) and (B), 40 percent of the revenues deposited in the fund.",
    "(A) Of the amount available under this paragraph, 50 percent shall be apportioned by the Controller to the counties, including a city and county, in accordance with the following formulas:",
    "(i) Seventy-five percent of the funds payable under this subparagraph shall be apportioned among the counties in the proportion that the number of fee-paid and exempt vehicles that are registered in the county bears to the number of fee-paid and exempt vehicles registered in the state.",
    "(ii) Twenty-five percent of the funds payable under this subparagraph shall be apportioned among the counties in the proportion that the number of miles of maintained county roads in each county bears to the total number of miles of maintained county roads in the state. For the purposes of apportioning funds under this subparagraph, any roads within the boundaries of a city and county that are not state highways shall be deemed to be county roads.",
    "(B) Of the amount available under this paragraph, 50 percent shall be apportioned by the Controller to cities, including a city and county, in the proportion that the total population of the city bears to the total population of all the cities in the state.",
    "(d) Funds received under subparagraph (A) or (B) of paragraph (3) of subdivision (c) shall be deposited as follows in order to avoid the commingling of those funds with other local funds:",
    "(1) In the case of a city, into the city account that is designated for the receipt of state funds allocated for transportation purposes.",
    "(2) In the case of a county, into the county road fund.",
    "(3) In the case of a city and county, into a local account that is designated for the receipt of state funds allocated for transportation purposes.",
    "(e) Funds allocated to a city, county, or city and county under subparagraph (A) or (B) of paragraph (3) of subdivision (c) shall be used only for street and highway maintenance, rehabilitation, reconstruction, and storm damage repair. For purposes of this section, the following terms have the following meanings:",
    "(1) “Maintenance” means either or both of the following:",
    "(A) Patching.",
    "(B) Overlay and sealing.",
    "(2) “Reconstruction” includes any overlay, sealing, or widening of the roadway, if the widening is necessary to bring the roadway width to the desirable minimum width consistent with the geometric design criteria of the department for 3R (reconstruction, resurfacing, and rehabilitation) projects that are not on a freeway, but does not include widening for the purpose of increasing the traffic capacity of a street or highway.",
    "(3) “Storm damage repair” is repair or reconstruction of local streets and highways and related drainage improvements that have been damaged due to winter storms and flooding, and construction of drainage improvements to mitigate future roadway flooding and damage problems, in those jurisdictions that have been declared disaster areas by the President of the United States, where the costs of those repairs are ineligible for emergency funding with Federal Emergency Relief (ER) funds or Federal Emergency Management Administration (FEMA) funds.",
    "(f) (1) Cities and counties shall maintain their existing commitment of local funds for street and highway maintenance, rehabilitation, reconstruction, and storm damage repair in order to remain eligible for the allocation of funds pursuant to subparagraph (A) or (B) of paragraph (3) of subdivision (c).",
    "(2) In order to receive any allocation pursuant to subparagraph (A) or (B) of paragraph (3) of subdivision (c), the city or county shall annually expend from its general fund for street, road, and highway purposes an amount not less than the annual average of its expenditures from its general fund during the 1996–97, 1997–98, and 1998–99 fiscal years, as reported to the Controller pursuant to Section 2151 of the Streets and Highways Code. For purposes of this paragraph, in calculating a city’s or county’s annual general fund expenditures and its average general fund expenditures for the 1996–97, 1997–98, and 1998–99 fiscal years, any unrestricted funds that the city or county may expend at its discretion, including vehicle in-lieu tax revenues and revenues from fines and forfeitures, expended for street and highway purposes shall be considered expenditures from the general fund. One-time allocations that have been expended for street and highway purposes, but which may not be available on an ongoing basis, including revenue provided under the Teeter Plan Bond Law of 1994 (Chapter 6.6 (commencing with Section 54773) of Part 1 of Division 2 of Title 5 of the Government Code), may not be considered when calculating a city’s or county’s annual general fund expenditures.",
    "(3) For any city incorporated after July 1, 1996, the Controller shall calculate an annual average of expenditure for the period between July 1, 1996, and December 31, 2000, inclusive, that the city was incorporated.",
    "(4) For purposes of paragraph (2), the Controller may request fiscal data from cities and counties in addition to data provided pursuant to Section 2151, for the 1996–97, 1997–98, and 1998–99 fiscal years. Each city and county shall furnish the data to the Controller not later than 120 days after receiving the request. The Controller may withhold payment to cities and counties that do not comply with the request for information or that provide incomplete data.",
    "(5) The Controller may perform audits to ensure compliance with paragraph (2) when deemed necessary. Any city or county that has not complied with paragraph (2) shall reimburse the state for the funds it received during that fiscal year. Any funds withheld or returned as a result of a failure to comply with paragraph (2) shall be reallocated to the other counties and cities whose expenditures are in compliance.",
    "(6) If a city or county fails to comply with the requirements of paragraph (2) in a particular fiscal year, the city or county may expend during that fiscal year and the following fiscal year a total amount that is not less than the total amount required to be expended for those fiscal years for purposes of complying with paragraph (2).",
    "(7) The allocation made under subparagraph (A) or (B) of paragraph (3) of subdivision (c) shall be expended not later than the end of the fiscal year following the fiscal year in which the allocation was made, and any funds not expended within that period shall be returned to the Controller and shall be reallocated to the other cities and counties pursuant to the allocation formulas set forth in subparagraph (A) or (B) of paragraph (3) of subdivision (c).",
    "(g) For the purpose of allocating funds under subparagraph (A) or (B) of paragraph (3) of subdivision (c) to counties, cities, and a city and county, the Controller shall use the most recent population estimates prepared by the Demographic Research Unit of the Department of Finance. For a city that incorporated after January 1, 2008, that does not appear on the most recent population estimates prepared by the Demographic Research Unit, the Controller shall use the population determined for that city under Section 11005.3.",
    "(h) (1) Notwithstanding any other law, the quarterly apportionments scheduled to be made in October 2009 and January 2010 pursuant to paragraph (3) of subdivision (c) shall be suspended and deferred until May 31, 2010.",
    "(2) For the purpose of meeting the cash obligations associated with ongoing budgeted costs, a city or county may make use of any cash balance in its city or county road fund, including that resulting from the receipt of funds pursuant to the Highway Safety, Traffic Reduction, Air Quality, and Port Security Bond Act of 2006 (Chapter 12.49 (commencing with Section 8879.20) of Division 1 of Title 2 of the Government Code (hereafter bond act)) for local street and road maintenance, during the period of this suspension, without the use of this cash being reflected as an expenditure of bond act funds, provided the cash is replaced once this suspension is repaid. Nothing in this paragraph shall change the fact that expenditures must be accrued and reflected from the appropriate funding sources for which the moneys were received and meet all requirements of those funding sources.",
    "(i) Notwithstanding any other provision of law, the Controller may use the funds in the Transportation Investment Fund for cashflow loans to the General Fund as provided in Sections 16310 and 16381 of the Government Code. Any such loan shall be exempt from paragraph (2) of subdivision (b) of Section 16310 of the Government Code. Interest shall be paid on all moneys loaned to the General Fund and shall be computed at a rate determined by the Pooled Money Investment Board to be the current earning rate of the fund from which the money is loaned. This subdivision does not authorize any transfer that would interfere with the carrying out of the object for which these funds were created."]
  -- CA:7104.3@RTC7104.3.2013359
  | .ca7104x3 =>
    ["(a) Notwithstanding any other provision of law, upon order of the Department of Finance, all or some of the state agencies collecting revenue for, or spending from, the Transportation Investment Fund shall adjust budgeting, accounting, and reporting systems and documents so that unliquidated encumbrances, payables, and other accruals are not reflected in the fund balance in the Governor’s Budget fund condition display or the fund balance in the financial statements submitted to the Controller for the budgetary-legal basis annual report.",
    "(b) For the purposes of the Governor’s Budget, the balance of cash advanced from the Transportation Investment Fund to the Transportation Revolving Account, as jointly determined by the Department of Finance and the state agencies referenced in subdivision (a), shall be deemed as resources and cash available to the Transportation Investment Fund for budgeting purposes.",
    "(c) This method shall be effective with the 2013–14 Governor’s Budget development process and may be applied to the 2011–12 data."]
  -- CA:7104.4@RTC7104.4.2015125
  | .ca7104x4 =>
    ["(a) The State Highway Account in the State Transportation Fund is the successor account to the Transportation Investment Fund.",
    "(b) All assets and liabilities of the Transportation Investment Fund shall become assets and liabilities of the State Highway Account on or before June 30, 2016."]
  -- CA:7105.1@RTC7105.1.20193210
  | .ca7105x1 =>
    ["(a) The State Highway Account in the State Transportation Fund is the successor account to the Transportation Deferred Investment Fund.",
    "(b) All assets and liabilities of the Transportation Deferred Investment Fund shall become assets and liabilities of the State Highway Account on or before January 1, 2020."]
  -- CA:7105@RTC7105.20133510
  | .ca7105 =>
    ["(a) The Transportation Deferred Investment Fund is hereby created in the State Treasury. The Transportation Deferred Investment Fund is to be considered part of the Transportation Investment Fund, except as specifically required for accounting purposes, in order to facilitate the repayment and allocation of revenues consistent with paragraph (1) of subdivision (f) of Section 1 of Article XIXB of the California Constitution as provided in this section and Section 7106.",
    "(b) Pursuant to Section 14557 of the Government Code, the transfer of revenues from the General Fund to the Transportation Investment Fund that would have otherwise been required under subdivision (a) of Section 1 of Article XIXB of the California Constitution was partially suspended for the 2003–04 fiscal year. The amount of the transfer for the 2003–04 fiscal year was two hundred eighty-nine million dollars ($289,000,000). According to the State Board of Equalization calculations, with the concurrence of the Department of Finance, the amount of the transfer suspended for the 2003–04 fiscal year was eight hundred sixty-seven million five hundred sixty-eight thousand dollars ($867,568,000). On or before June 30 of each fiscal year until June 30, 2016, the Controller shall transfer an amount from the General Fund to the Transportation Deferred Investment Fund that is equal to the minimum repayment required by Article XIXB of the California Constitution. The repayment shall also include interest calculated at the Pooled Money Investment Account rate relative to the amounts that would otherwise have been available for the transportation programs described in paragraphs (2) to (5), inclusive, of subdivision (c) of Section 7104. The amount to be repaid by June 30, 2016, from the General Fund to the Transportation Deferred Investment Fund shall be reduced by the amount of any payment made to the Transportation Deferred Investment Fund from any funding source, excluding subdivision (d). The moneys deposited in the Transportation Deferred Investment Fund pursuant to this subdivision are continuously appropriated without regard to fiscal years for disbursement in the manner and for the purposes set forth in this section.",
    "(c) The Controller, from the moneys deposited in the Transportation Deferred Investment Fund pursuant to subdivision (b) and Article XIXB of the California Constitution, shall make transfers and apportionments of those funds in the same manner and amounts that would have been made in the 2003–04 fiscal year from the Transportation Investment Fund pursuant to Section 7104, as that section read on January 1, 2003, if the transfer of funds from the General Fund to the Transportation Investment Fund had not been partially suspended for the 2003–04 fiscal year pursuant to Section 14557 of the Government Code, except that in the 2007–08 fiscal year any remaining principle or interest owed to the Public Transportation Account shall be repaid first before any other transfers are made. However, in making those transfers and apportionments, the Controller shall take into account and deduct therefrom any transfers and apportionments that were made from the Transportation Investment Fund in the 2003–04 fiscal year from funds made available pursuant to subdivision (b) of Section 14557 of the Government Code. It is the intent of the Legislature that, upon completion of the transfer of funds pursuant to subdivision (b) from the General Fund to the Transportation Deferred Investment Fund, each of the transportation programs that was to have been funded during the 2003–04 fiscal year from the Transportation Investment Fund pursuant to Section 7104 of this code shall have received the amount of funding that the program would have received in the absence of the suspension of the transfer pursuant to Section 14557 of the Government Code.",
    "(d) The interest that is to be deposited in the Transportation Deferred Investment Fund pursuant to subdivision (b) shall be allocated proportionately to each program element in paragraphs (2) to (5), inclusive, of subdivision (c) of Section 7104, based on the amount that each program did not receive in the 2003–04 fiscal year due to suspension of the transfer pursuant to Section 14557 of the Government Code.",
    "(e) Four hundred ninety-five million dollars ($495,000,000) is hereby appropriated from the General Fund to the Transportation Deferred Investment Fund for the purpose of paying a portion of the amount required to be paid pursuant to subdivision (b). The Controller shall make the payment immediately upon enactment of the statute amending this section in the 2005–06 Regular Session. Notwithstanding subdivision (c), these funds, shall be distributed as follows:",
    "(1) The first one hundred ninety-two million dollars ($192,000,000) and any interest due pursuant to this section shall remain in the Transportation Deferred Investment Fund to be used for projects in the State Transportation Improvement Program pursuant to paragraph (3) of subdivision (c) of Section 7104.",
    "(2) The next one hundred ninety-two million dollars ($192,000,000) and any interest due pursuant to this section shall be distributed to cities and counties, as follows:",
    "(A) Ninety-six million dollars ($96,000,000) and any interest due pursuant to this section shall be transferred to cities for the purposes specified in Section 7104 pursuant to the formula in paragraph (5) of subdivision (c) of that section.",
    "(B) Ninety-six million dollars ($96,000,000) and any interest due pursuant to this section shall be transferred to counties for the purposes specified in Section 7104 pursuant to the formula in paragraph (4) of subdivision (c) of that section.",
    "(3) Ninety-six million dollars ($96,000,000) and any interest due pursuant to this section shall be transferred to the Public Transportation Account for allocation pursuant to Section 99312 of the Public Utilities Code.",
    "(4) Any funds remaining following the distributions required by paragraphs (1), (2), and (3) shall be transferred to the Traffic Congestion Relief Fund, and shall be deemed to be funds received by that fund in the 2003–04 fiscal year.",
    "(f) The Legislature finds and declares that continued investment in transportation is essential for the California economy. That investment reduces traffic congestion, assists in economic development, improves the condition of local streets and roads, and provides high-quality public transportation.",
    "(g) (1) Notwithstanding any other provision of law, upon order of the Department of Finance, all or some of the state agencies collecting revenues for, or spending from, the Transportation Deferred Investment Fund shall adjust budgeting, accounting, and reporting systems and documents so that unliquidated encumbrances, payables, and other accruals are not reflected in the fund balance in the Governor’s Budget fund condition display or the fund balance in the financial statements submitted to the Controller for the budgetary-legal basis annual report.",
    "(2) For the purposes of the Governor’s Budget, the balance of cash advanced from the Transportation Deferred Investment Fund to the Transportation Revolving Account, as jointly determined by the Department of Finance and the state agencies referenced in paragraph (1), shall be deemed as resources and cash available to the Transportation Deferred Investment Fund for budgeting purposes.",
    "(3) This method shall be effective with the 2013–14 Governor’s Budget development process and may be applied to the 2011–12 data."]
  -- CA:7106@RTC7106.20071737
  | .ca7106 =>
    ["(a) Pursuant to Section 14558 of the Government Code, the transfer of revenues from the General Fund to the Transportation Investment Fund that would have otherwise been required under subdivision (a) of Section 1 of Article XIXB of the California Constitution was suspended for the 2004–05 fiscal year. According to the State Board of Equalization calculations, with the concurrence of the Department of Finance, the amount of the transfer suspended for the 2004–05 fiscal year was one billion two hundred fifty-seven million nine hundred forty-six thousand dollars ($1,257,946,000). On or before June 30 of each fiscal year until June 30, 2016, the Controller shall transfer an amount from the General Fund to the Transportation Deferred Investment Fund that is equal to the minimum repayment required by Article XIXB of the California Constitution. The repayment shall also include interest calculated at the Pooled Money Investment Account rate relative to the amounts that would otherwise have been available for the transportation programs described in paragraphs (2) to (5), inclusive, of subdivision (c) of Section 7104. The amount to be repaid by June 30, 2016, from the General Fund to the Transportation Deferred Investment Fund shall be reduced by the amount of any payment made to the Transportation Deferred Investment Fund from any funding source.",
    "(b) The money deposited in the Transportation Deferred Investment Fund pursuant to this section is continuously appropriated without regard to fiscal years for disbursement in the manner and for the purposes set forth in this section.",
    "(c) The Controller, from the money deposited in the Transportation Deferred Investment Fund pursuant to subdivision (a) and Article XIXB of the California Constitution, shall make transfers and apportionments of those funds in the same manner and amounts that would have been made in the 2004–05 fiscal year from the Transportation Investment Fund pursuant to Section 7104, as that section read on January 1, 2003, if the transfer of funds from the General Fund to the Transportation Investment Fund had not been suspended for the 2004–05 fiscal year pursuant to Section 14558 of the Government Code. It is the intent of the Legislature that upon completion of the transfer of funds pursuant to subdivision (a) from the General Fund to the Transportation Deferred Investment Fund that each of the transportation programs that was to have been funded during the 2004–05 fiscal year from the Transportation Investment Fund pursuant to Section 7104 shall have received the amount of funding that the program would have received in the absence of the suspension of the transfer pursuant to Section 14558 of the Government Code.",
    "(d) The interest that is to be deposited in the Transportation Deferred Investment Fund pursuant to subdivision (a) shall be allocated proportionately to each program element in paragraphs (2) to (5), inclusive, of subdivision (c) of Section 7104, based on the amount that each program did not receive in the 2004–05 fiscal year due to suspension of the transfer pursuant to Section 14558 of the Government Code.",
    "(e) Seven hundred twenty million dollars ($720,000,000) is hereby appropriated from the General Fund to the Transportation Deferred Investment Fund for the purpose of paying a portion of the amount required to be paid pursuant to subdivision (a). The Controller shall make the payment immediately upon enactment of the statute amending this section in the 2005–06 Regular Session. In addition, two hundred million dollars ($200,000,000) transferred to the Transportation Deferred Investment Fund pursuant to subparagraph (F) of paragraph (1) of subdivision (a) of Section 7102 shall also be available for that purpose. Notwithstanding subdivision (c), these funds, totaling nine hundred twenty million dollars ($920,000,000), shall be distributed as follows:",
    "(1) The first two hundred thirty-two million dollars ($232,000,000) and any interest due pursuant to this section shall remain in the Transportation Deferred Investment Fund to be used for projects in the State Transportation Improvement Program pursuant to paragraph (3) of subdivision (c) of Section 7104.",
    "(2) The next two hundred thirty-two million dollars ($232,000,000) and any interest due pursuant to this section shall be distributed to cities and counties, as follows:",
    "(A) One hundred sixteen million dollars ($116,000,000) and any interest due pursuant to this section shall be transferred to cities for the purposes specified in Section 7104 pursuant to the formula in paragraph (5) of subdivision (c) of that section.",
    "(B) One hundred sixteen million dollars ($116,000,000) and any interest due pursuant to this section shall be transferred to counties for the purposes specified in Section 7104 pursuant to the formula in paragraph (4) of subdivision (c) of that section.",
    "(3) One hundred sixteen million dollars ($116,000,000) and any interest due pursuant to this section shall be transferred to the Public Transportation Account for allocation pursuant to Section 99312 of the Public Utilities Code.",
    "(4) Any funds remaining following the distributions required by paragraphs (1), (2), and (3) shall be transferred to the Traffic Congestion Relief Fund, and shall be deemed to be funds received by that fund in the 2004–05 fiscal year. It is estimated that the amount to be available under this subparagraph will be three hundred fifteen million dollars ($315,000,000)."]
  -- CA:2801@RTC2801.19681293
  | .ca2801 =>
    ["It is hereby declared to be the policy of the state and the intent of this chapter to provide for:",
    "(a) The satisfaction and removal of any lien secured to any parcel of real property appearing on the current roll.",
    "(b) The payment of taxes on any parcel of real property separately from the whole assessment, if the parcel (1) is described in any duly executed and recorded deed, purchase contract, deed of trust, mortgage, or final decree of court; or (2) has a separate valuation on the current roll."]
  -- CA:2802@RTC2802.19681293
  | .ca2802 =>
    ["For the purposes of this chapter:",
    "(a) Improvements are not a parcel separate from the land on which they are situated.",
    "(b) An undivided interest is a parcel separate from the whole assessment.",
    "(c) A lien is the amount created by the assessment of personal property, or leasehold improvements, or possessory interests; or the amount levied against property by a taxing agency or revenue district when such amount is not determined by the application of a tax rate on a valuation of property. A lien includes any special assessment bond, or installment thereof, together with interest and charges authorized and accruing thereto. A lien also includes any charge of any nature whatsoever authorized by law to be levied against property by any taxing agency or revenue district."]
  -- CA:4131@RTC4131.198531649
  | .ca4131 =>
    ["It is hereby declared to be the policy of the state and the intent of this chapter to provide for:",
    "(a) The satisfaction and removal of any lien secured to any parcel of tax-defaulted property, and if the right of redemption has not been terminated, to any parcel of tax-defaulted property subject to a power of sale pursuant to Section 3691.",
    "(b) The redemption of any parcel of tax-defaulted property and, if the right of redemption has not been terminated, any parcel of tax-defaulted property subject to a power of sale pursuant to Section 3691, separately from the whole parcel which originally became tax defaulted, if the parcel sought to be redeemed (1) is described in any duly executed and recorded deed, purchase contract, deed of trust, mortgage, or final decree of court; (2) had a separate valuation on the roll of the year for which it became tax defaulted; or (3) has a separate valuation on the current roll."]
  -- CA:4132@RTC4132.19681293
  | .ca4132 =>
    ["For the purposes of this chapter:",
    "(a) Improvements are not a parcel separate from the land on which they are situated.",
    "(b) An undivided interest is a parcel separate from the whole assessment.",
    "(c) A lien is the amount created by the assessment of personal property, or leasehold improvements, or possessory interests; or the amount levied against property by a taxing agency or revenue district when such amount is not determined by the application of a tax rate on a valuation of property. A lien includes any special assessment bond, or installment thereof, together with interest and charges authorized and accruing thereto. A lien also includes any charge of any nature whatsoever authorized by law to be levied against property by any taxing agency or revenue district."]
  -- CA:2821@RTC2821.201135117
  | .ca2821 =>
    ["Any person filing an affidavit of interest may apply to the tax collector to have any parcel separately valued on the current roll for the purpose of paying taxes. A county may, upon approval of the board of supervisors, require that the applicant notify the property owner.",
    "The application shall be made during the current fiscal year, and shall set forth the fact that a duly executed and recorded deed, purchase contract, deed of trust, mortgage, or final decree of court describes the parcel sought to be separately valued. A county may, upon approval of the board of supervisors, allow these applications between July 1 and March 31.",
    "The application may request that the tax created by the assessment of personal property, or leasehold improvements, or possessory interests on the whole assessment be allowed to remain as a lien on the parcel sought to be separately valued.",
    "If any lien not determined by the application of a tax rate on a valuation of property has been levied or placed on the whole assessment, the application may be accompanied by the certification of the taxing agency or revenue district authorized by law to levy or place the lien, setting forth the specific amount of that portion of the lien levied or placed on the whole assessment which is to continue to be levied or placed on the parcel sought to be separately valued.",
    "The board of supervisors may provide that a parcel with a lien against it and other property, pursuant to the Improvement Act of 1911 (Division 7 (commencing with Section 5000) of the Streets and Highways Code) or the Improvement Bond Act of 1915 (Division 10 (commencing with Section 8500) of the Streets and Highways Code) will not be separately valued unless a request has been made to the agency levying the bond lien for a division of land and bond. A copy of the requested division of land and bond shall accompany the request for separate property tax valuation.",
    "Any separations of property pursuant to this section are for valuing property for tax purposes only, and are not intended to create a legal building site or to supersede requirements pursuant to zoning, building, lot split, or subdivision ordinances.",
    "Once created, an individual interest parcel may be entered as a separate assessment on subsequent assessment rolls until the time that ownership of the interest is conveyed or until the original applicant or his or her agent requests that the parcel be recombined.",
    "Upon authorization by ordinance by the board of supervisors, the county may charge a fee for actual costs incurred for the processing of an application for separate assessment, and the initial and ongoing costs of separate assessment, billings, and mailings. Fees shall be subject to Chapter 12.5 (commencing with Section 54985) of Part 1 of Division 2 of Title 5 of the Government Code, and may be billed separately or prior to initial separate tax bills, or both, or collected on subsequent tax bills, and shall be deposited in the county’s general fund."]
  -- CA:4151@RTC4151.198513672
  | .ca4151 =>
    ["Any person filing an affidavit of interest may apply to the tax collector to have any parcel separately valued in order that it may be redeemed under the provisions of this chapter. The tax collector may file an application to have any parcel separately valued when such application is based on the fact that the parcel sought to be separately valued is separately assessed on the current roll.",
    "The application shall set forth the fact that a duly executed and recorded deed, purchase contract, deed of trust, mortgage, or final decree of court describes the parcel sought to be separately valued.",
    "The application may request that the tax created by the assessment of personal property, or leasehold improvements, or possessory interests on the whole assessment for each of the years for which it was delinquent be allowed to remain as a lien on the parcel sought to be separately valued.",
    "If any lien not determined by the application of a tax rate on a valuation of property has been levied or placed on the whole assessment, the application may be accompanied by the certification of the taxing agency or revenue district authorized by law to levy or place the lien, setting forth the specific amount of that portion of the lien levied or placed on the whole assessment which is to continue to be levied or placed on the parcel sought to be separately valued for each of the years for which it was delinquent.",
    "Upon authorization by ordinance by the board of supervisors, the tax collector may charge an application fee for the actual cost incurred for the processing of an application for the separate valuation of any parcel for redemption under the provisions of this chapter. The fee shall be governed by the provisions of Chapter 12.5 (commencing with Section 54985) of Part 1 of Division 2 of Title 5 of the Government Code."]
  -- CA:2823@RTC2823.20092045
  | .ca2823 =>
    ["(a) The county assessor shall determine a separate valuation on the parcel, and shall determine the valuation of the remaining parcel. The sum of the valuations of the parcels shall equal their total valuation before separation.",
    "(b) A separate valuation shall not be made of any parcel covered by a subdivision map filed for record after the lien date immediately preceding the current fiscal year. However, this prohibition shall not apply in any county in which the board of supervisors provides for a separate valuation pursuant to an ordinance adopted by a majority vote of the board. In connection with the recording of a final subdivision map a segregation may nevertheless be made so as to include all of the land within the subdivision in a single parcel.",
    "(c) A separate valuation shall not be made dividing any piece of property separately assessed in the original assessment into more than four parcels. However, this prohibition shall not apply in any county in which the board of supervisors so provides in an ordinance adopted by a majority vote of the board.",
    "(d) Notwithstanding any other provision of law, a separate valuation to divide any existing residential structure into a subdivision, as defined in Section 66424 of the Government Code, shall not be made until a subdivision final map or parcel map, as described in Sections 66434 and 66445, respectively, of the Government Code has been recorded as required by law. If the requirement for a parcel map is waived pursuant to subdivision (b) of Section 66428 of the Government Code, then the assessor shall not assign any parcel numbers or prepare a separate assessment or separate valuation, unless the applicant provides a copy of the finding made by the legislative body or advisory agency, as required by that subdivision.",
    "(e) With respect to nonresidential subdivisions, without regard to the number of parcels involved, which are covered by special assessment liens the bonds for which are owned by a county, the board of supervisors of that county may authorize the county assessor, auditor, and tax collector to prorate the amounts for past due property taxes and assessment liens, plus any interest and penalties that may have accrued thereon, among the various parcels in the subdivision. Notwithstanding any other provision of law, the tax collector may then enter into an installment payment agreement with respect to the pending subdivision map and thereupon the agreement shall be deemed the equivalent of a certificate pursuant to Section 66492 of the Government Code for purposes of permitting the filing of the final map and shall be recorded together with the final map, provided that the past due property taxes, assessment liens, and the special assessment lien shall not be discharged of record by the agreement, but shall be prorated among the parcels created by the final map.",
    "(f) If the application requested that the tax created by the assessment of personal property, or leasehold improvements, or possessory interests be allowed to remain as a lien on the parcel sought to be separately valued, and the assessor determines that the value of the parcel is sufficient to secure the payment of the tax, the assessor shall set forth the value of such personal property, or leasehold improvements, or possessory interests opposite the assessor’s determination of the value of the parcel."]
  -- CA:4153@RTC4153.19681293
  | .ca4153 =>
    ["The county assessor shall determine a separate valuation on the parcel for each of the years for which it was delinquent, and shall determine the valuation of the remaining parcel for each of the years for which it was delinquent. The sum of the valuations of the parcels shall equal their total valuation before separation.",
    "If the application requested that the tax created by the assessment of personal property, or leasehold improvements, or possessory interests be allowed to remain as a lien on the parcel sought to be separately valued, and the assessor determines that the value of the parcel is sufficient to secure the payment of the tax, the assessor shall set forth the value of such personal property, or leasehold improvements, or possessory interest, for each of the years for which it was delinquent, opposite his determination of the value of the parcel."]
  -- CA:2811@RTC2811.19681293
  | .ca2811 =>
    ["Any person may apply to the tax collector to satisfy and remove any lien by paying the sum of the following:",
    "(a) The amount computed by multiplying the assessed value of the personal property, or leasehold improvements, or possessory interests by the applicable tax rate for the current year, if the lien sought to be satisfied and removed was created by a determination of the value of personal property, or leasehold improvements, or possessory interests; or the amount of the lien of the special assessment; or the amount of any other lien authorized by law to be levied against real property.",
    "(b) Delinquent penalties in an amount which bear the same proportion to the delinquent penalties in the whole assessment as the amount of the lien bears to the total taxes in the whole assessment.",
    "(c) Costs computed in the same manner as provided for the computation of delinquent penalties."]
  -- CA:2825@RTC2825.19681293
  | .ca2825 =>
    ["If the assessor has set forth the value of personal property, or leasehold improvements, or possessory interests opposite his determination of the value of the parcel, the amount due on the parcel is the sum of the following:",
    "(a) That amount computed by multiplying the assessed value of the parcel by the applicable tax rate for the current year.",
    "(b) That amount set forth in the certification of the taxing agency or revenue district as being the portion of the lien which is to continue to be levied or placed on the parcel.",
    "(c) Delinquent penalties in an amount which bears the same proportion to the delinquent penalties in the whole assessment as the amount of taxes and liens on the parcel bears to the total amount of taxes and liens levied against the whole assessment.",
    "(d) Costs computed in the same manner provided for the computation of delinquent penalties."]
  -- CA:2826@RTC2826.19681293
  | .ca2826 =>
    ["If the assessor has not set forth the value of personal property, or leasehold improvements, or possessory interests opposite his determination of the value of the parcel, the amount due on the parcel is the sum of the following:",
    "(a) The amount computed by multiplying the assessed value of the parcel by the applicable tax rate for the current year.",
    "(b) That amount of the tax on personal property, or leasehold improvements, or possessory interests computed by multiplying the assessed value by the applicable tax rate for the current year, which bears the same proportion as the value of the parcel bears to the value of the whole assessment excepting the value of such personal property, leasehold improvements, or possessory interests.",
    "(c) The amount set forth in the certification of the taxing agency or revenue district as being the portion of the lien which is to continue to be levied or placed on the parcel.",
    "(d) Delinquent penalties in an amount which bears the same proportion to the delinquent penalties in the whole assessment as the amount which is the sum of the amounts determined in (a) and in (b) and in (c) above bears to the total amount of taxes and liens levied against the whole assessment.",
    "(e) Costs computed in the same manner as provided for the computation of delinquent penalties."]
  -- CA:4141@RTC4141.19741101
  | .ca4141 =>
    ["Any person may apply to the tax collector to satisfy and remove any lien by paying the sum of the following:",
    "(a) The sum of the amounts computed by multiplying the assessed value of the personal property, or leasehold improvements, or possessory interests by the applicable tax rate for each of the years for which it was delinquent, if the lien sought to be removed was created by a determination of the value of personal property, or leasehold improvements, or possessory interests; or the sum of the amounts of the lien of the special assessment for each of the years for which it was delinquent; or the sum of the amounts of any other lien authorized by law to be levied against real property for each of the years for which it was delinquent.",
    "(b) Delinquent penalties in an amount which bear the same proportion to the delinquent penalties in the whole assessment as the amount of the lien bears to the total taxes levied in the whole assessment for each of the years for which it was delinquent.",
    "(c) Costs computed in the same manner as provided for the computation of delinquent penalties.",
    "(d) Redemption penalties computed on the amount of the lien for each of the years for which it was delinquent.",
    "(e) The redemption fee provided for in this part, if the payment of the lien satisfies and removes all taxes levied against the parcel."]
  -- CA:4154@RTC4154.198531650
  | .ca4154 =>
    ["If the assessor has set forth the value of personal property, or leasehold improvements, or possessory interests opposite his or her determination of the value of the parcel, the amount of defaulted taxes on the parcel is the sum of the following:",
    "(a) The sum of the amounts computed by multiplying the assessed value of the parcel by the applicable tax rate for each of the years for which it was delinquent.",
    "(b) The sum of the amounts set forth in the certification of the taxing agency or revenue district as being the portion of the lien for each of the years for which it was delinquent which is to continue to be levied or placed on the parcel."]
  -- CA:4155@RTC4155.19681293
  | .ca4155 =>
    ["If the assessor has not set forth the value of personal property, or leasehold improvements, or possessory interests opposite his determination of the value of the parcel, the amount of sold taxes on the parcel is the sum of the following:",
    "(a) The sum of the amounts computed by multiplying the assessed value of the parcel by the applicable tax rate for each of the years for which it was delinquent.",
    "(b) The sum of those amounts of tax on personal property, or leasehold improvements, or possesory interests computed by multiplying the assessed value by the applicable tax rate for each of the years for which it was delinquent, which bears the same proportion as the value of the parcel bears to the value of the whole assessment excepting the value of personal property, leasehold improvements, and possessory interests for each of the years for which it was delinquent.",
    "(c) The sum of the amounts set forth in the certification of the taxing agency or revenue district as being the portion of the lien for each of the years for which it was delinquent which is to continue to be levied or placed on the parcel."]
  -- CA:4156@RTC4156.198531651
  | .ca4156 =>
    ["The amount necessary to redeem the parcel is the sum of the following:",
    "(a) The amount of defaulted taxes on the parcel.",
    "(b) Delinquent penalties in an amount which bear the same proportion to the delinquent penalties in the whole assessment as the amount of taxes and liens on the parcel bears to the total amount of taxes and liens on the whole assessment, determined for each of the years for which it was delinquent.",
    "(c) Costs computed in the same manner provided for the computation of delinquent penalties.",
    "(d) Redemption penalties computed on the amount of taxes and liens levied against the parcel for each of the years for which it was delinquent.",
    "(e) The redemption fee provided for in this part."]
  -- CA:4157@RTC4157.198531652
  | .ca4157 =>
    ["The amount necessary to redeem the remaining parcel is the sum of the following:",
    "(a) The amount of defaulted taxes on the whole assessment less the amount of defaulted taxes on the parcel separately valued.",
    "(b) Delinquent penalties on the whole assessment less the amount of delinquent penalties on the parcel separately valued.",
    "(c) Costs on the whole assessment less the amount of costs on the parcel separately valued.",
    "(d) Redemption penalties computed on the amount of taxes and liens remaining on the parcel for each of the years for which it was delinquent.",
    "(e) The redemption fee provided for in this part."]
  -- CA:4102@RTC4102.199252330
  | .ca4102 =>
    ["The amount necessary to redeem shall be paid in lawful money of the United States and is the sum of the following:",
    "(a) The total amount of all prior year defaulted taxes.",
    "(b) Delinquent penalties and costs.",
    "(c) Redemption penalties.",
    "(d) A redemption fee of one dollar and fifty cents ($1.50) on each separately valued parcel tax defaulted after June 13, 1947, and prior to June 13, 1969. A redemption fee of two dollars ($2) on each separately valued parcel tax defaulted after June 12, 1969, and prior to January 1, 1979. A redemption fee of five dollars ($5) on each separately valued parcel tax defaulted after January 1, 1979, and prior to January 1, 1984, and a redemption fee of fifteen dollars ($15) on and after that date. On property tax defaulted prior to June 13, 1947, there shall be no redemption fee collected."]
  -- CA:4103@RTC4103.199680016
  | .ca4103 =>
    ["(a) Redemption penalties are the sum of the following:",
    "(1) Beginning July 1st of the year of the declaration of tax default, on the declared amount of defaulted taxes at the rate of 11/2 percent a month to the time of redemption. If the last day of any month falls on a Saturday, Sunday, or legal holiday, the additional penalty of 11/2 percent shall attach after the close of business on the next business day.",
    "(2) Beginning July 1st of each subsequent year, on the unpaid taxes for which the property would have been declared in default if there had not been a previous declaration, 11/2 percent a month to the time of redemption. If the last day of any month falls on Saturday, Sunday, or a legal holiday, the additional penalty of 11/2 percent shall attach after 5 p.m. on the next business day. If the board of supervisors, by adoption of an ordinance or resolution, closes the county’s offices for business prior to the time of delinquency on the “next business day” or for that whole day, that day shall be considered a legal holiday for purposes of this section.",
    "(b) For purposes of an administrative hearing or any claim in a bankruptcy proceeding pertaining to the property being redeemed, the assessment of penalties determined pursuant to subdivision (a) with respect to the redemption of that property constitutes the assessment of interest."]
  -- CA:3704.7@RTC3704.7.20181195
  | .ca3704x7 =>
    ["(a) In the case of a property that is the primary residence of the last known assessee, as indicated by either a valid homeowner’s exemption on file with the county assessor in the name of the last known assessee, or the fact that the mailing address for the last tax bill is the same address as the property, the tax collector or his or her agent shall, in addition to any other notice required by this chapter, make a reasonable effort to contact in person, not more than 120 days or less than 10 days prior to the date of the sale, the owner-occupant of that property. In the course of the personal contact, the tax collector, or his or her agent, shall inform the owner-occupant of the following:",
    "(1) That the property, if not redeemed, shall be offered for sale at a public auction.",
    "(2) His or her redemption rights pursuant to Part 7 (commencing with Section 4101).",
    "(b) If the personal contact described in subdivision (a) is not made after reasonable efforts, the tax collector or his or her agent shall attempt to serve written notice, no less than five days prior to the date of the sale, with respect to the fact of the sale and the requirement that the tax collector be contacted immediately with respect to redemption of the property.",
    "(c) The amount of the actual and reasonable costs incurred by the tax collector, or his or her agent, or both, in complying with the requirements of subdivisions (a) and (b), as established pursuant to the requirements of Chapter 12.5 (commencing with Section 54985) of Part 1 of Division 2 of Title 5 of the Government Code, shall be added to the required amount for redemption of the property.",
    "(d) No transfer of title shall be invalidated by reason of failure to comply with the requirements of this section.",
    "(e) If the property subject to the notice required by this section is the subject of a bankruptcy proceeding, the notice shall constitute a “notice of tax deficiency” pursuant to Section 362(b)(9)(B) of Title 11 of the United States Code."]
  -- CA:4112@RTC4112.20112082
  | .ca4112 =>
    ["(a) When tax-defaulted property subject to the notice recorded under Section 3691.4 is redeemed, the tax collector shall collect all of the following, in addition to the amount required to redeem:",
    "(1) A fee to reimburse the county for its actual and reasonable costs incurred in obtaining the names and last known mailing addresses of, and for mailing notices required by Sections 3701 and 3799 to, parties of interest as defined by Section 4675, which shall be distributed to the county general fund.",
    "(2) A fee in the amount required by Section 27361.3 of the Government Code that shall be distributed to the county recorder for the cost of recordation of a rescission of the notice, as required by subdivision (c).",
    "(3) A fee of one hundred fifty dollars ($150) if redemption is within 90 days of the proposed date for the tax sale of the redeemed property. In the case of unsold tax-defaulted properties remaining on the abstract after the tax sale, the fee shall become a part of the redemption amount and collectible whenever the property is redeemed. The fee shall be distributed to the county general fund to reimburse the county for costs incurred by the county in preparing to conduct that sale.",
    "(4) The amount described in subdivision (c) of Section 3704.7 to reimburse the county for the cost of a personal contact required by that section.",
    "(b) Notwithstanding subdivision (a), if the tax-defaulted property is redeemed prior to the proposed sale, but after the county has incurred notice or publication costs pursuant to Section 3702 or 3798 in connection with a notice of intended sale, a fee in an amount reasonably necessary to reimburse the tax collector for those costs may be collected.",
    "(c) When tax-defaulted property subject to the notice recorded under Section 3691.4 is redeemed, the notice becomes null and void and the tax collector shall execute and record with the county recorder a rescission of the notice in the form prescribed by the Controller. The rescission shall be acknowledged by the county clerk, without charge.",
    "(d) The amount of any fee imposed under paragraph (1) of subdivision (a) or subdivision (b) shall be established by the board of supervisors of the county and shall be subject to the requirements of Chapter 12.5 (commencing with Section 54985) of Part 1 of Division 2 of Title 5 of the Government Code."]
  -- CA:4114@RTC4114.1978430
  | .ca4114 =>
    ["When it can be determined from an inspection of the tax records that the tax collector has erroneously computed the amount necessary to redeem a parcel of property as to which a redemption certificate has been issued, and such error has resulted in an underpayment of the amount required to redeem such property, the amount of redemption deficiency may be collected by the tax collector, if within four years after the date of the underpayment, the tax collector sends notice of or a bill for the underpayment by registered or certified mail to the assessee of the property for the year in which the underpayment was made, at his last known address. The notice shall show:",
    "(1) That the tax collector made an unintended error in computing the amount required to redeem the property.",
    "(2) That as a result of the error, the payment made to redeem such property was insufficient to pay the amount required to redeem as specified in Section 4102.",
    "(3) In detail, the balance due.",
    "(4) A statement that if payment of the amount due is not made within 30 days following the date of this notice, the amount due will be transferred to the secured roll prepared or being prepared and will be collected like other taxes on such roll."]
  -- CA:4115@RTC4115.1978430
  | .ca4115 =>
    ["If payment of the redemption deficiency is not made within 30 days following the mailing of the notice or bill required by Section 4114, the deficiency shall be transferred to the secured roll prepared or being prepared for the assessment year in which such notice or bill is mailed to the assessee, and shall thereafter be treated and collected like other taxes on such roll; provided, however, that if prior to the date of transfer to the secured roll, with the date of entry specified thereon, the real property on which such redemption deficiency constitutes a lien has been transferred or conveyed to a bona fide purchaser for value or becomes subject to a bona fide encumbrance for value, such redemption deficiency shall not create, impose or constitute a lien on such real property but shall be transferred to the unsecured roll in the name of the assessee at the time the original insufficient payment was made and shall thereafter be treated and collected like other taxes on said roll.",
    "The entry on the roll shall be followed with “Deficiency in Redemption of Parcel Number ____ on __________, 19 _.” The foregoing entry may be made on a document separate from the roll if reference is made on the roll to the document wherein the entry is made. The delinquent tax abstract from which the redemption deficiency is transferred may, at the option of the county, serve as the separate document."]
  -- CA:4143@RTC4143.20162661
  | .ca4143 =>
    ["(a) Notwithstanding any other provision of law, in the case of a deficiency in the payment of taxes due and payable pursuant to this part, the tax collector, with the approval of the board of supervisors, may accept partial payments from the taxpayer. The partial payments shall be applied first to all penalties, interest, and costs, and the balance, if any, shall be applied to the taxes due. The difference between the amount paid by the taxpayer and the amount due shall be treated as a delinquent tax in the same manner as any other defaulted tax.",
    "(b) Partial payments made pursuant to this section shall not be deemed a redemption, a partial redemption, or an installment payment under this part and they shall not alter either the date upon which the property became tax defaulted or the date the property becomes subject to a power of sale.",
    "(c) These partial payments shall not be construed as altering the amount of defaulted taxes for purposes of publications.",
    "(d) An election may be made by the taxpayer to pay the delinquent taxes in installments under Chapter 3 (commencing with Section 4186) and, if so, the installment payment shall be based upon the balance of the redemption amount determined pursuant to this section.",
    "(e) When the taxpayer requests a partial payment, or when the tax collector receives such a payment, the tax collector shall inform the taxpayer of the provisions of subdivision (b) by return mail.",
    "(f) (1) Upon authorization by ordinance by the board of supervisors, the tax collector may charge a fee to recover the reasonable costs of instituting and maintaining a partial payment arrangement under the provisions of this chapter. The fee is a charge described in paragraph (2) of subdivision (e) of Section 1 of Article XIIIC of the California Constitution and shall be subject to the requirements of Chapter 12.5 (commencing with Section 54985) of Part 1 of Division 2 of Title 5 of the Government Code.",
    "(2) The maximum fees that the tax collector may charge under the authorization of this section shall be established in the initial authorizing ordinance and limited to cost recovery only, pursuant to Section 54985 of the Government Code. Those fees, and any subsequent changes to those fees, shall be implemented consistent with Section 54985 of the Government Code, and after at least one public meeting, at which oral and written presentations may be made, as part of a regularly scheduled meeting held by the Board of Supervisors pursuant to Section 54986 of the Government Code.",
    "(3) The ordinance authorizing the tax collector to charge a fee described in paragraph (1) shall require the fee to be paid prior to the application of any partial payments to penalties, interest, costs, and taxes due as specified in subdivision (a)."]
  -- CA:4186@RTC4186.199794611
  | .ca4186 =>
    ["As used in this chapter, “taxes” includes all taxes and assessments and annual installments of assessments charged on the roll, except for the following:",
    "(a) Special assessments pledged to the payment of debt service on bonds issued pursuant to the Improvement Bond Act of 1915 (Division 10 (commencing with Section 8500) of the Streets and Highways Code) for which the local agency has covenanted to foreclose on behalf of the bondholder pursuant to Section 8830 of the Streets and Highways Code.",
    "(b) Special taxes pledged to the payment of debt service on bonds issued pursuant to the Mello-Roos Community Facilities Act of 1982 (Chapter 2.5 (commencing with Section 53311) of Part 1 of Division 2 of Title 5 of the Government Code) for which the local agency has covenanted to foreclose on behalf of the bondholder pursuant to subdivision (b) of Section 53356.1 of the Government Code."]
  -- CA:4216@RTC4216.198531653
  | .ca4216 =>
    ["As used in this article:",
    "(a) “Redemption amount” means the total amount which would be necessary to redeem tax-defaulted property at the time an election is made to pay delinquent taxes in installments under this article.",
    "(b) “Balance of the redemption amount” is the amount equal to the difference between the redemption amount and the total of the portions previously paid which portions were paid as a part of the redemption amount."]
  -- CA:4217@RTC4217.20251742
  | .ca4217 =>
    ["(a) Any person may elect to pay delinquent taxes in installments under this article at any time prior to 5 p.m. on the last business day prior to the date when the tax collector obtains the power to sell the property, except that if payment of delinquent taxes in installments is started under this article and the amount required to be paid in any fiscal year is not paid as required by this article, payments on property that, but for the installment redemption plan, would have been subject to a power of sale pursuant to Section 3691 during the calendar year in which default on the redemption plan occurs may not again be started under this article. All other payments may be started on or after July 1 of the fiscal year commencing after the fiscal year in which default occurred.",
    "(b) (1) A person electing to pay delinquent taxes in installments may be subject to a fee for processing the person’s request.",
    "(2) The fee for payment of delinquent taxes in installments to the tax collector may be established by ordinance by the board of supervisors. The fee shall be governed by the provisions of Chapter 12.5 (commencing with Section 54985) of Part 1 of Division 2 of Title 5 of the Government Code and may be collected on the tax bill.",
    "(c) A redemption plan for which all payments due on or before January 7, 2025, have been timely made pursuant to this chapter shall not be considered in default until April 10, 2030, provided that the property that is located within a five-mile radius of the center of the Chiquita Canyon Landfill in the County of Los Angeles."]
  -- CA:4218@RTC4218.199794612
  | .ca4218 =>
    ["(a) During the time payments are made under this article:",
    "(1) The property subject to the installment plan shall not become subject to a power of sale pursuant to Section 3691.",
    "(2) The right of redemption shall not be terminated.",
    "(b) Subdivision (a) does not prohibit or delay foreclosure pursuant to Section 8830 of the Streets and Highways Code.",
    "(c) Subdivision (a) does not prohibit or delay foreclosure pursuant to Section 53356.1 of the Government Code."]
  -- CA:4220@RTC4220.1986142023
  | .ca4220 =>
    ["In each succeeding fiscal year the redemptioner shall pay all current taxes and penalties coming due in that fiscal year before the delinquency date of the last installment of current taxes.",
    "Supplemental assessment tax installments that became delinquent after April 10 shall not default the installment plan of redemption, if paid on or before June 30."]
  -- CA:4221@RTC4221.198531656
  | .ca4221 =>
    ["In each succeeding fiscal year the redemptioner shall pay, before the delinquency date of the last installment of current taxes, the sum of the following:",
    "(a) That amount which is computed to be not less than the difference between the amounts previously paid under the provisions of this article, excepting amounts paid as interest, and",
    "(1) 40 percent of the redemption amount when the payment is made during or prior to the first fiscal year following the year in which election was made to pay delinquent taxes in installments.",
    "(2) 60 percent of the redemption amount when the payment is made during or prior to the second fiscal year following the year in which election was made to pay delinquent taxes in installments.",
    "(3) 80 percent of the redemption amount when the payment is made during or prior to the third fiscal year following the year in which election was made to pay delinquent taxes in installments.",
    "(4) 100 percent of the redemption amount when the payment is made during or prior to the fourth fiscal year following the year in which election was made to pay delinquent taxes in installments.",
    "(b) On parcels tax defaulted prior to June 15, 1974, interest shall be computed at the rate of 1/2 percent per month accruing on the first day of each month following the preceding payment, on the balance of the redemption amount.",
    "(c) On parcels tax defaulted on and after June 15, 1974, interest shall be computed at the rate of 1 percent per month accruing on the first day of each month following the preceding payment, on the balance of the redemption amount.",
    "(d) On parcels tax defaulted on and after June 15, 1982, interest shall be computed at the rate of 11/2 percent per month accruing on the first day of each month following the preceding payment, on the balance of the redemption amount.",
    "Payments made under this section shall be computed and paid in the same manner as a redemption, and the receipts for those payments shall show that the payments are for the use of the real estate under this plan for payment of delinquent taxes in installments."]
  -- CA:4225@RTC4225.19391076
  | .ca4225 =>
    ["The redemption certificate for a redemption under this article shall show:",
    "(a) The amounts used to arrive at the redemption amount at the time of an election to pay delinquent taxes in installments;",
    "(b) The portions of the redemption amount and interest previously paid, including all credits allowed;",
    "(c) The portion of the redemption amount and interest required to make the redemption."]
  -- CA:4222.5@RTC4222.5.2025691
  | .ca4222x5 =>
    ["(a) Notwithstanding any other provision of this article, the tax collector of any county that is designated by the Governor to be in a state of emergency or disaster due to a major misfortune or calamity and is therefore an eligible county for tax relief, as defined in Chapter 5 (commencing with Section 194) of Part 2, may defer for a period of one year payments under an installment plan if all of the following conditions are met:",
    "(1) The installment plan was already in existence, or the taxpayer had submitted an application for the installment plan, at the time deferral is requested by the assessee or the agent of the assessee.",
    "(2) The assessee or the agent of the assessee can establish to the satisfaction of the tax collector that the assessee incurred substantial disaster damage as defined in Section 194 in connection with their property as a result of the disaster.",
    "(3) The assessee or the agent of the assessee files an application for deferral with the tax collector on or before September 1 of the following fiscal year.",
    "(4) The assessee is not receiving any other relief relating to the disaster.",
    "(b) This section does not preclude the assessment of interest in connection with the deferral of any installment payment. Any interest so assessed shall be due and payable together with the deferred installment payment."]
  -- CA:2781.5@RTC2781.5.2009852
  | .ca2781x5 =>
    ["(a) An owner of record may instruct a tax collector, by written request, to refund a replicated payment on a current assessment to the tendering party who is not an owner of record, if that tendering party is known at the time the request is made by the owner of record.",
    "(b) The request shall be submitted by the owner of record and shall satisfy both of the following requirements:",
    "(1) The request shall be certified by the owner of record as true, correct, and complete to the best of his or her knowledge.",
    "(2) The request shall be accompanied by a certified copy of a deed, judgment, or other instrument that legally verifies ownership of the property.",
    "(c) The tax collector shall not be required to make a determination as to the ownership of the property.",
    "(d) This section does not apply to any payment on a current assessment that is delinquent."]
  -- CA:2852@RTC2852.1976142
  | .ca2852 =>
    ["The procedure authorized by this chapter may be placed in effect in any county by resolution of the board of supervisors adopted on or before August 1st preceding the lien date of the taxes to which the provisions of this chapter are to apply or, at any time, by resolution of the board of supervisors, specifying the effective date, adopted pursuant to the request of the county assessor, county auditor, and county tax collector; provided, that prior to the adoption of such resolution an abstract list of all unpaid items on the delinquent rolls has been prepared and certified by the county auditor, is in use and will continue to be used by the tax collector.",
    "After adoption of the procedure authorized by this chapter, the tax collector must insert in the abstract list or prepare an abstract list of unpaid items from the secured roll each year in the manner provided in Chapter 4, Part 7, Division 1 of the Revenue and Taxation Code."]
  -- CA:2855@RTC2855.1976142
  | .ca2855 =>
    ["Annually, on or before June 1st, the auditor shall",
    "(a) Compute and enter the delinquent penalties and costs on the secured roll.",
    "(b) Charge the tax collector with the penalties and costs.",
    "(c) Deliver the secured roll duly certified to the tax collector."]
  -- CA:4377@RTC4377.199153233
  | .ca4377 =>
    ["Any delinquent tax roll and original secured roll on which it is based containing the information set forth in the abstract list may be destroyed by the county officer or officers in possession of the rolls if (a) the destruction, in all cases, has first been approved by order of the board of supervisors of the county, (b) the abstract list has first been certified as correct and complete by the county auditor, and (c) a certified, permanent record on a substitute media has been prepared in accordance with Section 26205 of the Government Code and the substitute media will be retained for at least 12 years from the date of the creation of the original document. The substitute media may also be destroyed following the expiration of the 12-year retention period.",
    "The abstract list prepared under Section 4373, or any photographic record thereof, shall be retained by the tax collector for at least two years after the time the lien has been removed."]
  -- CA:4104@RTC4104.19741101
  | .ca4104 =>
    ["If the property is not on the current roll, the tax collector may do either of the following:",
    "(a) Require that the redemptioner pay the current taxes and penalties as if the property were originally on the current roll.",
    "(b) Require the redemptioner to pay the current taxes, penalties, and costs along with the amount necessary to redeem. The tax collector shall base his computation of the amount of these taxes on the valuation furnished him by the assessor.",
    "This section is not applicable if the property is not on the current roll because of having been acquired by the state or other public agency other than by tax deed."]
  -- CA:4105.2@RTC4105.2.1987118418
  | .ca4105x2 =>
    ["When tax-defaulted property is redeemed and upon the request of the redemptioner, the tax collector shall issue a certificate of redemption. With the approval of the Controller as to form, each certificate of redemption shall show:",
    "(a) The year of default.",
    "(b) A description of the property.",
    "(c) The amounts to be paid.",
    "(d) The name of the person making the payment.",
    "(e) The date of redemption.",
    "Notwithstanding any other provisions of this code, where no physical document of the extended redemption certificate is prepared, all entries required to be made on the extended certificate shall be so stored that it can be made readily available to the public in an understandable form."]
  -- CA:4106@RTC4106.199849722
  | .ca4106 =>
    ["The certificates, with the money, shall be delivered to the tax collector and he or she shall receipt each certificate.",
    "One certificate shall be given to the person making payment and one shall remain in the tax collector’s office.",
    "Upon request of the assessor or the auditor, an additional certificate shall be made."]
  -- CA:4109@RTC4109.198531645
  | .ca4109 =>
    ["The tax collector shall note the fact and date of redemption on the margin of each delinquent roll opposite the description of the property.",
    "In the event that part of the property is redeemed, the tax collector shall also note:",
    "(a) A description of the parcel redeemed.",
    "(b) The value of the parcel redeemed.",
    "(c) The value of the remainder of the property."]
  -- CA:4109.5@RTC4109.5.19711177
  | .ca4109x5 =>
    ["If delinquent taxes are paid in installments, the tax collector may stamp or write “See Supplemental Record” on the margin of the delinquent roll, or abstract list.",
    "On a supplemental record set up by the tax collector for the purpose, he shall show the name of the person making the payments, a description of the property, the amount paid, the year or years of delinquency, and the number of the certificate of redemption, if any, issued."]
  -- CA:4108@RTC4108.199252332
  | .ca4108 =>
    ["(a) Not less than once every 12 months and on dates approved by the auditor the tax collector shall account to the auditor for all moneys collected during the preceding month under this part. On the same day he or she shall file with the auditor a statement under oath showing that all money collected by him or her has been paid as required by law.",
    "(b) Not less than once every 12 months and on dates approved by the auditor, the tax collector shall file with the auditor a statement under oath within six months after the close of each month’s business showing an itemized account of all his or her transactions and receipts under this part including the amount collected for each fund or district extended on the roll for such month.",
    "The amounts charged to the tax collector shall be reduced accordingly."]
  -- CA:4108.5@RTC4108.5.1993609
  | .ca4108x5 =>
    ["(a) The records and accounts of the tax collector pursuant to this part shall be audited at least once each three years.",
    "(b) This section shall become inoperative on July 1, 1993, and shall remain inoperative until July 1, 1994, on which date this section shall become operative."]
  -- CA:3691@RTC3691.20181192
  | .ca3691 =>
    ["(a) (1) (A) Five years or more, or three years or more in the case of nonresidential commercial property, after the property has become tax defaulted, the tax collector shall have the power to sell and shall attempt to sell in accordance with Section 3692 all or any portion of tax-defaulted property that has not been redeemed, without regard to the boundaries of the parcels, as provided in this chapter, unless by other provisions of law the property is not subject to sale. Any person, regardless of any prior or existing lien on, claim to, or interest in, the property, may purchase at the sale. In the case of tax-defaulted property that has been damaged by a disaster in an area declared to be a disaster area by local, state, or federal officials and whose damage has not been substantially repaired, the five-year period set forth in this subdivision shall be tolled until five years have elapsed from the date the damage to the property was incurred.",
    "(B) A county may elect, by an ordinance or resolution adopted by a majority vote of its entire governing body, to adopt conditions and procedures for the delay of sale of properties as described in subparagraph (A) that it finds may be eligible to file a property tax postponement claim with the State Controller prior to January 1, 2017, and may cancel any delinquent penalties, costs, fees, and interest associated with these properties.",
    "(C) A county may elect, by an ordinance or resolution adopted by a majority vote of its entire governing body, to have the five-year time period described in subparagraph (A) apply to tax-defaulted nonresidential commercial property.",
    "(D) For purposes of this subdivision, “nonresidential commercial property” means all property except the following:",
    "(i) A constructed single-family or multifamily unit that is intended to be used primarily as a permanent residence, is used primarily as a permanent residence, or that is zoned as a residence, and the land on which that unit is constructed.",
    "(ii) Real property that is used and zoned for producing commercial agricultural commodities.",
    "(2) When a part of a tax-defaulted parcel is sold, the balance continues subject to redemption and shall be separately valued for the purpose of redemption in the manner provided by Chapter 2 (commencing with Section 4131) of Part 7.",
    "(3) (A) The tax collector shall provide notice of an intended sale under this subdivision in the manner prescribed by Sections 3704 and 3704.5 and any other applicable statute. If the intended sale is of nonresidential commercial property that has been tax-defaulted for fewer than five years, all of the following apply:",
    "(i) On or before the notice date, the tax collector shall also mail, in the manner specified in paragraph (1) of subdivision (c) of Section 2924b of the Civil Code, notice containing any information contained in the publication required under Sections 3704 and 3704.5 to, as applicable, all of the following:",
    "(I) The parties specified in paragraph (2) of subdivision (c) of Section 2924b of the Civil Code.",
    "(II) Each taxing agency specified in paragraph (3) of subdivision (c) of Section 2924b of the Civil Code.",
    "(III) Any beneficiary of a deed of trust or a mortgagee of any mortgage recorded against the nonresidential commercial property, and any assignee or vendee of these beneficiaries or mortgagees.",
    "(ii) For purposes of this paragraph:",
    "(I) “Notice date” means a date not less than 45 days nor more than 120 days before an intended sale or not less than 45 days nor more than 120 days before the date upon which the property may be sold.",
    "(II) “Recording date of the notice of default” as used in subdivision (c) of Section 2924b of the Civil Code means a date that is 30 days before the notice date.",
    "(III) “Deed of trust or mortgage being foreclosed” as used in subdivision (c) of Section 2924b of the Civil Code means the defaulted tax lien.",
    "(B) If the property subject to the notice required by this paragraph is the subject of a bankruptcy proceeding, the notice shall constitute a “notice of tax deficiency” pursuant to Section 362(b)(9)(B) of Title 11 of the United States Code.",
    "(b) (1) (A) Three years or more after the property has become tax defaulted and a request has been made by a city, county, city and county, or nonprofit organization pursuant to Section 3692.4, or a request has been made by a person or entity that has recorded a nuisance abatement lien on that property, to offer that property at the next scheduled tax sale, the tax collector shall have the power to sell and may sell all or any portion of tax-defaulted property that has not been redeemed, without regard to the boundaries of parcels, as provided in this chapter at the next scheduled tax sale, unless by other provisions of law the property is not subject to sale. Any person, regardless of any prior or existing lien on, claim to, or interest in, the property, may purchase at the sale.",
    "(B) When a part of a tax-defaulted parcel is sold, the balance continues subject to redemption and shall be separately valued for the purpose of redemption in the manner provided by Chapter 2 (commencing with Section 4131) of Part 7.",
    "(2) Before the tax collector sells vacant residential developed property pursuant to this subdivision, actual notice, by certified mail, shall be provided to the property owner, if the property owner’s identity can be determined from the county assessor’s or county recorder’s records. The tax collector’s power of sale shall not be affected by the failure of the property owner to receive notice.",
    "(3) Before the tax collector sells vacant residential developed property pursuant to this subdivision, notice of the sale shall be given in the manner specified by Section 3704.7.",
    "(c) The amendments made to this section by the act adding this subdivision apply to property that becomes tax defaulted on or after January 1, 2005."]
  -- CA:3691.1@RTC3691.1.20181193
  | .ca3691x1 =>
    ["(a) The tax collector shall execute a notice whenever a parcel becomes subject to the power of sale set forth in Section 3691 on a form prescribed by the Controller. The county clerk shall take acknowledgment of the notice without charge.",
    "(b) If the property subject to the notice required by this section is the subject of a bankruptcy proceeding, the notice shall constitute a “notice of tax deficiency” pursuant to Section 362(b)(9)(B) of Title 11 of the United States Code."]
  -- CA:3691.2@RTC3691.2.20049444.5
  | .ca3691x2 =>
    ["The notice shall specify:",
    "(a) A statement that five years or more have elapsed since the taxes or assessments on the parcel were declared in default; that three years or more in the case of nonresidential commercial property, as defined in Section 3691, have elapsed since the taxes or assessments on the parcel were declared in default; or that, pursuant to Section 3692.4, three years or more have elapsed and a request has been made by a city, county, city and county, or nonprofit organization to offer that property at the next scheduled public auction.",
    "(b) That the property was duly assessed for taxation and the tax legally levied.",
    "(c) That the property is subject to sale for nonpayment of taxes.",
    "(d) The amount of taxes originally declared to be in default, unless there has been a partial cancellation of taxes, a redemption from a portion thereof, or a correction under Sections 4831.5 and 4876.5, in any of which events, the amount shall be the balance remaining.",
    "(e) A metes and bounds or lot-block-tract description of the property."]
  -- CA:3692.4@RTC3692.4.20096327
  | .ca3692x4 =>
    ["(a) Notwithstanding any other provision of law, any county, city, city and county, or any nonprofit organization as defined in Section 3772.5, may request the tax collector to bring to the next scheduled public auction any residential real property that meets all of the following requirements:",
    "(1) The property taxes have been delinquent for at least three years.",
    "(2) The real property will serve the public benefit of providing housing directly related to low-income persons.",
    "(3) The real property is not occupied by the owner as his or her principal place of residence.",
    "(b) Every request submitted to the tax collector shall include the following:",
    "(1) A formal resolution of the governing board of the county, city, city and county, or nonprofit organization, requesting the accelerated auction of the real property and stating the public benefit.",
    "(2) A written plan for the development, rehabilitation, or proposed use of the real property and how low-income persons will be served.",
    "(c) Upon receiving a request as provided by this section, the tax collector shall include the real property in the next scheduled public auction.",
    "(d) (1) If the real property is acquired by a nonprofit organization at auction, a deed restriction shall be placed on the real property, requiring the real property to be used for low-income housing for a period of at least 30 years.",
    "(2) (A) In lieu of the 30-year restriction required by paragraph (1), the deed may provide for equity sharing upon resale, if the real property is a single-family home that will be sold by the nonprofit organization to a low-income owner-occupant.",
    "(B) To the extent not in conflict with another public funding source or law, all of the following shall apply to an equity-sharing agreement provided for by the deed:",
    "(i) Upon resale by an owner-occupant of the home, the owner-occupant of the home shall retain the market value of any improvements, the downpayment, and his or her proportionate share of appreciation. The nonprofit organization shall recapture any initial subsidy and its proportionate share of appreciation, which shall then be used for the purpose of providing financial assistance to low-income homebuyers.",
    "(ii) For purposes of this subdivision, the initial subsidy shall be equal to the fair market value of the home at the time of initial sale to the low-income owner-occupant minus the initial sale price to the low-income owner-occupant, plus the amount of any downpayment assistance or mortgage assistance. If upon resale by the owner-occupant the market value is lower than the initial market value, then the value at the time of the resale shall be used as the initial market value.",
    "(iii) For purposes of this subdivision, the nonprofit organization’s proportionate share of appreciation shall be equal to the ratio of the initial subsidy to the fair market value of the home at the time of initial sale.",
    "(e) This section may not be construed to preclude the application, to the real property or the current owners of that property, of any other provision of law not in conflict with this section."]
  -- CA:3772.5@RTC3772.5.199983173
  | .ca3772x5 =>
    ["For purposes of this chapter:",
    "(a) “Low-income persons” means persons and families of low or moderate income, as defined by Section 50093 of the Health and Safety Code.",
    "(b) “Nonprofit organization” means a nonprofit organization incorporated pursuant to Part 2 (commencing with Section 5110) of Division 2 of Title 1 of the Corporations Code for the purpose of acquisition of either of the following:",
    "(1) Single-family or multifamily dwellings for rehabilitation and sale or rent to low-income persons, or for other use to serve low-income persons.",
    "(2) Vacant land for construction of residential dwellings and subsequent sale or rent to low-income persons, for other use to serve low-income persons, or for dedication of that vacant land to public use.",
    "(c) “Rehabilitation” means repairs and improvements to a substandard building, as defined in Section 17920.3 of the Health and Safety Code, necessary to make it a building that is not a substandard building."]
  -- CA:3351@RTC3351.20044076
  | .ca3351 =>
    ["(a) Annually, on or before June 8, the tax collector shall publish a notice of impending default for failure to pay taxes on real property, except tax-defaulted property and possessory interests, the taxes, assessments, penalties, and costs on which will have not been fully paid by the close of business on June 30, or the next business day if June 30 falls on a Saturday, Sunday, or a legal holiday.",
    "(b) If the tax collector sends reminder notices prior to the close of the fiscal year and annually sends a redemption notice of prior year due taxes, the notice required by subdivision (a) shall only include properties that have been tax-delinquent for three or more years and for which the latest reminder notice or redemption notice was returned to the tax collector as undeliverable."]
  -- CA:3352@RTC3352.198498811
  | .ca3352 =>
    ["The notice shall be in the form of an affidavit and shall show:",
    "(a) That unless paid, the amount due shall be in default.",
    "(b) The time at which the default will occur by operation of law.",
    "(c) The fact that if tax defaulted, the real property may be redeemed by the payment of the amount of defaulted taxes together with such additional penalties and fees as prescribed by law, or that the real property may be redeemed under an installment plan of redemption.",
    "(d) The fact that tax-defaulted real property will be subsequently sold in satisfaction of the tax lien unless that property is redeemed or an installment plan of redemption is initiated and maintained.",
    "(e) The fact that a publication of a detailed listing of all real property which is tax defaulted will be initiated on or before September 8th, unless that property is sooner redeemed."]
  -- CA:3371@RTC3371.20031995
  | .ca3371 =>
    ["(a) Annually, on or before September 8, the tax collector shall publish the affidavit that the real property on which the taxes, assessments, penalties, and costs had not been fully paid are in default, together with a list of all that real property. However, in any county that mails delinquent notices to the assessees of record before June 30, the tax collector shall publish the affidavit and list of all that real property on or before September 8 of the year following the date of default.",
    "(b) If the tax collector sends reminder notices prior to the close of the fiscal year and annually sends a redemption notice of prior year due taxes, the delinquent notice described in subdivision (a) may be published only for those properties that have been tax-delinquent for three or more years and for which the latest reminder notice or redemption notice was returned to the tax collector as undeliverable."]
  -- CA:3372@RTC3372.20073406
  | .ca3372 =>
    ["The notice shall show:",
    "(a) The affidavit of tax default.",
    "(b) The fact that the real property may be redeemed by the payment of the amount of defaulted taxes together with those additional penalties and fees as prescribed by law, or that the real property may be redeemed under an installment plan of redemption.",
    "(c) The official who will furnish all information concerning redemption.",
    "(d) The following information relating to each assessment of tax-defaulted property:",
    "(1) The name of the assessee, and where there is more than one valuation the name of the assessee need be listed only once. For the purposes of this section, the name of the assessee may be the name of the assessee as shown on the current roll.",
    "(2) The description of the property.",
    "(3) The total amount necessary to redeem the property as of the date specified in the publication.",
    "This information required to be published is the “published delinquent list.” If any tax-defaulted property is redeemed, the information relating to the property may be omitted from any publication."]
  -- CA:3361@RTC3361.20049441.5
  | .ca3361 =>
    ["Annually, on or before June 8th, the tax collector shall publish a notice of power and intent to sell all property that will be tax defaulted for one of the following:",
    "(a) Five years or more on the date specified.",
    "(b) Three or more years on the date specified in the case of residential real property that could serve the public benefit by providing housing or services directly related to low-income persons, for which a request has been made by a city, county, city and county, or nonprofit organization, pursuant to Section 3692.4, to offer that property at the next scheduled public auction.",
    "(c) Three years or more in the case of nonresidential commercial property, as defined in Section 3691, in an applicable county, on the date specified."]
  -- CA:3362@RTC3362.20073405
  | .ca3362 =>
    ["The published notice shall show:",
    "(a) The date of the notice.",
    "(b) (1) That on July 1, five years or more will have elapsed since the property became tax defaulted; or",
    "(2) That, on July 1, three years or more in the case of nonresidential commercial property, as defined in Section 3691, in an applicable county will have elapsed since the property became tax defaulted; or",
    "(3) That, on July 1, in the case of real property that could serve the public benefit by providing housing or services directly related to low-income persons, three years or more have elapsed, and a request has been made by a city, county, city and county, or nonprofit organization, pursuant to Section 3692.4, to offer that property at the next scheduled public auction.",
    "(c) That, unless sooner redeemed or an installment plan of redemption is initiated, the property will be sold.",
    "(d) That the power to sell for nonpayment of taxes arises if the property remains tax defaulted at 12:01 a.m. on July 1.",
    "(e) That if the property is sold for nonpayment of taxes the right of redemption will terminate.",
    "(f) The official who will furnish all information concerning redemption.",
    "(g) The fiscal year for which the defaulted taxes were levied.",
    "(h) A description of the property. The assessments contained in this notice shall be numbered in ascending numerical order.",
    "(i) The amount necessary to redeem the property as of the date specified in the publication opposite the description of the property.",
    "(j) The name of the assessee on the current roll.",
    "(k) The street address of the property, if any, shown on the county assessment records."]
  -- CA:3363@RTC3363.1967894
  | .ca3363 =>
    ["Except as provided in Article 1.8 (commencing with Section 3381) of this chapter, the publication shall be made pursuant to Section 6063 of the Government Code in the county. If no newspaper of general circulation is published in the county, the publication shall be made by posting in three public places in the county.",
    "The cost of publication shall be at no more than the rate fixed by the board of supervisors for other county advertising."]
  -- CA:3373@RTC3373.1967894
  | .ca3373 =>
    ["Except as provided in Article 1.8 (commencing with Section 3381), the publication shall be made pursuant to Section 6063 of the Government Code in the county. If no newspaper of general circulation is published in the county, the publication shall be made by posting in three public places in the county.",
    "The cost of publication shall be at no more than the rate fixed by the board of supervisors for other county advertising."]
  -- CA:3381@RTC3381.201670320
  | .ca3381 =>
    ["(a) In each county where the tax collector or, if the county is a chartered county, the board of supervisors determines that the public interest, convenience and necessity require the local publication of the delinquent list required by Section 3371, or the published notice of power and intent to sell required by Section 3361, in order to afford adequate notice, all items required to be published shall be published as provided in this article.",
    "(b) After the determination, the tax collector or, if the county is a chartered county, the board of supervisors shall divide and distribute the items to be published and cause the same to be published either within (1) the municipal corporations, (2) the elementary, high school, or junior college districts, (3) the supervisorial districts, (4) public notice districts described in Chapter 1.1 (commencing with Section 6080) of Division 7 of Title 1 of the Government Code, (5) tax districts, areas included in map books, or tax code areas, or (6) by any annexation or annexations of same, or any combination of same, or any combination of those districts, annexations, areas included in map books, and tax code areas, within the county as they shall determine most likely to afford adequate notice to owners of the property.",
    "(c) Except as provided in this article, the publication shall be in the same manner as provided in Article 1.7 (commencing with Section 3371).",
    "(d) The publication provided for in this article shall be made once a week for two successive weeks in a newspaper or newspapers of general circulation. The publication shall be made in a newspaper published not less frequently than once a week."]
  -- CA:3382@RTC3382.198531622
  | .ca3382 =>
    ["Annually, the board of supervisors shall let the contracts for publication of the published delinquent list, or the published notice of power and intent to sell, and shall determine the rate to be paid for those publications or any portions thereof.",
    "The publication rate shall be based on a common denominator of measurement for all newspapers and may be graduated according to circulation."]
  -- CA:3385@RTC3385.1967894
  | .ca3385 =>
    ["In ordering mailing of a copy of items delinquent, the board of supervisors may do either of the following:",
    "(a) Authorize the tax collector to perform the mailing.",
    "(b) Include, or authorize the inclusion of the mailing as an item in the contracts for publication of the published delinquent list."]
  -- CA:3702@RTC3702.201670321
  | .ca3702 =>
    ["(a) The tax collector shall publish the notice of intended sale once a week for three successive weeks in a newspaper of general circulation published in the county seat and in a newspaper of general circulation published in the public notice district in which the property is situated. If the same newspaper of general circulation is published in both the county seat and in the public notice district, or if the publication of the notice of sale is made in a newspaper which is determined pursuant to Section 3381 as most likely to afford adequate notice of the sale, a publication in that newspaper shall satisfy the requirements for publication set forth in this section. If there is no newspaper published in the county seat or in the public notice district, then publication in the location in which there is no newspaper may be made by posting notice in three public places in the county seat. The publication shall be started not less than 21 days prior to the date of the sale.",
    "(b) For the purposes of this section, publication of notice in a public notice district is governed by Chapter 1.1 (commencing with Section 6080) of Division 7 of Title 1 of the Government Code."]
  -- CA:3365@RTC3365.20181191
  | .ca3365 =>
    ["(a) After the first publication of the notice and not less than 21 days nor more than 35 days before July 1, the tax collector shall send by registered mail to the last assessee of the tax-defaulted property at his or her last known address a notice of default and power to sell the property for nonpayment of taxes. The tax collector shall make a reasonable effort to ascertain the address of the last assessee of the tax-defaulted property, including, but not limited to, an examination of the assessment of this property on the rolls beginning with the year of delinquency to and including that of the last equalized roll, an examination of the most recent telephone books in the county in which the tax-defaulted property is located, and an examination of the telephone book covering the area of the last known address of the last assessee.",
    "(b) Any failure of the tax collector to make a reasonable effort to ascertain the address of the last assessee as required by this section shall not affect the validity of any subsequent sale to satisfy the lien of unpaid taxes.",
    "(c) If the property subject to the notice required by this section is the subject of a bankruptcy proceeding, the notice shall constitute a “notice of tax deficiency” pursuant to Section 362(b)(9)(B) of Title 11 of the United States Code."]
  -- CA:3701@RTC3701.20181194
  | .ca3701 =>
    ["(a) Not less than 45 days nor more than 120 days before the proposed sale, the tax collector shall send notice of the proposed sale by certified mail with return receipt requested to the last known mailing address, if available, of parties of interest, as defined in Section 4675. The notice shall state the date, time, and place of the proposed sale, the amount required to redeem the property, and the fact that the property may be redeemed up to the close of business on the last business day prior to the date of the sale, and information regarding the rights of parties of interest to claim excess proceeds, as defined in Section 4674, if the property is sold and excess proceeds result from that sale.",
    "(b) The tax collector shall make a reasonable effort to obtain the name and last known mailing address of parties of interest.",
    "(c) The validity of any sale under this chapter shall not be affected if the tax collector’s reasonable effort fails to disclose the name and last known mailing address of parties of interest or if a party of interest does not receive the mailed notice.",
    "(d) If the property subject to the notice required by this section is the subject of a bankruptcy proceeding, the notice shall constitute a “notice of tax deficiency” pursuant to Section 362(b)(9)(B) of Title 11 of the United States Code."]
  -- CA:3704@RTC3704.200419421
  | .ca3704 =>
    ["The notice of intended sale shall include all of the following:",
    "(a) The date, time, and place of the intended sale, including the electronic address if the intended sale is by public auction via the Internet or other electronic media.",
    "(b) The locations of computer workstations that are available to the public and instructions on accessing the public auction and submitting bids if the intended sale is conducted via the Internet or other electronic media.",
    "(c) A description of the property to be sold.",
    "(d) The name of the last assessee of the property.",
    "(e) The minimum acceptable bid of the property to be sold.",
    "(f) A statement that if the property is not redeemed before the close of business on the last business day prior to the date of the sale, the right of redemption will cease.",
    "(g) A statement that if the property is sold, parties of interest, as defined in Section 4675, have the right to file a claim with the county for any proceeds from the sale which are in excess of the liens and costs required to be paid from the proceeds.",
    "(h) A statement that if excess proceeds result from the sale, notice will be given to parties of interest, pursuant to law.",
    "(i) A statement that if the parcel remains unsold after the tax sale, the date, time, and location of any subsequent sale.",
    "(j) If applicable, that a deposit is required as a condition to submit bids on the property.",
    "(k) If applicable, a statement that, for any property purchased by a credit transaction, the right of redemption will revive if full payment is not received by the tax collector prior to the close of business on the date, as specified by the tax collector under Section 3693.1, that full payment is due."]
  -- CA:3799@RTC3799.198531637
  | .ca3799 =>
    ["The tax collector shall mail a copy of the notice not less than 45 nor more than 60 days prior to the effective date of the agreement, by registered mail to the last assessee of each portion of the property and to parties of interest, as defined in Section 4675, at their last known address.",
    "To ascertain the address of the last assessee of the property an examination shall be made of the assessment of this property on the rolls beginning with the year of delinquency to and including that of the last equalized roll. The tax collector shall make reasonable efforts to ascertain the identity and address of parties of interest.",
    "It is not necessary to mail a copy of the notice to any party who files with the tax collector a written acknowledgment of receipt of a copy of the notice or a waiver of the notice. The validity of any sale under this chapter shall not be affected if the tax collector’s reasonable effort fails to disclose the name and last known mailing address of parties of interest or if a party of interest does not receive mailed notice."]
  -- CA:3375@RTC3375.201470319
  | .ca3375 =>
    ["The county tax collector or assessor, whichever is applicable, shall notify the Controller within 60 days, in the manner as the Controller shall direct, of all property subject to a “Notice of Lien for Postponed Property Taxes” recorded pursuant to Section 16182 of the Government Code and for which notice of any of the following has been expeditiously processed:",
    "(a) Becomes tax defaulted subsequent to the date of entry on the secured roll of the information required by subdivision (a) of Section 2514; or",
    "(b) The claimant of which transfers ownership or changes his or her mailing address, and the property is a residential property; or",
    "(c) The claimant of which has been determined to be deceased."]
  -- CA:3376@RTC3376.201470320
  | .ca3376 =>
    ["(a) Upon request of the tax collector, the Controller shall provide to the tax collector information that is required for the preparation and enforcement of the sale of property under Part 6 (commencing with Section 3351) of Division 1. This information may include social security numbers.",
    "(b) The tax collector or his or her designee shall certify, under penalty of perjury, to the Controller, that the information requested pursuant to subdivision (a) is required for the purposes specified in subdivision (a).",
    "(c) Any information provided to the tax collector pursuant subdivision (a) is not a public record and is not open to public inspection.",
    "(d) In the event of a tax-defaulted property sale, the tax collector or assessor shall include the outstanding balance of the property tax postponement loan in the minimum bid. Should the property fail to receive the minimum bid, and the minimum bid is reduced, all moneys paid to the Controller’s office and county tax collector shall be a proportionate allocation of the total moneys owed."]
  -- CA:3452@RTC3452.198498833
  | .ca3452 =>
    ["The acceptance of negotiable paper constitutes payment for tax-defaulted property and tax-defaulted property sold at public auction as of the date of acceptance when, but not before, the negotiable paper is duly paid.",
    "When negotiable paper is so accepted, the deed to the property so purchased shall not be delivered until that negotiable paper is duly paid."]
  -- CA:3456@RTC3456.200419411
  | .ca3456 =>
    ["(a) If any part of a bid that was accepted by the tax collector is not paid when due, the county shall have a claim against the bidder for the actual cost of the sale. Immediately upon becoming past due, the tax collector shall notify the bidder by certified mail, which notice shall include all of the following:",
    "(1) That his or her bid has been voided because of the delinquent payment.",
    "(2) The amount of the county’s claim against the bidder.",
    "(3) That the amount of the claim will be deducted from any deposit submitted by the bidder and that any remaining amount of the deposit is forfeited.",
    "(b) If a bidder does not pay the claim arising under subdivision (a) within 30 days after the notice is sent, both of the following apply:",
    "(1) The county may utilize any means authorized by law to collect the claim, including, but not limited to, transferring the amount of the claim to the unsecured roll.",
    "(2) The tax collector may prohibit the bidder from bidding on sales made pursuant to this chapter for up to five years."]
  -- CA:3441@RTC3441.198498824
  | .ca3441 =>
    ["Every person who does any act tending permanently to impair the value of tax-defaulted property is guilty of a misdemeanor and is liable for any damages sustained by the county or public agency because of his or her act. Those acts include, but are not limited to, the removal, destruction, or cutting of any improvements or timber. On request of the tax collector of the county where any part of the property is located, the district attorney of the same county shall:",
    "(a) Prosecute for the commission of the misdemeanor.",
    "(b) In the name of the people, sue for damages sustained by the county."]
end TaxLaw.StateProcedureRetailActRemediesLaw
