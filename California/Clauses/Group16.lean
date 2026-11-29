import California.Snapshot
import California.Reading

namespace California.Statute
open Code
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def clause3200 : Clause snapshot :=
  ⟨(136, 12), "RTC30211.2004829", 1, "Any person seeking to be relieved of the penalty shall file with the board a signed statement setting forth the facts upon which he or she bases the claim for relief. Any person who signs a statement pursuant to this section that asserts the truth of any material matter that he or she knows to be false is guilty of a misdemeanor punishable by imprisonment of up to one year in the county jail, or a fine of ",
   .amount "not more than" 1000, ", or both the imprisonment and the fine.", by rfl⟩
def clause3201 : Clause snapshot :=
  ⟨(136, 23), "RTC30242.19591040", 0, "If the amount of the tax, interest, and penalty specified in the jeopardy determination is not paid ",
   .deadline false 10, " service upon the person of notice of the determination, the determination becomes final, unless a petition for redetermination is filed within the 10 days, and the delinquency penalty and interest provided in Article 6 of this chapter shall attach to the amount specified.", by rfl⟩
def clause3202 : Clause snapshot :=
  ⟨(137, 0), "RTC30243.202449939", 0, "The person against whom a jeopardy determination is made may petition for the redetermination thereof pursuant to Article 5 of this chapter. They shall, however, file the petition for redetermination with the department ",
   .deadline false 10, " the service upon them of notice of the determination. The person shall at the time of filing the petition for redetermination deposit with the department such security as it may deem necessary to insure compliance with this part. The security may be sold by the department at public sale if it becomes necessary in order to recover any amount due under this part. Notice of the sale may be served upon the person who deposited the security in the same manner as prescribed for service of notice by Section 30206. Upon any such sale, the surplus, if any, above the amount due under\n\t\t\t\t  this part shall be returned to the person who deposited the security.", by rfl⟩
def clause3203 : Clause snapshot :=
  ⟨(137, 1), "RTC30243.5.1977329", 5, "The application shall be filed ",
   .deadline false 30, " service of the notice of jeopardy determination and shall be in writing and state the specific factual and legal grounds upon which it is founded. No security need be posted to file the application and to obtain this hearing. However, if the person does not deposit within the 10-day period prescribed in Section 30243, such security as the board may deem necessary to ensure compliance with this part, the filing of the application shall not operate as a stay of collection activities, except sale of property seized after issuance of the jeopardy determination. Upon a showing of good cause for failure to file a timely application for administrative hearing, the board\n\t\t\t\t\t\tmay allow a filing of the application and grant the person an administrative hearing. The filing of an application pursuant to this section shall not affect provisions of Section 30242 relating to the finality date of the determination or to penalty or interest.", by rfl⟩
def clause3204 : Clause snapshot :=
  ⟨(137, 3), "RTC30261.1982454169", 0, "Any person against whom a determination is made under Article 2 (commencing with Section 30201) or 3 (commencing with Section 30221) may petition for a redetermination ",
   .deadline false 30, " service upon the person of notice thereof. If a petition for redetermination is not filed within the 30-day period, the determination becomes final at the expiration of the period.", by rfl⟩
def clause3205 : Clause snapshot :=
  ⟨(138, 18), "RTC30361.202247433", 0, "If the department determines that any amount not required to be paid under this part has been paid by any person, the department shall set forth that fact in its records and certify the amount collected in excess of the amount legally due and the person from whom it was collected or by whom it was paid. The excess amount collected or paid shall be credited by the department on any amounts then due and payable from the person from whom the excess amount was collected or by whom it was paid under this part, and the balance shall be refunded to the person, or the person’s successors, administrators, or executors. Any determination by the department pursuant to this section with respect to an amount ",
   .amount "in excess of" 50000, " shall be available as a public record for at least 10 days after the\n\t\t\t\t  effective date of that determination.", by rfl⟩
def clause3206 : Clause snapshot :=
  ⟨(139, 1), "RTC30365.19591040", 0, "",
   .deadline true 30, " disallowing any claim in whole or in part, the board shall serve written notice of its action on the claimant in the manner prescribed for the service of a notice of a deficiency determination.", by rfl⟩
def clause3207 : Clause snapshot :=
  ⟨(139, 10), "RTC30403.19591040", 0, "",
   .deadline true 90, " the mailing of the notice of the board’s action upon a claim for refund or credit, the claimant may bring an action against the board on the grounds set forth in the claim in a court of competent jurisdiction in any city or county in the State in which the Attorney General has an office for the recovery of the whole or any part of the amount with respect to which the claim has been disallowed.", by rfl⟩
def clause3208 : Clause snapshot :=
  ⟨(139, 15), "RTC30421.202247434", 0, "If any amount has been illegally determined, the department shall set forth that fact in its records, certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made, and authorize the cancellation of the amount upon the records of the department. Any determination by the department pursuant to this section with respect to an amount ",
   .amount "in excess of" 50000, " shall be available as a public record for at least 10 days after the effective date of that determination.", by rfl⟩
def clause3209 : Clause snapshot :=
  ⟨(139, 16), "RTC30431.198963435", 0, "Any transporter desiring to possess or acquire for transportation or transport upon the highways, roads or streets of this state more than 400 cigarettes which are not contained in packages to which are affixed California cigarette stamps or meter impressions or tobacco products with a value of ",
   .amount "or more" 25, " shall obtain a permit from the board authorizing such transporter to possess or acquire for transportation or transport the cigarettes or tobacco products, and he shall have the permit in the transporting vehicle during the period of transportation of the cigarettes or tobacco products. The application\n\t\t\t\t\t for the permit shall be in such form and shall contain such information as may be prescribed by the board. The board may issue a permit for a single load or shipment or for a number of loads or shipments to be transported under specified conditions.", by rfl⟩
def clause3210 : Clause snapshot :=
  ⟨(139, 17), "RTC30432.198963436", 0, "Each transporter who shall transport or possess or acquire for the purpose of transporting upon the highways, roads or streets of this state more than 400 cigarettes which are not contained in packages to which are affixed California cigarette tax stamps or meter impressions or tobacco products with a value of ",
   .amount "or more" 25, " is required to have in the transporting vehicle during the period of transportation invoices, bills of lading or delivery tickets covering the cigarettes or tobacco products being transported which shall show the name and address of the consignor or seller, the name and address of the\n\t\t\t\t\t consignee or purchaser and the quantity and brands of the cigarettes or tobacco products transported.", by rfl⟩
def clause3211 : Clause snapshot :=
  ⟨(140, 0), "RTC30441.1967963", 0, "",
   .deadline true 20, " the seizure of property under this chapter, any person owning or claiming an interest in the property may offer to deposit with the board an amount of money equal to the fair market value of the property as determined by the board. If the board is satisfied that the property will not be used, transported or sold in violation of any provision of this part, the board shall accept the deposit and release the property. The money so deposited shall be held by the board in lieu of the seized property and shall be treated in all respects in the same manner as that property.", by rfl⟩
def clause3212 : Clause snapshot :=
  ⟨(140, 3), "RTC30444.1967963", 0, "Any person claiming any right, title or interest in the property may ",
   .deadline false 20, " service of the petition upon him file an answer to the petition. The answer shall allege facts to show the interest of the claimant in the property and to establish that the seizure and forfeiture was erroneous or illegal. A copy of the answer shall be served on the board at its office in Sacramento.", by rfl⟩
def clause3213 : Clause snapshot :=
  ⟨(140, 5), "RTC30446.1967963", 0, "If a timely answer has been filed, the proceeding shall be set for hearing on a day ",
   .deadline false 30, " the expiration of the period for filing of an answer. Notice of the hearing shall be given by the clerk of the court to each person filing an answer.", by rfl⟩
def clause3214 : Clause snapshot :=
  ⟨(140, 13), "RTC30455.199762010", 3, "Any violation of this section is a misdemeanor and is punishable by a fine ",
   .amount "not exceeding" 1000, ", by imprisonment not exceeding one\n\t\t\t\t\t\tyear, or by both, in the discretion of the court.", by rfl⟩
def clause3215 : Clause snapshot :=
  ⟨(140, 14), "RTC30455.5.2000105228", 0, "(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 4 (commencing with Section 30181) of this part, or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined ",
   .amount "not more than" 1000, " or imprisoned no more than one year, or both,\n\t\t\t\t\t\ttogether with the costs of prosecution:", by rfl⟩
def clause3216 : Clause snapshot :=
  ⟨(141, 7), "RTC30459.1.20235117", 4, "(c) Whenever a reduction of tax, or penalties, or total tax and penalties in settlement ",
   .amount "in excess of" 500, " is approved pursuant to this section, there shall be placed on file, for at least one year, in the office of the director of the\n\t\t\t\t\t\tdepartment a public record with respect to that settlement. The public record shall include all of the following information:", by rfl⟩
def clause3217 : Clause snapshot :=
  ⟨(141, 8), "RTC30459.15.202247435", 29, "(m) Whenever a compromise of tax or penalties or total tax and penalties ",
   .amount "in excess of" 500, " is approved, there shall be placed on file for at least one year in the office of the director of the department a public record with respect to that\n\t\t\t\t  compromise. The public record shall include all of the following information:", by rfl⟩
def clause3218 : Clause snapshot :=
  ⟨(141, 8), "RTC30459.15.202247435", 40, "(o) A person who, in connection with an offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined ",
   .amount "not more than" 50000, " or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:", by rfl⟩
def clause3219 : Clause snapshot :=
  ⟨(141, 9), "RTC30459.15.202247436", 19, "(j) Whenever a compromise of tax or\n\t\t\t\t  penalties or total tax and penalties ",
   .amount "in excess of" 500, " is approved, there shall be placed on file for at least one year in the office of the director of the department a public record with respect to that compromise. The public record shall include all of the following information:", by rfl⟩
def clause3220 : Clause snapshot :=
  ⟨(141, 9), "RTC30459.15.202247436", 30, "(l) A person who, in connection with an offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined ",
   .amount "not more than" 50000, " or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:", by rfl⟩
def clause3221 : Clause snapshot :=
  ⟨(141, 11), "RTC30459.2.2019497262", 1, "(b) (1) (A) The Taxpayers’ Rights Advocate may order the\n\t\t\t\t\t\trelease of any levy or notice to withhold issued pursuant to this part or, within 90 days from the receipt of funds pursuant to a levy or notice to withhold, order the return of any amount ",
   .amount "up to" 2300, " of moneys received, upon the Taxpayers’ Rights Advocate’s finding that the levy or notice to withhold threatens the health or welfare of the taxpayer or the taxpayer’s spouse and dependents or family.", by rfl⟩
def clause3222 : Clause snapshot :=
  ⟨(141, 11), "RTC30459.2.2019497262", 7, "(B) For purposes of this paragraph, “operative threshold” means an amount that exceeds by ",
   .amount "at least" 100, " the greater of either the amount specified in paragraph (1) or the amount computed pursuant to subparagraph (A) as the operative adjustment to the amount specified in paragraph (1).", by rfl⟩
def clause3223 : Clause snapshot :=
  ⟨(141, 17), "RTC30459.7.19924386", 10, "(d) Whenever it appears to the court that the taxpayer’s position in the proceeding brought under subdivision (a) is frivolous, the court may impose\n\t\t\t\t\t\ta penalty against the plaintiff in an amount ",
   .amount "not to exceed" 10000, ". A penalty so imposed shall be paid upon a notice and demand from the board and shall be collected as a tax imposed under this part.", by rfl⟩
def clause3224 : Clause snapshot :=
  ⟨(141, 23), "RTC30471.200389015", 0, "Any person who fails or refuses to file any report required to be made, or who fails or refuses to furnish a supplemental report or other data required by the board, or who fails or refuses to allow an inspection by the board, pursuant to Section 30435, or who renders a false or fraudulent report is guilty of a misdemeanor and subject to a fine ",
   .amount "not to exceed" 1000, " for each offense.", by rfl⟩
def clause3225 : Clause snapshot :=
  ⟨(142, 0), "RTC30472.19591040", 0, "Any person required to make, render, sign, or verify any report who makes any false or fraudulent report with intent to defeat or evade the determination required by law to be made is guilty of a misdemeanor. He shall for each offense be fined ",
   .amount "not less than" 300, " and not more than five thousand dollars ($5,000), or be imprisoned for not exceeding one year in the county jail, or be subject to both fine and imprisonment, in the discretion of the court.", by rfl⟩
def clause3226 : Clause snapshot :=
  ⟨(142, 0), "RTC30472.19591040", 0, "Any person required to make, render, sign, or verify any report who makes any false or fraudulent report with intent to defeat or evade the determination required by law to be made is guilty of a misdemeanor. He shall for each offense be fined not less than three hundred dollars ($300) and ",
   .amount "not more than" 5000, ", or be imprisoned for not exceeding one year in the county jail, or be subject to both fine and imprisonment, in the discretion of the court.", by rfl⟩
def clause3227 : Clause snapshot :=
  ⟨(142, 1), "RTC30473.200650120", 0, "Any person who falsely or fraudulently makes, forges, alters, reuses or counterfeits any stamp or meter impression provided for or authorized under this part, or tampers with any metering machine authorized under this part, or causes or procures to be falsely or fraudulently made, forged, altered, reused, or counterfeited, any such stamp or meter impression or knowingly and willfully utters, publishes, passes, or tenders as genuine any such false, forged, altered, reused, or counterfeited stamp or meter impression, for the purpose of evading the tax imposed by\n\t\t\t\t\t this part, is guilty of a felony and subject to imprisonment for two, three, or four years, or to a fine of ",
   .amount "not less than" 1000, " and not more than twenty-five thousand dollars ($25,000), or to both fine and imprisonment.", by rfl⟩
def clause3228 : Clause snapshot :=
  ⟨(142, 1), "RTC30473.200650120", 0, "Any person who falsely or fraudulently makes, forges, alters, reuses or counterfeits any stamp or meter impression provided for or authorized under this part, or tampers with any metering machine authorized under this part, or causes or procures to be falsely or fraudulently made, forged, altered, reused, or counterfeited, any such stamp or meter impression or knowingly and willfully utters, publishes, passes, or tenders as genuine any such false, forged, altered, reused, or counterfeited stamp or meter impression, for the purpose of evading the tax imposed by\n\t\t\t\t\t this part, is guilty of a felony and subject to imprisonment for two, three, or four years, or to a fine of not less than one thousand dollars ($1,000) and ",
   .amount "not more than" 25000, ", or to both fine and imprisonment.", by rfl⟩
def clause3229 : Clause snapshot :=
  ⟨(142, 2), "RTC30473.5.20166622", 0, "(a) Any person who possesses, sells, or offers to sell, or buys or offers to buy, any false, fraudulent, or unaffixed stamps or meter impressions provided for or authorized under this part in a quantity of less than 2,000 is guilty of a misdemeanor, punishable by a fine ",
   .amount "not to exceed" 5000, " or imprisonment not exceeding one year in a county jail, or by both the fine and\n\t\t\t\t\t imprisonment.", by rfl⟩
def clause3230 : Clause snapshot :=
  ⟨(142, 2), "RTC30473.5.20166622", 1, "(b) Any person who possesses, sells, or offers to sell, or buys or offers to buy, any false, fraudulent, or unaffixed stamps or meter impressions provided for or authorized under this part in a quantity of 2,000 or greater, is guilty of a misdemeanor, punishable by a fine ",
   .amount "not to exceed" 50000, " or imprisonment not exceeding one year in a county jail, or by both the fine and imprisonment. The court shall order any fines assessed be deposited in the Cigarette and Tobacco Products Compliance Fund.", by rfl⟩
def clause3231 : Clause snapshot :=
  ⟨(142, 3), "RTC30474.1.200650122", 1, "(1) A violation with a total quantity of less than two cartons of cigarettes shall be a\n\t\t\t\t\t misdemeanor punishable by a fine ",
   .amount "not to exceed" 5000, ", or imprisonment not to exceed one year in a county jail, or both fine and imprisonment, and shall also result in the revocation by the board of the manufacturer, distributor, or wholesale license.", by rfl⟩
def clause3232 : Clause snapshot :=
  ⟨(142, 3), "RTC30474.1.200650122", 2, "(2) A violation with a quantity of two cartons of cigarettes or more shall be a misdemeanor punishable by a fine ",
   .amount "not to exceed" 50000, " or imprisonment not to exceed one year in a county jail, or both fine and imprisonment, and shall also result in the revocation by the board of the manufacturer, distributor, or wholesaler license.", by rfl⟩
def clause3233 : Clause snapshot :=
  ⟨(142, 4), "RTC30474.201172718", 0, "(a) Any person who knowingly possesses, or keeps, stores, or retains for the purpose of sale, or sells or offers to sell, any package of cigarettes to which there is not affixed the stamp or meter impression required to be affixed under this part, when those cigarettes have been obtained from any source whatever, is guilty of a misdemeanor and shall for each offense be fined an amount ",
   .amount "not to exceed" 25000, ", or be imprisoned for a\n\t\t\t\t\t period not to exceed one year in the county jail, or, at the discretion of the court, be subject to both fine and imprisonment in the county jail.", by rfl⟩
def clause3234 : Clause snapshot :=
  ⟨(142, 6), "RTC30475.200650123", 0, "(a) Any transporter who transports cigarettes or tobacco products upon the highways, roads or streets of this state without having obtained a permit or without having a permit in the transporting vehicle as prescribed by Section 30431 or without having in the transporting vehicle the invoices, bills of lading or delivery tickets for the cigarettes or tobacco products as prescribed by Section 30432 is guilty of a misdemeanor and upon conviction thereof shall be fined ",
   .amount "not more than" 1000, " or be imprisoned for not more\n\t\t\t\t\t than one year in the county jail, or be subject to both fine and imprisonment in the discretion of the court.", by rfl⟩
def clause3235 : Clause snapshot :=
  ⟨(142, 6), "RTC30475.200650123", 1, "(b) Any transporter who, with intent to defeat or evade or with intent to aid another to defeat or evade the taxes imposed by this part, at any given time transports 40,000 or more cigarettes or tobacco products with a value of ",
   .amount "or more" 5000, " upon the highways, roads or streets of this state without having obtained a permit or without having a permit in the transporting vehicle as prescribed by Section 30431 or without having in the transporting vehicle the invoices, bills of lading or delivery tickets for the cigarettes or tobacco products as prescribed by Section 30432 shall be punished by imprisonment in the county jail for not more than one year, or in the state prison, or by fine of not more than twenty-five thousand dollars ($25,000), or be subject to both fine and imprisonment in the discretion of the\n\t\t\t\t\t court.", by rfl⟩
def clause3236 : Clause snapshot :=
  ⟨(142, 6), "RTC30475.200650123", 1, "(b) Any transporter who, with intent to defeat or evade or with intent to aid another to defeat or evade the taxes imposed by this part, at any given time transports 40,000 or more cigarettes or tobacco products with a value of five thousand dollars ($5,000) or more upon the highways, roads or streets of this state without having obtained a permit or without having a permit in the transporting vehicle as prescribed by Section 30431 or without having in the transporting vehicle the invoices, bills of lading or delivery tickets for the cigarettes or tobacco products as prescribed by Section 30432 shall be punished by imprisonment in the county jail for not more than one year, or in the state prison, or by fine of ",
   .amount "not more than" 25000, ", or be subject to both fine and imprisonment in the discretion of the\n\t\t\t\t\t court.", by rfl⟩
def clause3237 : Clause snapshot :=
  ⟨(142, 7), "RTC30476.1967963", 0, "Any person in possession or control of, or having access to, a cigarette vending machine who knowingly or willfully places for sale in the vending machine, any cigarettes not contained in packages to which are affixed California tax stamps or meter impressions, is guilty of a misdemeanor and upon conviction thereof shall be fined ",
   .amount "not more than" 1000, " or be imprisoned for not more than one year in the county jail, or be subject to both fine and imprisonment at the discretion of the court.", by rfl⟩
def clause3238 : Clause snapshot :=
  ⟨(142, 11), "RTC30480.199555544", 0, "Notwithstanding any other provision of this part, any person who violates this part with intent to defeat or evade the determination of an amount due required by law to be made is guilty of a felony when the amount of tax liability aggregates ",
   .amount "or more" 25000, " in any 12-consecutive-month period. The determination shall be approved by the executive director or his or her designee. Each offense shall be punished by a fine of not less than five thousand dollars ($5,000) and not more than twenty thousand dollars ($20,000), or\n\t\t\t\t\t imprisonment for 16 months, two years, or three years, or by both the fine and imprisonment in the discretion of the court.", by rfl⟩
def clause3239 : Clause snapshot :=
  ⟨(142, 11), "RTC30480.199555544", 0, "Notwithstanding any other provision of this part, any person who violates this part with intent to defeat or evade the determination of an amount due required by law to be made is guilty of a felony when the amount of tax liability aggregates twenty-five thousand dollars ($25,000) or more in any 12-consecutive-month period. The determination shall be approved by the executive director or his or her designee. Each offense shall be punished by a fine of ",
   .amount "not less than" 5000, " and not more than twenty thousand dollars ($20,000), or\n\t\t\t\t\t imprisonment for 16 months, two years, or three years, or by both the fine and imprisonment in the discretion of the court.", by rfl⟩
def clause3240 : Clause snapshot :=
  ⟨(142, 11), "RTC30480.199555544", 0, "Notwithstanding any other provision of this part, any person who violates this part with intent to defeat or evade the determination of an amount due required by law to be made is guilty of a felony when the amount of tax liability aggregates twenty-five thousand dollars ($25,000) or more in any 12-consecutive-month period. The determination shall be approved by the executive director or his or her designee. Each offense shall be punished by a fine of not less than five thousand dollars ($5,000) and ",
   .amount "not more than" 20000, ", or\n\t\t\t\t\t imprisonment for 16 months, two years, or three years, or by both the fine and imprisonment in the discretion of the court.", by rfl⟩
def clause3241 : Clause snapshot :=
  ⟨(143, 22), "RTC3205.19949403", 0, "(a) The county tax collector may, ",
   .deadline false 30, " the delinquency date, give written notice to the owners of all property tax delinquent vessels that, in addition to standard county delinquent property tax procedures, the renewal of the certificate of number of, and the transfer of any title to or interest in, that vessel will be withheld by the Department of Motor Vehicles as provided in Section 9880 of the Vehicle Code, until the delinquent taxes have been paid on that vessel.", by rfl⟩
def clause3242 : Clause snapshot :=
  ⟨(144, 6), "RTC32103.1993111313", 0, "Subject to the limitations provided in this article, the board shall fix the total amount of the security required of any taxpayer and may increase or reduce the amount at any time. In fixing the total amount, the board may set an amount which is ",
   .amount "not less than" 500, " and not more than twice the taxpayer’s estimated monthly tax for taxpayers reporting monthly, or not more than twice the taxpayer’s estimated tax for the tax reporting period for taxpayers reporting for periods longer than one month ascertained in any manner as the board may\n\t\t\t\t\t deem proper.", by rfl⟩
def clause3243 : Clause snapshot :=
  ⟨(146, 0), "RTC32260.200551912", 0, "(a) Any person whose estimated tax liability under this part averages ",
   .amount "or more" 20000, " per month, as determined by the board pursuant to methods of calculation prescribed by the board, shall remit amounts due by an electronic funds transfer under procedures prescribed by the board.", by rfl⟩
def clause3244 : Clause snapshot :=
  ⟨(146, 0), "RTC32260.200551912", 1, "(b) Any person whose estimated tax liability under this part averages ",
   .amount "less than" 20000, " per month may elect to remit\n\t\t\t\t\t\tamounts due by electronic funds transfer with the approval of the board.", by rfl⟩
def clause3245 : Clause snapshot :=
  ⟨(146, 0), "RTC32260.200551912", 6, "(g) In determining whether a person’s estimated tax liability averages ",
   .amount "or more" 20000, " per month, the board may consider tax returns filed pursuant to this part and any other information in the board’s possession.", by rfl⟩
def clause3246 : Clause snapshot :=
  ⟨(146, 10), "RTC32301.1982454174", 0, "Any person from whom an amount is determined to be due under Article 2 (commencing with Section 32271) or 3 (commencing with Section 32291) or any person directly interested may petition for a redetermination thereof ",
   .deadline false 30, " service upon him or her of notice of the determination. If a petition for redetermination is not filed within the 30-day period, the amount determined to be due becomes final at the expiration thereof.", by rfl⟩
def clause3247 : Clause snapshot :=
  ⟨(146, 17), "RTC32311.200092327", 0, "If the board believes that the collection of any amount of tax will be jeopardized by delay, it shall thereupon make a determination of the amount of tax due, noting that fact upon the determination, and the amount of tax shall be immediately due and payable. If the amount of the tax, interest, and penalty specified in the jeopardy determination is not paid, or a petition for redetermination is not filed, ",
   .deadline false 10, " the service upon the taxpayer of notice of the determination, the determination becomes final, and the delinquency penalty and\n\t\t\t\t\t\tinterest provided in Section 32252 shall attach to the amount of tax specified therein.", by rfl⟩
def clause3248 : Clause snapshot :=
  ⟨(146, 18), "RTC32312.202449951", 0, "The taxpayer against whom a jeopardy determination is made may file a petition for the redetermination thereof, pursuant to Article 4 of this chapter, with the board ",
   .deadline false 10, " the service upon them of notice of the determination, but they shall within the 10-day period deposit with the board such security as it deems necessary to insure compliance with the provisions of this part. The security may be sold by the board at public sale if it becomes necessary in order to recover any amount due under this part. Notice of the sale may be served upon the person who deposited the security in the same manner as prescribed for service of notice by Section 32271. Upon any such sale, the surplus, if any, above the amount due under this division shall be returned to the person who deposited the\n\t\t\t\t  security.", by rfl⟩
def clause3249 : Clause snapshot :=
  ⟨(146, 19), "RTC32313.1977329", 4, "(d) To request a stay of collection activities. The application shall be filed ",
   .deadline false 30, " service of the notice of jeopardy determination and shall be in writing and state the specific factual and legal grounds upon which it is founded. No security need be posted to file the application and to obtain this hearing. However, if the person does not deposit within the 10-day period prescribed in Section 32312, such security as the board may deem necessary to ensure compliance with this part, the filing of the application shall not operate as a stay of collection activities, except sale of property seized after issuance of the jeopardy determination. Upon a showing of good cause for failure to file a timely application for administrative hearing, the board may allow a filing of the application and\n\t\t\t\t\t\tgrant the person an administrative hearing. The filing of an application pursuant to this section shall not affect provisions of Section 32311 relating to the finality date of the determination or to penalty or interest.", by rfl⟩
def clause3250 : Clause snapshot :=
  ⟨(148, 5), "RTC32404.19551842", 0, "",
   .deadline true 30, " disallowing any claim in whole or in part, the board shall serve written notice of its action on the claimant, such service to be made as provided by Section 32271.", by rfl⟩
def clause3251 : Clause snapshot :=
  ⟨(148, 11), "RTC32413.19551842", 0, "",
   .deadline true 90, " the mailing of the notice of the board’s action upon a claim for refund or credit, the claimant may bring an action against the board on the grounds set forth in the claim in a court of competent jurisdiction in the County of Sacramento for the recovery of the whole or any part of the amount with respect to which the claim has been disallowed.", by rfl⟩
def clause3252 : Clause snapshot :=
  ⟨(148, 21), "RTC32440.202351110", 0, "If any amount has been illegally determined, either by the person filing the return or by the board, the board shall certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made, and shall authorize the cancellation of the amount upon the records of the board. Any cancellation by the board pursuant to this section with respect to an amount ",
   .amount "in excess of" 50000, " shall be available as a public record for at least 10 days after the effective date of that determination.", by rfl⟩
def clause3253 : Clause snapshot :=
  ⟨(149, 4), "RTC32455.5.2000105236", 0, "(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 6 of this part, or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined ",
   .amount "not more than" 1000, " or imprisoned no more than one year, or both, together with the costs of\n\t\t\t\t\t\tprosecution:", by rfl⟩
def clause3254 : Clause snapshot :=
  ⟨(150, 1), "RTC32471.200636412", 3, "(3) A settlement of any civil tax matter in dispute involving a reduction of tax or penalties in settlement, the total of which reduction of tax and penalties in settlement does ",
   .amount "not exceed" 5000, ", may be approved by the executive director and chief counsel, jointly. The executive director shall notify the board, itself, of any settlement approved pursuant to this paragraph.", by rfl⟩
def clause3255 : Clause snapshot :=
  ⟨(150, 1), "RTC32471.200636412", 4, "(c) Whenever a reduction of tax, or penalties, or total tax and penalties in settlement ",
   .amount "in excess of" 500, " is approved pursuant to this section, there shall be placed on file, for at least one year, in the office of the executive director of the board a public record with respect to that settlement. The public record shall include all of the following information:", by rfl⟩
def clause3256 : Clause snapshot :=
  ⟨(150, 2), "RTC32471.5.202247438", 26, "(n) Whenever a compromise of tax or penalties or total tax and penalties ",
   .amount "in excess of" 500, " is approved, there shall be placed on file for at least one year in the office of the board a public record with respect to that compromise. The public record shall include all of the following information:", by rfl⟩
def clause3257 : Clause snapshot :=
  ⟨(150, 2), "RTC32471.5.202247438", 37, "(p) A person who, in connection with an offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined ",
   .amount "not more than" 50000, " or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:", by rfl⟩
def clause3258 : Clause snapshot :=
  ⟨(150, 3), "RTC32471.5.202247439", 17, "(j) Whenever a compromise of tax or penalties or total tax and penalties ",
   .amount "in excess of" 500, " is approved, there shall be placed on file for at least one year in the office of the board a public record with respect to that compromise. The public record shall include all of the following information:", by rfl⟩
def clause3259 : Clause snapshot :=
  ⟨(150, 3), "RTC32471.5.202247439", 28, "(l) A person who, in connection with an offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following\n\t\t\t\t  shall be guilty of a felony and, upon conviction, shall be fined ",
   .amount "not more than" 50000, " or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:", by rfl⟩
def clause3260 : Clause snapshot :=
  ⟨(150, 5), "RTC32472.20181814", 1, "(b) (1) (A) The Taxpayers’ Rights Advocate may order the release of any levy or\n\t\t\t\t\t\tnotice to withhold issued pursuant to this part or, within 90 days from the receipt of funds pursuant to a levy or notice to withhold, order the return of any amount ",
   .amount "up to" 2300, " of moneys received, upon his or her finding that the levy or notice to withhold threatens the health or welfare of the taxpayer or his or her spouse and dependents or family.", by rfl⟩
def clause3261 : Clause snapshot :=
  ⟨(150, 5), "RTC32472.20181814", 7, "(B) For purposes of this paragraph, “operative threshold” means an amount that exceeds by ",
   .amount "at least" 100, " the greater of either the amount specified in paragraph (1) or the amount computed pursuant to subparagraph (A) as the operative adjustment to the amount specified in paragraph (1).", by rfl⟩
def clause3262 : Clause snapshot :=
  ⟨(150, 9), "RTC32476.19924388", 10, "(d) Whenever it appears to the court that the taxpayer’s position in the proceeding brought under subdivision (a) is frivolous, the court may impose a\n\t\t\t\t\t\tpenalty against the plaintiff in an amount ",
   .amount "not to exceed" 10000, ". A penalty so imposed shall be paid upon notice and demand from the board and shall be collected as a tax imposed under this part.", by rfl⟩
def clause3263 : Clause snapshot :=
  ⟨(150, 13), "RTC32551.19551842", 0, "Any person who knowingly or wilfully files a false tax return with the board, and any person who refuses to permit the board or any of its representatives to make any inspection or examination for which provision is made in this part, or who fails to keep books of account as prescribed by the board, or who fails to preserve such books for the inspection of the board for such time as the board deems necessary, or who alters, cancels, or obliterates entries in such books of account for the purpose of falsifying the records of sales of alcoholic beverages made under this part, is guilty of a misdemeanor and shall be punished by a fine of not less than one hundred dollars\n\t\t\t\t\t ($100) nor ",
   .amount "more than" 1000, ", or by imprisonment in the county jail for not less than one month nor more than six months, or by both such fine and imprisonment.", by rfl⟩
def clause3264 : Clause snapshot :=
  ⟨(150, 16), "RTC32554.19831092374", 0, "Every person convicted for a violation of any of the provisions of this part for which another penalty or punishment is not specifically provided for in this part is guilty of a misdemeanor and shall be punished by a fine of ",
   .amount "not more than" 1000, " or by imprisonment in the county jail for not more than six months, or by both such fine and imprisonment.", by rfl⟩
def clause3265 : Clause snapshot :=
  ⟨(150, 17), "RTC32555.201115578", 0, "Every person convicted of a felony for a violation of any of the provisions of this part for which another punishment is not specifically provided for in this part shall be punished by a fine of ",
   .amount "not more than" 10000, " or by imprisonment pursuant to subdivision (h) of Section 1170 of the Penal Code, or by both such fine and imprisonment.", by rfl⟩
def clause3266 : Clause snapshot :=
  ⟨(150, 19), "RTC32557.1996108747.5", 0, "Any person who knowingly possesses, keeps, stores, or retains for the purpose of sale, or sells or offers to sell, any container or containers of alcoholic beverage with a tax value ",
   .amount "greater than" 500, " where the taxes imposed under this part have not been paid is guilty of a misdemeanor.", by rfl⟩
def clause3267 : Clause snapshot :=
  ⟨(152, 15), "RTC34015.1.20225631", 2, "(B) Any person seeking to be relieved of the penalty imposed pursuant to subparagraph (A) shall file with the department a signed statement setting forth the facts upon which they base the claim for relief. Any person who signs a statement pursuant to this section that asserts the truth of any material matter that they know to be false is guilty of a misdemeanor punishable by imprisonment of up to one year in the county jail, or a fine of ",
   .amount "not more than" 1000, ", or both the imprisonment and the fine.", by rfl⟩
def clause3268 : Clause snapshot :=
  ⟨(152, 18), "RTC34015.3.202524851", 2, "(b) Any person seeking to be relieved of the penalty imposed pursuant to paragraph (2) of subdivision (a) shall file with the department a signed statement setting forth the facts upon\n\t\t\t\t\t\twhich they base the claim for relief. Any person who signs a statement pursuant to this section that asserts the truth of any material matter that they know to be false is guilty of a misdemeanor punishable by imprisonment of up to one year in the county jail, or a fine of ",
   .amount "not more than" 1000, ", or both the imprisonment and the fine.", by rfl⟩
def clause3269 : Clause snapshot :=
  ⟨(152, 19), "RTC34016.202524852", 4, "(b) Any person who fails or refuses to allow an inspection shall be guilty of a misdemeanor. Each offense shall be punished by a fine ",
   .amount "not to exceed" 5000, ", or imprisonment not exceeding one year in a county jail, or both\n\t\t\t\t\t\tthe fine and imprisonment. The court shall order any fines assessed be deposited in the California Cannabis Tax Fund.", by rfl⟩
def clause3270 : Clause snapshot :=
  ⟨(152, 19), "RTC34016.202524852", 17, "(d) Any person who renders a false or\n\t\t\t\t\t\tfraudulent report is guilty of a misdemeanor and subject to a fine ",
   .amount "not to exceed" 1000, " for each offense.", by rfl⟩
def clause3271 : Clause snapshot :=
  ⟨(152, 23), "RTC34019.1.20225635", 1, "(b) Upon the order of the Department of Finance, the Controller shall make the following transfers from the General Fund, in an amount ",
   .amount "not to exceed" 150000000, " in fiscal years 2023–24\n\t\t\t\t  and 2024–25, cumulatively:", by rfl⟩
def clause3272 : Clause snapshot :=
  ⟨(153, 0), "RTC34019.2025181", 53, "(D) For purposes of this paragraph, the Department of Finance shall determine the allocation of revenues between the agencies; provided, however, beginning in the 2022–23 fiscal year the amount allocated pursuant to subparagraph (A) shall ",
   .amount "not be less than" 10000000, " annually and the amount allocated pursuant to subparagraph (B) shall not be less than forty million dollars ($40,000,000) annually. In determining the amount to be allocated before the 2022–23 fiscal year pursuant to this paragraph, the Department of Finance shall give initial priority to subparagraph (A).", by rfl⟩
def clause3273 : Clause snapshot :=
  ⟨(153, 0), "RTC34019.2025181", 53, "(D) For purposes of this paragraph, the Department of Finance shall determine the allocation of revenues between the agencies; provided, however, beginning in the 2022–23 fiscal year the amount allocated pursuant to subparagraph (A) shall not be less than ten million dollars ($10,000,000) annually and the amount allocated pursuant to subparagraph (B) shall ",
   .amount "not be less than" 40000000, " annually. In determining the amount to be allocated before the 2022–23 fiscal year pursuant to this paragraph, the Department of Finance shall give initial priority to subparagraph (A).", by rfl⟩
def clause3274 : Clause snapshot :=
  ⟨(153, 11), "RTC3442.198498825", 0, "",
   .deadline true 30, " the declaration of default, the tax collector shall furnish the auditor with a list of all tax-defaulted property. The auditor shall enter on the current roll immediately after the description of the property the fact and date of declaration of default.", by rfl⟩
def clause3275 : Clause snapshot :=
  ⟨(153, 18), "RTC3456.200419411", 4, "(b) If a bidder does not pay the claim arising under subdivision (a) ",
   .deadline false 30, " the notice is sent, both of the following apply:", by rfl⟩
def clause3276 : Clause snapshot :=
  ⟨(154, 2), "RTC36005.202567180", 13, "(7) The next one million dollars ($1,000,000) available in the fund, or as much of that amount as is available, if any, shall, upon appropriation by the Legislature, be allocated to the University of California, Davis, California Firearm Violence Research Center, if those funds are accepted by the Regents of the University of California, for a one-time grant for gun violence research and initiatives to educate health care providers and other stakeholders about clinical tools and other interventions for preventing firearm suicide and injury. This allocation may, if sufficient funds are not available, be made over the course of more than one budget year; however, the\n\t\t\t\t  total amount allocated pursuant to this paragraph across all years shall ",
   .amount "not exceed" 1000000, ".", by rfl⟩
def clause3277 : Clause snapshot :=
  ⟨(154, 5), "RTC36021.20232317", 1, "(b) There are exempted from the tax imposed by this part, the gross receipts from the retail sale of any firearm, firearm precursor part, or ammunition by any licensed firearms dealer, firearms manufacturer, or ammunition vendor in any quarterly period in which the total gross receipts from the retail sales of firearms, firearm precursor parts, or ammunition by that licensed firearms dealer, firearms manufacturer, or\n\t\t\t\t\t\t\t ammunition vendor is ",
   .amount "less than" 5000, ".", by rfl⟩
def clause3278 : Clause snapshot :=
  ⟨(155, 19), "RTC37.19812423", 2, "As used in this section, “supplemental unsecured property tax levies” shall mean that amount of property tax levied by any city, county, city and county, and special district which is attributable to that portion of the property tax rate levied on the unsecured roll for the 1978–79 tax year, less the rate for voter-approved indebtedness, which is ",
   .amount "in excess of" 4, " per one hundred dollars ($100) of  assessed value.", by rfl⟩
def clause3279 : Clause snapshot :=
  ⟨(156, 16), "RTC3716.20136077", 0, "",
   .deadline true 30, " the sale, the tax collector shall report to the assessor the following:", by rfl⟩
def clause3280 : Clause snapshot :=
  ⟨(156, 19), "RTC3720.1951484", 2, "(b) That claims on the amount received from the sale shall be made ",
   .deadline false 60, " the mailing of the notice for claims.", by rfl⟩
def clause3281 : Clause snapshot :=
  ⟨(159, 12), "RTC38116.19985919", 1, "(b) The board shall have no authority to exempt timber with an estimated immediate harvest value of ",
   .amount "more than" 3000, ".", by rfl⟩
def clause3282 : Clause snapshot :=
  ⟨(160, 16), "RTC38432.198749827", 0, "If the amount specified in the determination is not paid ",
   .deadline false 10, " service of notice thereof upon the person against whom the determination is made, the amount becomes final at the expiration of the 10 days, and the delinquency penalty and the interest provided in Section 38451 shall attach to the amount of the tax or the amount of the tax required to be collected, unless a petition for redetermination is filed within the 10 days.", by rfl⟩
def clause3283 : Clause snapshot :=
  ⟨(160, 17), "RTC38433.1976176", 0, "The person against whom a jeopardy determination is made may petition for the redetermination thereof pursuant to Article 5 of this chapter. He shall, however, file the petition for redetermination with the board ",
   .deadline false 10, " the service upon him of notice of the determination. The person shall also within the 10-day period deposit with the board such security as it may deem necessary to insure compliance with this part. The security may be sold by the board in the manner prescribed by Section 38501.", by rfl⟩
def clause3284 : Clause snapshot :=
  ⟨(160, 19), "RTC38435.198749828", 5, "The application shall be filed ",
   .deadline false 30, " service of the notice of jeopardy determination and shall be in writing and state the specific factual and legal grounds upon which it is founded. No security need be posted to file the application and to obtain this hearing. However, if the person does not deposit within the 10-day period prescribed in Section 38433, such security as the board may deem necessary to ensure compliance with this part, the filing of the application shall not operate as a stay of collection activities, except the sale of property seized after issuance of the jeopardy determination. Upon a showing of good cause for failure to file a timely application for an administrative hearing, the board\n\t\t\t\t\t\tmay allow a filing of this application and grant the person an administrative hearing. The filing of an application pursuant to this section shall not affect provisions of Section 38432 relating to the finality date of the determination or to penalty or interest.", by rfl⟩
def clause3285 : Clause snapshot :=
  ⟨(160, 20), "RTC38441.1976176", 0, "Any person against whom a determination is made under Articles 2 or 3 of this chapter or any person directly interested may petition for a redetermination ",
   .deadline false 30, " service upon the person of notice thereof. If a petition for redetermination is not filed within the 30-day period, the detemination becomes final at the expiration of the period.", by rfl⟩
def clause3286 : Clause snapshot :=
  ⟨(161, 11), "RTC38502.198749830", 2, "(c) In the case of a deposit or other credits or personal property for which the transfer or other disposition is prevented, the depository institution required to prevent transfer or other disposition shall send a notice by first-class mail to each person named on a deposit, other credits, or personal property included in the notice from the board, provided a current address for each person is available to the depository institution. This notice shall inform each person as to the reason for preventing transfer or disposition of the deposit or other credits or personal property, the amount thereof which is prevented from transfer or other disposition, and the date by which that amount is to be remitted to\n\t\t\t\t\t\tthe board. An institution may assess the deposit or other credits or personal property of each person receiving this notice a reasonable service charge ",
   .amount "not to exceed" 3, ".", by rfl⟩
def clause3287 : Clause snapshot :=
  ⟨(162, 13), "RTC38562.199123617", 0, "If the purchaser of a business fails to withhold from the purchase price as required, the purchaser becomes personally liable for the payment of the amount required to be withheld by him or her to the extent of the purchase price, valued in money. ",
   .deadline true 60, " receiving a written request from the purchaser for a certificate, or within 60 days from the date the former owner’s records are made available for audit, whichever period expires the later, but in any event not later than 90 days after receiving the request, or 90 days from the date of the sale of the business, whichever period expires later, the board shall\n\t\t\t\t\t\teither issue the certificate or mail notice to the purchaser, at his or her address as it appears on the records of the board, of the amount that must be paid as a condition of issuing the certificate. Failure of the board to mail the notice will release the purchaser from any further obligation to withhold from the purchase price as above provided. The last date upon which the obligation of the successor may be enforced shall be not later than three years after the date the board is notified of the purchase of the business.", by rfl⟩
def clause3288 : Clause snapshot :=
  ⟨(163, 1), "RTC38601.202247448", 0, "If the department determines that any amount, penalty, or interest has been paid more than once or has been erroneously or illegally collected or computed, the department shall set forth that fact in the records of the department, certify the amount collected in excess of the amount legally due and the person from whom it was collected or by whom paid, and credit the excess amount collected or paid on any amounts then due and payable from the person from whom the excess amount was collected or by whom it was paid under this part, and the balance shall be refunded to the person, or the person’s successors, administrators, or executors. Any determination by the department pursuant to this section with respect to an amount ",
   .amount "in excess of" 50000, " shall be available as a public record for at\n\t\t\t\t  least 10 days after the effective date of that determination.", by rfl⟩
def clause3289 : Clause snapshot :=
  ⟨(163, 6), "RTC38605.1976176", 0, "",
   .deadline true 30, " disallowing any claim in whole or in part the board shall serve notice of its action on the claimant in the manner prescribed for service of notice of a deficiency determination.", by rfl⟩
def clause3290 : Clause snapshot :=
  ⟨(163, 11), "RTC38613.198749835", 0, "",
   .deadline true 90, " the mailing of the notice of the board’s action upon a claim filed pursuant to Article 1 (commencing with Section 38601), the claimant may bring an action against the board on the grounds set forth in the claim in a court of competent jurisdiction in any city or city and county of this state in which the Attorney General has an office for the recovery of the whole or any part of the amount with respect to which the claim has been disallowed.", by rfl⟩
def clause3291 : Clause snapshot :=
  ⟨(163, 20), "RTC38631.202247449", 0, "If any amount has been illegally determined either by the person filing the return or by the department, the department shall set forth that fact in its records, certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made, and authorize the cancellation of the amount upon the records of the department. Any determination by the department pursuant to this section with respect to an amount ",
   .amount "in excess of" 50000, " shall be available as a public record for at least 10 days after the effective date of that determination.", by rfl⟩
def clause3292 : Clause snapshot :=
  ⟨(164, 3), "RTC38707.2000105239.3", 0, "(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 5 of this part, or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined ",
   .amount "not more than" 1000, " or imprisoned no more than one year, or both, together with the costs of\n\t\t\t\t\t prosecution:", by rfl⟩
def clause3293 : Clause snapshot :=
  ⟨(164, 5), "RTC38800.201115579", 0, "(a) (1) Beginning on January 1, 2007, the executive director and chief counsel of the board, or their delegates, may compromise any final tax liability where the reduction of tax is ",
   .amount "or less" 7500, ".", by rfl⟩
def clause3294 : Clause snapshot :=
  ⟨(164, 5), "RTC38800.201115579", 1, "(2) Except as provided in paragraph (3), the board,\n\t\t\t\t\t upon recommendation by its executive director and chief counsel, jointly, may compromise a final tax liability involving a reduction in tax ",
   .amount "in excess of" 7500, ". Any recommendation for approval of an offer in compromise that is not either approved or disapproved within 45 days of the submission of the recommendation shall be deemed approved.", by rfl⟩
def clause3295 : Clause snapshot :=
  ⟨(164, 5), "RTC38800.201115579", 2, "(3) The board, itself, may by resolution delegate to the executive director and the chief counsel, jointly, the authority to compromise a final tax liability in which the reduction of tax is ",
   .amount "in excess of" 7500, ", but less than ten thousand dollars ($10,000).", by rfl⟩
def clause3296 : Clause snapshot :=
  ⟨(164, 5), "RTC38800.201115579", 2, "(3) The board, itself, may by resolution delegate to the executive director and the chief counsel, jointly, the authority to compromise a final tax liability in which the reduction of tax is in excess of seven thousand five hundred dollars ($7,500), but ",
   .amount "less than" 10000, ".", by rfl⟩
def clause3297 : Clause snapshot :=
  ⟨(164, 5), "RTC38800.201115579", 16, "(j) Whenever a compromise of tax or penalties or total tax and penalties ",
   .amount "in excess of" 500, " is approved, there shall be placed on file for at least one year in the office of the executive director of the board a public record with respect to that compromise. The public record shall include all of the following information:", by rfl⟩
def clause3298 : Clause snapshot :=
  ⟨(164, 5), "RTC38800.201115579", 27, "(l) Any person who, in connection with any offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be\n\t\t\t\t\t fined ",
   .amount "not more than" 50000, " or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:", by rfl⟩
def clause3299 : Clause snapshot :=
  ⟨(164, 8), "RTC38803.198749841", 0, "Any violation of this part by any person is a misdemeanor. Each offense shall be punished by a fine of ",
   .amount "not less than" 1000, " and not more than five thousand dollars ($5,000), or imprisonment not exceeding one year in the county jail, or both the fine and imprisonment.", by rfl⟩
def clause3300 : Clause snapshot :=
  ⟨(164, 8), "RTC38803.198749841", 0, "Any violation of this part by any person is a misdemeanor. Each offense shall be punished by a fine of not less than one thousand dollars ($1,000) and ",
   .amount "not more than" 5000, ", or imprisonment not exceeding one year in the county jail, or both the fine and imprisonment.", by rfl⟩
def clause3301 : Clause snapshot :=
  ⟨(164, 22), "RTC3956.1943897", 0, "",
   .deadline true 10, " the filing of the complaint, plaintiff shall file or cause to be filed in the office of the county recorder of the county where the property is situated, a notice of the pendency of the action, containing the matters required by Section 409 of the Code of Civil Procedure.", by rfl⟩
def clause3302 : Clause snapshot :=
  ⟨(165, 0), "RTC3958.1943897", 0, "",
   .deadline true 30, " the issuance of the summons, the plaintiff shall post, or cause to be posted, a copy thereof in a conspicuous place on the property.", by rfl⟩
def clause3303 : Clause snapshot :=
  ⟨(165, 16), "RTC40.20127881", 0, "(a) (1) The board shall publish on its Internet Web site a written formal opinion, a written memorandum opinion, or a written summary decision for each decision of the board in which the amount in controversy is ",
   .amount "or more" 500000, ", within 120 days of the date upon which the board rendered its decision.", by rfl⟩
def clause3304 : Clause snapshot :=
  ⟨(167, 6), "RTC40067.200551915", 0, "(a) Any person whose estimated surcharge liability under this part averages ",
   .amount "or more" 20000, " per month, as determined by the board pursuant to methods of calculation prescribed by the board, shall remit amounts due by an electronic funds transfer under procedures prescribed by the board.", by rfl⟩
def clause3305 : Clause snapshot :=
  ⟨(167, 6), "RTC40067.200551915", 1, "(b) Any person whose estimated surcharge liability under this part averages ",
   .amount "less than" 20000, " per month may\n\t\t\t\t\t\telect to remit amounts due by electronic funds transfer with the approval of the board.", by rfl⟩
def clause3306 : Clause snapshot :=
  ⟨(167, 6), "RTC40067.200551915", 6, "(g) In determining whether a person’s estimated surcharge liability averages ",
   .amount "or more" 20000, " per month, the board may consider returns filed pursuant to this part and any other information in the board’s possession.", by rfl⟩
def clause3307 : Clause snapshot :=
  ⟨(168, 0), "RTC40091.1974991", 0, "Any person against whom a determination is made under Article 3 (commencing with Section 40071) or 4 (commencing with Section 40081) of this chapter may petition for a redetermination ",
   .deadline false 30, " service upon the person of notice thereof. If a petition for redetermination is not filed within the 30-day period, the determination becomes final at the expiration of the period.", by rfl⟩
def clause3308 : Clause snapshot :=
  ⟨(169, 3), "RTC40111.202247453", 0, "(a) If the department determines that any amount, penalty, or interest has been paid more than once or has been erroneously or illegally collected or computed, the department shall set forth that fact in the records of the department, certify the amount collected in excess of the amount legally due and the person from whom it was collected or by whom paid, and shall credit the excess amount collected or paid on any amounts then due and payable from the person from whom the excess amount was collected or by whom it was paid under this part, and the balance shall be refunded to the person, or the person’s successors, administrators, or executors. Any determination by the department pursuant to this section with respect to an amount ",
   .amount "in excess of" 50000, " shall be\n\t\t\t\t  available as a public record for at least 10 days after the effective date of that determination.", by rfl⟩
def clause3309 : Clause snapshot :=
  ⟨(169, 10), "RTC40115.1974991", 0, "",
   .deadline true 30, " disallowing any claim in whole or in part the board shall give notice of its action to the claimant in the manner prescribed for service of notice of a deficiency determination.", by rfl⟩
def clause3310 : Clause snapshot :=
  ⟨(169, 13), "RTC40121.202247454", 0, "If any amount has been illegally determined either by the person filing the return or by the department, the department shall set forth that fact in its records, certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made, and authorize the cancellation of the amount upon the records of the department. Any determination by the department pursuant to this section with respect to an amount ",
   .amount "in excess of" 50000, " shall be available as a public record for at least 10 days after the effective date of that determination.", by rfl⟩
def clause3311 : Clause snapshot :=
  ⟨(169, 16), "RTC40127.1974991", 0, "",
   .deadline true 90, " the mailing of the notice of the board’s action upon a claim filed pursuant to Article 1 (commencing with Section 40111) of this chapter, the claimant may bring an action against the board on the grounds set forth in the claim in a court of competent jurisdiction in any city or city and county of this state in which the Attorney General has an office for the recovery of the whole or any part of the amount with respect to which the claim has been disallowed.", by rfl⟩
def clause3312 : Clause snapshot :=
  ⟨(171, 2), "RTC40176.2000105246", 0, "(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 4 (commencing with Section 40051), or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined ",
   .amount "not more than" 1000, " or imprisoned no more than one year, or both, together with\n\t\t\t\t\t\tthe costs of prosecution:", by rfl⟩
def clause3313 : Clause snapshot :=
  ⟨(171, 10), "RTC40186.1974991", 0, "Any person who fails or refuses to file a return or report required to be made or who fails or refuses to furnish a supplemental report or other data required by the board, or who renders a false or fraudulent report is guilty of a misdemeanor and may be fined ",
   .amount "not exceeding" 500, " for each offense.", by rfl⟩
def clause3314 : Clause snapshot :=
  ⟨(171, 11), "RTC40187.199555551", 0, "Notwithstanding any other provision of this part, any person who violates this part with intent to defeat or evade the determination of an amount due required by law to be made is guilty of a felony when the amount of tax liability aggregates ",
   .amount "or more" 25000, " in any 12-consecutive-month period. The determination shall be approved by the executive director or his or her designee. Each offense shall be punished by a fine of not less than five thousand dollars ($5,000) and not more than twenty thousand dollars ($20,000), or\n\t\t\t\t\t\timprisonment for 16 months, two years, or three years, or by both the fine and imprisonment in the discretion of the court.", by rfl⟩
def clause3315 : Clause snapshot :=
  ⟨(171, 11), "RTC40187.199555551", 0, "Notwithstanding any other provision of this part, any person who violates this part with intent to defeat or evade the determination of an amount due required by law to be made is guilty of a felony when the amount of tax liability aggregates twenty-five thousand dollars ($25,000) or more in any 12-consecutive-month period. The determination shall be approved by the executive director or his or her designee. Each offense shall be punished by a fine of ",
   .amount "not less than" 5000, " and not more than twenty thousand dollars ($20,000), or\n\t\t\t\t\t\timprisonment for 16 months, two years, or three years, or by both the fine and imprisonment in the discretion of the court.", by rfl⟩
def clause3316 : Clause snapshot :=
  ⟨(171, 11), "RTC40187.199555551", 0, "Notwithstanding any other provision of this part, any person who violates this part with intent to defeat or evade the determination of an amount due required by law to be made is guilty of a felony when the amount of tax liability aggregates twenty-five thousand dollars ($25,000) or more in any 12-consecutive-month period. The determination shall be approved by the executive director or his or her designee. Each offense shall be punished by a fine of not less than five thousand dollars ($5,000) and ",
   .amount "not more than" 20000, ", or\n\t\t\t\t\t\timprisonment for 16 months, two years, or three years, or by both the fine and imprisonment in the discretion of the court.", by rfl⟩
def clause3317 : Clause snapshot :=
  ⟨(172, 8), "RTC40211.202351118", 2, "(2) (A) A settlement of any civil surcharge matter in dispute involving a reduction of surcharge or penalties in settlement, the total of which reduction of surcharge and penalties in settlement does ",
   .amount "not exceed" 11500, ", may be approved by the director.", by rfl⟩
def clause3318 : Clause snapshot :=
  ⟨(172, 8), "RTC40211.202351118", 4, "(c) Whenever a reduction of surcharge, or penalties, or total surcharge and penalties in settlement ",
   .amount "in excess of" 500, " is approved pursuant to this section, there shall be placed on file, for at least one\n\t\t\t\t\t\tyear, in the office of the director of the department a public record with respect to that settlement. The public record shall include all of the following information:", by rfl⟩
def clause3319 : Clause snapshot :=
  ⟨(172, 9), "RTC40211.5.201115580", 0, "(a) (1) Beginning on January 1, 2007, the executive director and chief counsel of the board, or their delegates, may compromise any final surcharge liability where the reduction of surcharges is ",
   .amount "or less" 7500, ".", by rfl⟩
def clause3320 : Clause snapshot :=
  ⟨(172, 9), "RTC40211.5.201115580", 1, "(2) Except as provided in paragraph\n\t\t\t\t\t\t(3), the board, upon recommendation by its executive director and chief counsel, jointly, may compromise a final surcharge liability involving a reduction in surcharges ",
   .amount "in excess of" 7500, ". Any recommendation for approval of an offer in compromise that is not either approved or disapproved within 45 days of the submission of the recommendation shall be deemed approved.", by rfl⟩
def clause3321 : Clause snapshot :=
  ⟨(172, 9), "RTC40211.5.201115580", 2, "(3) The board, itself, may by resolution delegate to the executive director and the chief counsel, jointly, the authority to compromise a final surcharge liability in which the reduction of surcharges is ",
   .amount "in excess of" 7500, ", but less than ten thousand dollars ($10,000).", by rfl⟩
def clause3322 : Clause snapshot :=
  ⟨(172, 9), "RTC40211.5.201115580", 2, "(3) The board, itself, may by resolution delegate to the executive director and the chief counsel, jointly, the authority to compromise a final surcharge liability in which the reduction of surcharges is in excess of seven thousand five hundred dollars ($7,500), but ",
   .amount "less than" 10000, ".", by rfl⟩
def clause3323 : Clause snapshot :=
  ⟨(172, 9), "RTC40211.5.201115580", 16, "(j) Whenever a compromise of surcharges or penalties or total surcharges and penalties ",
   .amount "in excess of" 500, " is approved, there shall be placed on file for at least one year in the office of the executive director of the board a public record with respect to that compromise. The public record shall include all of the following information:", by rfl⟩
def clause3324 : Clause snapshot :=
  ⟨(172, 9), "RTC40211.5.201115580", 27, "(l) Any person who, in connection with any offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined ",
   .amount "not more than" 50000, " or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:", by rfl⟩
def clause3325 : Clause snapshot :=
  ⟨(172, 10), "RTC40212.20181815", 1, "(b) (1) (A) The Taxpayers’ Rights Advocate may order the\n\t\t\t\t\t\trelease of any levy or notice to withhold issued pursuant to this part or, within 90 days from the receipt of funds pursuant to a levy or notice to withhold, order the return of any amount ",
   .amount "up to" 2300, " of moneys received, upon his or her finding that the levy or notice to withhold threatens the health or welfare of the taxpayer or his or her spouse and dependents or family.", by rfl⟩
def clause3326 : Clause snapshot :=
  ⟨(172, 10), "RTC40212.20181815", 7, "(B) For purposes of this paragraph, “operative threshold” means an amount that exceeds by ",
   .amount "at least" 100, " the greater of either the amount specified in paragraph (1) or the amount computed pursuant to subparagraph (A) as the operative adjustment to the amount specified in paragraph (1).", by rfl⟩
def clause3327 : Clause snapshot :=
  ⟨(172, 15), "RTC40216.19924389", 10, "(d) Whenever it appears to the court that the taxpayer’s position in the proceeding brought under subdivision (a) is frivolous, the court may impose a\n\t\t\t\t\t\tpenalty against the plaintiff in an amount ",
   .amount "not to exceed" 10000, ". A penalty so imposed shall be paid upon notice and demand from the board and shall be collected as a tax imposed under this part.", by rfl⟩
def clause3328 : Clause snapshot :=
  ⟨(174, 7), "RTC41024.202274714", 1, "Any surcharge collected from\n\t\t\t\t\t\ta service user that has not been remitted to the department shall be deemed a debt owed to the state by the person required to collect and remit that surcharge. Nothing in this part shall impose any obligation upon a service supplier to take any legal action to enforce the collection of the surcharges imposed by this part. The service supplier shall provide the department with amounts uncollected which total ",
   .amount "or more" 3, " on a cumulative basis with respect to a single service user along with the names, addresses, and reasons of the service users refusing to pay the surcharges imposed by this part.", by rfl⟩
def clause3329 : Clause snapshot :=
  ⟨(175, 3), "RTC41052.202274722", 1, "(b) The service supplier shall include a list of any service users who have refused to pay a cumulative total of ",
   .amount "or more" 3, " of the surcharges imposed by this part with each return filing.", by rfl⟩
def clause3330 : Clause snapshot :=
  ⟨(175, 12), "RTC41060.202143274", 0, "(a) Any service supplier whose estimated surcharge liability under this part averages ",
   .amount "or more" 20000, " per month, as determined by the department pursuant to methods of calculation prescribed by the department, shall remit amounts due by an electronic funds transfer under procedures prescribed by the department.", by rfl⟩
def clause3331 : Clause snapshot :=
  ⟨(175, 12), "RTC41060.202143274", 1, "(b) Any\n\t\t\t\t\t\tservice supplier whose estimated surcharge liability under this part averages ",
   .amount "less than" 20000, " per month may elect to remit amounts due by electronic funds transfer with the approval of the department.", by rfl⟩
def clause3332 : Clause snapshot :=
  ⟨(175, 12), "RTC41060.202143274", 6, "(g) In determining whether a\n\t\t\t\t\t\tservice supplier’s estimated surcharge liability averages ",
   .amount "or more" 20000, " per month, the department may consider returns filed pursuant to this part and any other information in the department’s possession.", by rfl⟩
def clause3333 : Clause snapshot :=
  ⟨(176, 9), "RTC41085.1976443", 0, "Any person against whom a determination is made under Article 3 or 4 of this chapter may petition for a redetermination ",
   .deadline false 30, " service upon the person of notice thereof. If a petition for redetermination is not filed within the 30-day period, the determination becomes final at the expiration of the period.", by rfl⟩
def clause3334 : Clause snapshot :=
  ⟨(177, 3), "RTC41100.202274729.5", 0, "(a) If the department determines that any amount, penalty, or interest has been paid more than once or has been erroneously or illegally collected or computed, the department shall set forth that fact in the records of the department, certify the amount collected in excess of the amount legally due and the person from whom it was collected or by whom paid, and credit the excess amount collected or paid on any amounts then due and payable from the person from whom the excess amount was collected or by whom it was paid under this part, and the balance shall be refunded to the person, or their successors, administrators, or executors. Any\n\t\t\t\t\t\tdetermination by the department pursuant to this section with respect to an amount ",
   .amount "in excess of" 50000, " shall be available as a public record for at least 10 days after the effective date of that determination.", by rfl⟩
def clause3335 : Clause snapshot :=
  ⟨(177, 10), "RTC41104.2021432104", 0, "",
   .deadline true 30, " disallowing any claim in whole or in part the department shall give notice of its action to the claimant in the manner prescribed for service of notice of a deficiency determination.", by rfl⟩
def clause3336 : Clause snapshot :=
  ⟨(177, 13), "RTC41107.202247462", 0, "If any amount has been illegally determined either by the person filing the return or by the department, the department shall set forth that fact in its records, certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made, and authorize the cancellation of the amount upon the records of the department. Any determination by the department pursuant to this section with respect to an amount ",
   .amount "in excess of" 50000, " shall be available as a public record for at least 10 days after the effective date of that determination.", by rfl⟩
def clause3337 : Clause snapshot :=
  ⟨(177, 16), "RTC41110.2021432108", 0, "",
   .deadline true 90, " the mailing of the notice of the department’s action upon a claim filed pursuant to Article 1 of this chapter, the claimant may bring an action against the department on the grounds set forth in the claim in a court of competent jurisdiction in any city or city and county of this state in which the Attorney General has an office for the recovery of the whole or any part of the amount with respect to which the claim has been disallowed.", by rfl⟩
def clause3338 : Clause snapshot :=
  ⟨(179, 3), "RTC41132.2000105254", 0, "(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 4 (commencing with Section 41050), or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined ",
   .amount "not more than" 1000, " or imprisoned no more than one year, or both, together with\n\t\t\t\t\t\tthe costs of prosecution:", by rfl⟩
def clause3339 : Clause snapshot :=
  ⟨(179, 20), "RTC41143.2021432135", 0, "Any person who fails or refuses to file a return or report required to be made or who fails or refuses to furnish a supplemental report or other data required by the department, or who renders a false or fraudulent report is guilty of a misdemeanor and may be punished by a fine ",
   .amount "not exceeding" 500, " for each offense.", by rfl⟩
def clause3340 : Clause snapshot :=
  ⟨(179, 21), "RTC41143.4.202274736", 0, "Notwithstanding any other provision of this part, any person who violates this part with intent to defeat or evade the determination of an amount due required by law to be made is guilty of a felony when the amount of tax liability aggregates ",
   .amount "or more" 25000, " in any 12-consecutive-month period. The determination shall be approved by the director or their designee. Each offense shall be punished by a fine of not less than five thousand dollars ($5,000) and not more than twenty thousand\n\t\t\t\t\t\tdollars ($20,000), or imprisonment for 16 months, two years, or three years, or by both the fine and imprisonment in the discretion of the court.", by rfl⟩
def clause3341 : Clause snapshot :=
  ⟨(179, 21), "RTC41143.4.202274736", 0, "Notwithstanding any other provision of this part, any person who violates this part with intent to defeat or evade the determination of an amount due required by law to be made is guilty of a felony when the amount of tax liability aggregates twenty-five thousand dollars ($25,000) or more in any 12-consecutive-month period. The determination shall be approved by the director or their designee. Each offense shall be punished by a fine of ",
   .amount "not less than" 5000, " and not more than twenty thousand\n\t\t\t\t\t\tdollars ($20,000), or imprisonment for 16 months, two years, or three years, or by both the fine and imprisonment in the discretion of the court.", by rfl⟩
def clause3342 : Clause snapshot :=
  ⟨(180, 15), "RTC41171.202351125", 2, "(2) (A) A settlement of any civil surcharge matter in dispute involving a reduction of surcharge or penalties in settlement, the total of which reduction of surcharge and penalties in settlement does ",
   .amount "not exceed" 11500, ", may be approved by the director.", by rfl⟩
def clause3343 : Clause snapshot :=
  ⟨(180, 15), "RTC41171.202351125", 4, "(c) Whenever a reduction of surcharge, or penalties, or total surcharge and penalties in settlement ",
   .amount "in excess of" 500, " is approved pursuant to this section, there shall be placed on file, for at least one\n\t\t\t\t\t\tyear, in the office of the director of the department a public record with respect to that settlement. The public record shall include all of the following information:", by rfl⟩
def clause3344 : Clause snapshot :=
  ⟨(180, 16), "RTC41171.5.202247464", 24, "(m) Whenever a compromise of surcharges or penalties or total\n\t\t\t\t  surcharges and penalties ",
   .amount "in excess of" 500, " is approved, there shall be placed on file for at least one year in the office of the director of the department a public record with respect to that compromise. The public record shall include all of the following information:", by rfl⟩
def clause3345 : Clause snapshot :=
  ⟨(180, 16), "RTC41171.5.202247464", 35, "(o) A person who, in connection with an offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined ",
   .amount "not more than" 50000, " or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:", by rfl⟩
def clause3346 : Clause snapshot :=
  ⟨(180, 17), "RTC41171.5.202247465", 14, "(j) Whenever a compromise of surcharges or penalties or total surcharges and penalties ",
   .amount "in excess of" 500, " is approved, there shall be placed on file for at least one year in the office of the director of the department a public record with respect to that compromise. The public record shall include all of the following information:", by rfl⟩
def clause3347 : Clause snapshot :=
  ⟨(180, 17), "RTC41171.5.202247465", 25, "(l) A person who, in connection with an offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined ",
   .amount "not more than" 50000, " or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of\n\t\t\t\t  investigation and prosecution:", by rfl⟩
def clause3348 : Clause snapshot :=
  ⟨(180, 18), "RTC41172.20181816", 1, "(b) (1) (A) The Taxpayers’ Rights Advocate may order the\n\t\t\t\t\t\trelease of any levy or notice to withhold issued pursuant to this part or, within 90 days from the receipt of funds pursuant to a levy or notice to withhold, order the return of any amount ",
   .amount "up to" 2300, " of moneys received, upon his or her finding that the levy or notice to withhold threatens the health or welfare of the taxpayer or his or her spouse and dependents or family.", by rfl⟩
def clause3349 : Clause snapshot :=
  ⟨(180, 18), "RTC41172.20181816", 7, "(B) For purposes of this paragraph, “operative threshold” means an amount that exceeds by ",
   .amount "at least" 100, " the greater of either the amount specified in paragraph (1) or the amount computed pursuant to subparagraph (A) as the operative adjustment to the amount specified in paragraph (1).", by rfl⟩
def clause3350 : Clause snapshot :=
  ⟨(180, 23), "RTC41176.2021432152", 10, "(d) Whenever it appears to the court that the taxpayer’s position in the proceeding brought under subdivision (a) is frivolous, the court may impose a penalty against the plaintiff in an amount ",
   .amount "not to exceed" 10000, ". A penalty so imposed shall be paid upon notice and demand from the department and shall be collected as a surcharge imposed under this part.", by rfl⟩
def clause3351 : Clause snapshot :=
  ⟨(182, 0), "RTC42101.7.20201795", 0, "(a) Commencing January 1, 2017, a seller, other than a direct seller, with de minimis sales of prepaid mobile telephony services of ",
   .amount "less than" 15000, " during the previous calendar year is not required to collect local charges pursuant to Section 42101.5. The Department of Finance shall annually review and adjust that de minimis sales threshold as necessary to minimize program administration costs and maintain revenues to support program administration and enforcement activities. Any adjustment of the de minimis sales threshold shall become operative on January 1 of the following calendar year. Nothing in this section prevents a seller from collecting and remitting the surcharge on a voluntary basis even if the seller meets the de minimis sales threshold.", by rfl⟩
def clause3352 : Clause snapshot :=
  ⟨(182, 2), "RTC42101.9.20201797", 2, "(c) If a minimal amount of prepaid mobile telephony service is sold for a single, nonitemized price with a mobile telephony service communications device, the seller shall not apply the local charges to the transaction. For these purposes, a service allotment denominated as 10 minutes or less, or ",
   .amount "or less" 5, ", is a minimal amount.", by rfl⟩
def clause3353 : Clause snapshot :=
  ⟨(182, 4), "RTC42102.5.20148859", 1, "(1) In the case of a city, county, or city and county that has adopted an ordinance to impose a charge that applies to prepaid mobile telephony service for access to communication services or access to local “911” emergency telephone systems in the city, county, or city and county at the rate of ",
   .amount "less than" 1, " per month per access line, including any adjustments for inflation, the rate shall be 0 percent.", by rfl⟩
def clause3354 : Clause snapshot :=
  ⟨(183, 5), "RTC423.200347113", 14, "In determining the 1975 base year value under Article XIIIA of the California Constitution for any parcel for comparison, the county may charge a contractholder a fee limited to the reasonable costs of the determination ",
   .amount "not to exceed" 20, " per parcel.", by rfl⟩
def clause3355 : Clause snapshot :=
  ⟨(183, 8), "RTC423.5.198467821", 1, "For the purposes of this section, the income of each acre of land shall be presumed to be ",
   .amount "no less than" 2, ", and the present worth of this income shall not be reduced by the value of any exempt timber on the land.", by rfl⟩
def clause3356 : Clause snapshot :=
  ⟨(184, 22), "RTC43152.6.20247250", 2, "(2) For the 2022–23 fiscal year, the fees imposed under subdivision (j) of Section 25205.2 of the Health and Safety Code collected and administered under Section 43053 are due and payable ",
   .deadline false 30, " the date of assessment and\n\t\t\t\t\t\tevery operator of a facility shall deliver a remittance of the amount of the assessed fee to the California Department of Tax and Fee Administration within that 30-day period.", by rfl⟩
def clause3357 : Clause snapshot :=
  ⟨(185, 0), "RTC43152.8.20217398", 1, "(a) The issuance of a hazardous waste facilities permit or grant of interim status to any facility operator, who has not previously been granted interim status, ",
   .deadline false 30, " the facility permit or grant of interim status is issued.", by rfl⟩
def clause3358 : Clause snapshot :=
  ⟨(185, 14), "RTC43170.20266211", 0, "(a) Any person whose estimated tax liability under this part averages ",
   .amount "or more" 20000, " per month, as determined by the California Department of Tax and Fee Administration pursuant to methods of calculation prescribed by the California Department of Tax and Fee Administration, shall remit amounts due by an electronic funds transfer under procedures prescribed by the California Department of Tax and Fee Administration.", by rfl⟩
def clause3359 : Clause snapshot :=
  ⟨(185, 14), "RTC43170.20266211", 1, "(b) Any person whose estimated tax liability under this part averages ",
   .amount "less than" 20000, " per month may elect to remit amounts due by electronic funds transfer with the approval of the California Department of Tax and Fee Administration.", by rfl⟩
def clause3360 : Clause snapshot :=
  ⟨(185, 14), "RTC43170.20266211", 6, "(g) In determining whether a person’s estimated tax liability averages ",
   .amount "or more" 20000, " per month, the California Department of Tax and Fee Administration may consider tax returns filed pursuant to this part and any other information in the California Department of Tax and Fee Administration’s possession.", by rfl⟩
def clause3361 : Clause snapshot :=
  ⟨(186, 1), "RTC43301.1984170712", 0, "Any person from whom an amount is determined to be due under Article 2 (commencing with Section 43201), or any person directly interested, may petition for a redetermination thereof ",
   .deadline false 30, " service upon him or her of notice of the determination. If a petition for redetermination is not filed within the 30-day period, the amount determined to be due becomes final at the expiration thereof.", by rfl⟩
def clause3362 : Clause snapshot :=
  ⟨(186, 8), "RTC43350.20247261", 0, "If the\n\t\t\t\t\t\tCalifornia Department of Tax and Fee Administration believes that the collection of any amount of tax will be jeopardized by delay, it shall thereupon make a determination of the amount of tax due, noting that fact upon the determination, and the amount of tax shall be immediately due and payable. If the amount of the tax, interest, and penalty specified in the jeopardy determination is not paid, or a petition for redetermination is not filed, ",
   .deadline false 10, " the service upon the taxpayer of notice of the determination, the determination becomes final, and the delinquency penalty and interest provided in Section 43155 or 43155.01 shall attach to the amount of tax specified therein.", by rfl⟩
def clause3363 : Clause snapshot :=
  ⟨(186, 9), "RTC43351.202449985", 0, "The taxpayer against whom a jeopardy determination is made may file a petition for the redetermination thereof, pursuant to Article 4 (commencing with Section 43301), with the California Department of Tax and Fee Administration ",
   .deadline false 10, " the service upon the taxpayer of notice of the determination, but they shall, within the 10-day period, deposit with the California Department of Tax and Fee Administration such security as it deems necessary to insure compliance with the provisions of this part. The security may be sold by the California Department of Tax and Fee Administration at public sale if it becomes necessary in order to recover any amount due under this part. Notice of the sale may be served upon the person who deposited the security in the same manner as prescribed for service of notice by\n\t\t\t\t  Section 43201 or 43201.01. Upon any such sale, the surplus, if any, above the amount due under this part shall be returned to the person who deposited the security.", by rfl⟩
def clause3364 : Clause snapshot :=
  ⟨(186, 10), "RTC43352.19817563", 5, "The application shall be filed ",
   .deadline false 30, " service of the notice of jeopardy determination and shall be in writing and state the specific factual and legal grounds upon which it is founded. The person shall not be required to post any security in order to file the application and to obtain the hearing. However, if the person does not deposit, within the 10-day period prescribed in Section 43351, such security as the board may deem necessary to ensure compliance with this part, the filing of the application shall not operate as a stay of collection activities, except sale of property seized after issuance of the jeopardy determination. Upon a showing of good cause for failure to file a timely\n\t\t\t\t\t\tapplication for administrative hearing, the board may allow a filing of the application and grant the person an administrative hearing. The filing of an application pursuant to this section shall not affect the provisions of Section 43350 relating to the finality date of the determination or to penalty or interest.", by rfl⟩
def clause3365 : Clause snapshot :=
  ⟨(187, 17), "RTC43451.202247471", 0, "If the California Department of Tax and Fee Administration determines that any amount of tax, penalty, or interest has been paid more than once or has been erroneously or illegally collected or computed, the California Department of Tax and Fee Administration shall set forth that fact in the records of the California Department of Tax and Fee Administration, certify the amount collected in excess of what was legally due and the person from whom it was collected or by whom paid, and credit the excess amount collected or paid on any amounts then due from the person from whom the excess amount was collected or by whom it was paid under this part, and the balance shall be refunded to the person, or the person’s successors, administrators, or executors. Any determination by the California Department of Tax and Fee\n\t\t\t\t  Administration pursuant to this section with respect to an amount ",
   .amount "in excess of" 50000, " shall be available as a public record for at least 10 days after the effective date of that determination.", by rfl⟩
def clause3366 : Clause snapshot :=
  ⟨(188, 0), "RTC43454.19817563", 0, "",
   .deadline true 30, " disallowing any claim, in whole or in part, the board shall serve written notice of its action on the claimant, such service to be made as provided by Section 43201.", by rfl⟩
def clause3367 : Clause snapshot :=
  ⟨(188, 5), "RTC43473.19817563", 0, "",
   .deadline true 90, " the mailing of the notice of the board’s action upon a claim for refund or credit, the claimant may bring an action against the board on the grounds set forth in the claim in a court of competent jurisdiction in the County of Sacramento for the recovery of the whole or any part of the amount with respect to which the claim has been disallowed.", by rfl⟩
def clause3368 : Clause snapshot :=
  ⟨(188, 15), "RTC43491.202247472", 0, "If any amount has been illegally determined, either by the person filing the return or by the California Department of Tax and Fee Administration, the California Department of Tax and Fee Administration shall certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made, and authorize the cancellation of the amount upon the records of the California Department of Tax and Fee Administration. Any determination by the California Department of Tax and Fee Administration pursuant to this section with respect to an amount ",
   .amount "in excess of" 50000, " shall be available as a public record for at least 10 days after the effective date of that determination.", by rfl⟩
def clause3369 : Clause snapshot :=
  ⟨(188, 22), "RTC43506.2000105262", 0, "(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 3 (commencing with Section 43151), or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined ",
   .amount "not more than" 1000, " or imprisoned no more than one year, or both, together with\n\t\t\t\t\t\tthe costs of prosecution:", by rfl⟩
def clause3370 : Clause snapshot :=
  ⟨(189, 16), "RTC43522.202351128", 2, "(2) (A) A settlement of any civil tax matter in dispute involving a reduction of tax or penalties in settlement, the total of which reduction of tax and penalties in settlement does ",
   .amount "not exceed" 11500, ", may be approved by the director.", by rfl⟩
def clause3371 : Clause snapshot :=
  ⟨(189, 16), "RTC43522.202351128", 4, "(c) Whenever a reduction of tax, or penalties, or total tax and penalties in settlement ",
   .amount "in excess of" 500, " is approved pursuant to this section, there shall be placed on file, for at least one year, in the office of the director of the\n\t\t\t\t\t\tCalifornia Department of Tax and Fee Administration a public record with respect to that settlement. The public record shall include all of the following information:", by rfl⟩
def clause3372 : Clause snapshot :=
  ⟨(189, 17), "RTC43522.5.201115583", 0, "(a) (1) Beginning on January 1, 2007, the executive director and chief counsel of the board, or their delegates, may compromise any final tax liability where the reduction of tax is ",
   .amount "or less" 7500, ".", by rfl⟩
def clause3373 : Clause snapshot :=
  ⟨(189, 17), "RTC43522.5.201115583", 1, "(2) Except as provided in paragraph (3), the board,\n\t\t\t\t\t\tupon recommendation by its executive director and chief counsel, jointly, may compromise a final tax liability involving a reduction in tax ",
   .amount "in excess of" 7500, ". Any recommendation for approval of an offer in compromise that is not either approved or disapproved within 45 days of the submission of the recommendation shall be deemed approved.", by rfl⟩
def clause3374 : Clause snapshot :=
  ⟨(189, 17), "RTC43522.5.201115583", 2, "(3) The board, itself, may by resolution delegate to the executive director and the chief counsel, jointly, the authority to compromise a final tax liability in which the reduction of tax is ",
   .amount "in excess of" 7500, ", but less than ten thousand dollars ($10,000).", by rfl⟩
def clause3375 : Clause snapshot :=
  ⟨(189, 17), "RTC43522.5.201115583", 2, "(3) The board, itself, may by resolution delegate to the executive director and the chief counsel, jointly, the authority to compromise a final tax liability in which the reduction of tax is in excess of seven thousand five hundred dollars ($7,500), but ",
   .amount "less than" 10000, ".", by rfl⟩
def clause3376 : Clause snapshot :=
  ⟨(189, 17), "RTC43522.5.201115583", 16, "(j) Whenever a compromise of tax or penalties or total tax and penalties ",
   .amount "in excess of" 500, " is approved, there shall be placed on file for at least one year in the office of the executive director of the board a public record with respect to that compromise. The public record shall include all of the following information:", by rfl⟩
def clause3377 : Clause snapshot :=
  ⟨(189, 17), "RTC43522.5.201115583", 27, "(l) Any person who, in connection with any offer or compromise under this section, or offer of that compromise to enter into that agreement,\n\t\t\t\t\t\twillfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined ",
   .amount "not more than" 50000, " or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:", by rfl⟩
def clause3378 : Clause snapshot :=
  ⟨(189, 18), "RTC43523.20181817", 1, "(b) (1) (A)  The Taxpayers’ Rights Advocate may order the\n\t\t\t\t\t\trelease of any levy or notice to withhold issued pursuant to this part or, within 90 days from the receipt of funds pursuant to a levy or notice to withhold, order the return of any amount ",
   .amount "up to" 2300, " of moneys received, upon his or her finding that the levy or notice to withhold threatens the health or welfare of the taxpayer or his or her spouse and dependents or family.", by rfl⟩
def clause3379 : Clause snapshot :=
  ⟨(189, 18), "RTC43523.20181817", 7, "(B) For purposes of this paragraph, “operative threshold” means an amount that exceeds by ",
   .amount "at least" 100, " the greater of either the amount specified in paragraph (1) or the amount computed pursuant to subparagraph (A) as the operative adjustment to the amount specified in paragraph (1).", by rfl⟩
def clause3380 : Clause snapshot :=
  ⟨(189, 23), "RTC43527.199243812", 10, "(d) Whenever it appears to the court that the taxpayer’s position in the proceeding brought under subdivision (a) is frivolous, the court may impose\n\t\t\t\t\t\ta penalty against the plaintiff in an amount ",
   .amount "not to exceed" 10000, ". A penalty so imposed shall be paid upon notice and demand from the board and shall be collected as a tax imposed under this part.", by rfl⟩
def clause3381 : Clause snapshot :=
  ⟨(190, 6), "RTC43602.198249643", 0, "Any person who refuses to furnish any return or report required to be made, or who refuses to furnish a supplemental return or other data required by the board, is guilty of a misdemeanor and subject to a fine in an amount ",
   .amount "not to exceed" 500, " for each offense.", by rfl⟩
def clause3382 : Clause snapshot :=
  ⟨(190, 7), "RTC43603.19817563", 0, "Any person who knowingly or willfully files a false tax return with the board, and any person who refuses to permit the board or any of its representatives to make any inspection or examination for which provision is made in this part, or who fails to keep records as prescribed by the board, or who fails to preserve such records for the inspection of the board for such time as the board deems necessary, or who alters, cancels, or obliterates entries in such records for the purpose of falsifying the records is guilty of a misdemeanor and shall be punished by a fine of ",
   .amount "not less than" 100, " nor more than one\n\t\t\t\t\t thousand dollars ($1,000), or by imprisonment in the county jail for not less than one month nor more than six months, or by both such fine and imprisonment.", by rfl⟩
def clause3383 : Clause snapshot :=
  ⟨(190, 9), "RTC43605.19817563", 0, "Every person convicted for a violation of any of the provisions of this part for which another penalty or punishment is not specifically provided for in this part is guilty of a misdemeanor and shall be punished by a fine of ",
   .amount "not more than" 500, " or by imprisonment in the county jail for not more than six months, or by both such fine and imprisonment.", by rfl⟩
def clause3384 : Clause snapshot :=
  ⟨(190, 10), "RTC43606.201115584", 0, "Every person convicted of a felony for a violation of any of the provisions of this part for which another punishment is not specifically provided for in this part shall be punished by a fine of ",
   .amount "not more than" 5000, ", by imprisonment pursuant to subdivision (h) of Section 1170 of the Penal Code, or by both that fine and imprisonment.", by rfl⟩
def clause3385 : Clause snapshot :=
  ⟨(191, 21), "RTC441.20242172", 0, "(a) Each person owning taxable personal property, other than a manufactured home subject to Part 13 (commencing with Section 5800), having an aggregate cost of ",
   .amount "or more" 100000, " for any assessment year shall file a signed property statement with the assessor. Every person owning personal property that does not require the filing of a property statement or real property shall, upon request of the assessor, file a signed property statement. Failure of the assessor to request or secure the property statement does not render any assessment invalid.", by rfl⟩
def clause3386 : Clause snapshot :=
  ⟨(193, 11), "RTC45160.200551918", 0, "(a) Any person whose estimated fee liability under this part averages ",
   .amount "or more" 20000, " per month, as determined by the board pursuant to methods of calculation prescribed by the board, shall remit amounts due by an electronic funds transfer under procedures prescribed by the board.", by rfl⟩
def clause3387 : Clause snapshot :=
  ⟨(193, 11), "RTC45160.200551918", 1, "(b) Any person whose estimated fee liability under this part averages ",
   .amount "less than" 20000, " per month may elect to remit\n\t\t\t\t\t\tamounts due by electronic funds transfer with the approval of the board.", by rfl⟩
def clause3388 : Clause snapshot :=
  ⟨(193, 11), "RTC45160.200551918", 6, "(g) In determining whether a person’s estimated fee liability averages ",
   .amount "or more" 20000, " per month, the board may consider returns filed pursuant to this part and any other information in the board’s possession.", by rfl⟩
def clause3389 : Clause snapshot :=
  ⟨(194, 2), "RTC4528.199717138", 10, "(3) The total amount of taxes and assessments to be assigned thereby is ",
   .amount "less than" 100, ", unless the parcel is included in a bulk sale.", by rfl⟩
def clause3390 : Clause snapshot :=
  ⟨(194, 6), "RTC45301.198713196", 0, "Any person from whom an amount is determined to be due under Article 2 (commencing with Section 45201), or any person directly interested, may petition for a redetermination thereof ",
   .deadline false 30, " service upon him or her of notice of the determination. If a petition for redetermination is not filed within the 30-day period, the amount determined to be due becomes final at the expiration thereof.", by rfl⟩
def clause3391 : Clause snapshot :=
  ⟨(194, 14), "RTC45351.20045278", 0, "If the board finds and determines that the collection of any amount of fee will be jeopardized by delay, it shall thereupon make a determination of the amount of fee due, noting that fact upon the determination, and the amount of the fee shall be immediately due and payable. If the amount of the fee, interest, and penalty specified in the jeopardy determination is not paid, or a petition for redetermination is not filed, ",
   .deadline false 10, " the service upon the taxpayer of notice of the determination, the determination becomes final, and the delinquency\n\t\t\t\t\t\tpenalty and interest provided in Section 45153 shall attach to the amount of fee specified therein.", by rfl⟩
def clause3392 : Clause snapshot :=
  ⟨(194, 15), "RTC45352.202449993", 0, "The fee payer against whom a jeopardy determination is made may file a petition for the redetermination thereof, pursuant to Article 3 (commencing with Section 45301), with the California Department of Tax and Fee Administration ",
   .deadline false 10, " the service upon the fee payer of notice of the determination, and they shall, within the 10-day period, deposit with the California Department of Tax and Fee Administration that security which the California Department of Tax and Fee Administration deems necessary to insure compliance with this part. The security may be sold by the California Department of Tax and Fee Administration at public sale if it becomes necessary in order to recover any amount due under this part. Notice of the sale may be served upon the person who deposited the security in the same manner\n\t\t\t\t  as prescribed for service of notice by Section 45201. After that sale, the surplus, if any, above the amount due under this part shall be returned to the person who deposited the security.", by rfl⟩
def clause3393 : Clause snapshot :=
  ⟨(194, 16), "RTC45353.198713196", 5, "The application shall be filed ",
   .deadline false 30, " service of the notice of jeopardy determination and shall be in writing and state the specific factual and legal grounds upon which it is founded. The person shall not be required to post any security in order to file the application and to obtain the hearing. However, if the person does not deposit, within the 10-day period prescribed in Section 45352, that security which the board deems necessary to ensure compliance with this part, the filing of the application shall not operate as a stay of collection activities, except for sale of property seized after issuance of the jeopardy determination. Upon a showing of good cause for failure to file a timely\n\t\t\t\t\t\tapplication for an administrative hearing, the board may allow a filing of the application and grant the person an administrative hearing. The filing of an application pursuant to this section does not affect Section 45351, relating to the finality date of the determination or to penalty or interest.", by rfl⟩
def clause3394 : Clause snapshot :=
  ⟨(195, 20), "RTC45651.202247478", 0, "If the department determines that any amount of fee, penalty, or interest has been paid more than once or has been erroneously or illegally collected or computed, the department shall set forth that fact in its records and certify the amount collected in excess of what was legally due and the person from whom it was collected or by whom paid, and credit the excess amount collected or paid on any amounts then due from the person from whom the excess amount was collected or by whom it was paid under this part, and the balance shall be refunded to the person, or the person’s successors, administrators, or executors. Any determination by the department pursuant to this section with respect to an amount ",
   .amount "in excess of" 50000, " shall be available as a public record for at least 10 days after the\n\t\t\t\t  effective date of that determination.", by rfl⟩
def clause3395 : Clause snapshot :=
  ⟨(196, 3), "RTC45654.198713196", 0, "",
   .deadline true 30, " disallowing any claim, in whole or in part, the board shall serve written notice of its action on the claimant pursuant to Section 45201.", by rfl⟩
def clause3396 : Clause snapshot :=
  ⟨(196, 6), "RTC457.19711633", 0, "If the owner, agent, or person in possession neglects to furnish the assessor with the description ",
   .deadline false 10, " the request, the assessor shall cite him to appear before the superior court of the county where the land is situated within five days after service of the citation. On the day named in the citation, to the exclusion of all other business, the court shall proceed to hear his return and answer to the citation.", by rfl⟩
def clause3397 : Clause snapshot :=
  ⟨(196, 9), "RTC45703.198713196", 0, "",
   .deadline true 90, " the mailing of the notice of the board’s action upon a claim for refund or credit, the claimant may bring an action against the board on the grounds set forth in the claim in a court of competent jurisdiction in the County of Sacramento for the recovery of the whole or any part of the amount with respect to which the claim has been disallowed.", by rfl⟩
def clause3398 : Clause snapshot :=
  ⟨(196, 20), "RTC45801.202247479", 0, "If any amount has been illegally determined, either by the person filing the return or by the department, the department shall certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made, and authorize the cancellation of the amount upon the records of the department. Any determination by the department pursuant to this section with respect to an amount ",
   .amount "in excess of" 50000, " shall be available as a public record for at least 10 days after the effective date of that determination.", by rfl⟩
def clause3399 : Clause snapshot :=
  ⟨(197, 2), "RTC45855.5.2000105270", 0, "(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 3 (commencing with Section 45151), or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined ",
   .amount "not more than" 1000, " or imprisoned no more than one year, or both, together with\n\t\t\t\t\t\tthe costs of prosecution:", by rfl⟩
def g3200 := [clause3200, clause3201, clause3202, clause3203, clause3204, clause3205, clause3206, clause3207, clause3208, clause3209, clause3210, clause3211, clause3212, clause3213, clause3214, clause3215, clause3216, clause3217, clause3218, clause3219, clause3220, clause3221, clause3222, clause3223, clause3224, clause3225, clause3226, clause3227, clause3228, clause3229, clause3230, clause3231, clause3232, clause3233, clause3234, clause3235, clause3236, clause3237, clause3238, clause3239, clause3240, clause3241, clause3242, clause3243, clause3244, clause3245, clause3246, clause3247, clause3248, clause3249, clause3250, clause3251, clause3252, clause3253, clause3254, clause3255, clause3256, clause3257, clause3258, clause3259, clause3260, clause3261, clause3262, clause3263, clause3264, clause3265, clause3266, clause3267, clause3268, clause3269, clause3270, clause3271, clause3272, clause3273, clause3274, clause3275, clause3276, clause3277, clause3278, clause3279, clause3280, clause3281, clause3282, clause3283, clause3284, clause3285, clause3286, clause3287, clause3288, clause3289, clause3290, clause3291, clause3292, clause3293, clause3294, clause3295, clause3296, clause3297, clause3298, clause3299, clause3300, clause3301, clause3302, clause3303, clause3304, clause3305, clause3306, clause3307, clause3308, clause3309, clause3310, clause3311, clause3312, clause3313, clause3314, clause3315, clause3316, clause3317, clause3318, clause3319, clause3320, clause3321, clause3322, clause3323, clause3324, clause3325, clause3326, clause3327, clause3328, clause3329, clause3330, clause3331, clause3332, clause3333, clause3334, clause3335, clause3336, clause3337, clause3338, clause3339, clause3340, clause3341, clause3342, clause3343, clause3344, clause3345, clause3346, clause3347, clause3348, clause3349, clause3350, clause3351, clause3352, clause3353, clause3354, clause3355, clause3356, clause3357, clause3358, clause3359, clause3360, clause3361, clause3362, clause3363, clause3364, clause3365, clause3366, clause3367, clause3368, clause3369, clause3370, clause3371, clause3372, clause3373, clause3374, clause3375, clause3376, clause3377, clause3378, clause3379, clause3380, clause3381, clause3382, clause3383, clause3384, clause3385, clause3386, clause3387, clause3388, clause3389, clause3390, clause3391, clause3392, clause3393, clause3394, clause3395, clause3396, clause3397, clause3398, clause3399]
end California.Statute
