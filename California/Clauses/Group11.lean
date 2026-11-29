import California.Snapshot
import California.Reading

namespace California.Statute
open Code
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def clause2200 : Clause snapshot :=
  ⟨(214, 21), "RTC50140.1.2000105285", 2, "(2) ",
   .procedure .activeAgent "A person shall not be treated as financially disabled during any period that the person’s spouse or any other person is authorized to act on behalf of the person in financial matters.", "", by rfl⟩
def clause2201 : Clause snapshot :=
  ⟨(214, 23), "RTC50140.200154350", 2, "(c) ",
   .procedure .writing "Every claim for refund or credit shall be in writing and shall state the specific grounds upon which the claim is founded.", "", by rfl⟩
def clause2202 : Clause snapshot :=
  ⟨(215, 4), "RTC50142.2.199842013", 0, "(a) ",
   .procedure .overpayment "If the board determines that any overpayment has been made intentionally or by reason of carelessness, it shall not allow any interest thereon.", "", by rfl⟩
def clause2203 : Clause snapshot :=
  ⟨(215, 6), "RTC50144.198914426", 0, "",
   .procedure .claimRequired "No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally assessed or collected unless a claim for refund or credit has been filed in accordance with this chapter.", "", by rfl⟩
def clause2204 : Clause snapshot :=
  ⟨(215, 8), "RTC50146.198914426", 0, "",
   .procedure .noAction "If the board fails to mail a notice of action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the board, consider the claim disallowed and may bring an action against the board on the grounds set forth in the claim for the recovery of the whole, or any part of, the amount claimed as an overpayment.", "", by rfl⟩
def clause2205 : Clause snapshot :=
  ⟨(215, 17), "RTC50151.202247495", 1, "(b) ",
   .procedure .publicAfter "Any determination by the department that is in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination.", "", by rfl⟩
def clause2206 : Clause snapshot :=
  ⟨(216, 3), "RTC50155.6.4.201410550", 0, "",
   .procedure .managedInterest "Upon completion of the managed audit and verification by the board, interest on any unpaid liability shall be computed at one-half the rate that would otherwise be imposed for liabilities covered by the audit period.", " Payment of the liabilities and interest shall be made within the time period specified by the board. If the requirements for the managed audit are not satisfied, the board may proceed to examine the records of the feepayer in a manner to be determined by the board\n\t\t\t\t\t\tunder law.", by rfl⟩
def clause2207 : Clause snapshot :=
  ⟨(216, 5), "RTC50156.10.1993589177", 5, "(1) ",
   .meaning "Investigation" .means "any oral or written inquiry directed to any person, organization, or governmental agency", "", by rfl⟩
def clause2208 : Clause snapshot :=
  ⟨(216, 5), "RTC50156.10.1993589177", 6, "(2) ",
   .meaning "Surveillance" .means "the monitoring of persons, places, or events by means of electronic interception, overt or covert observations, or photography, and the use of\n\t\t\t\t\t\tinformants", "", by rfl⟩
def clause2209 : Clause snapshot :=
  ⟨(216, 9), "RTC50156.14.201325310", 3, "(b) Claims pursuant to this section shall be filed within 90 days from the date the bank and third-party charges were incurred by the feepayer. ",
   .procedure .response "Within 30 days from the date the claim is received, the board shall respond to the claim.", " If the board denies the claim, the feepayer shall be notified in writing of the reason or reasons for the denial of the claim.", by rfl⟩
def clause2210 : Clause snapshot :=
  ⟨(216, 13), "RTC50156.18.202247497", 34, "(o) ",
   .window "This section" .ends ⟨2028, 1, 1⟩, "", by rfl⟩
def clause2211 : Clause snapshot :=
  ⟨(216, 14), "RTC50156.18.202247498", 26, "(l) ",
   .window "This section" .startsOn ⟨2028, 1, 1⟩, "", by rfl⟩
def clause2212 : Clause snapshot :=
  ⟨(216, 23), "RTC50156.9.2000105287", 8, "(d) ",
   .procedure .awardBefore "Any proposed award by the board pursuant to subdivision (a) shall be available as a public record for at least 10 days prior to the effective date of the award.", "", by rfl⟩
def clause2213 : Clause snapshot :=
  ⟨(219, 1), "RTC51.5.19901262", 6, "(1) ",
   .meaning "Assessment year" .means "an assessment year as defined in Section 118", "", by rfl⟩
def clause2214 : Clause snapshot :=
  ⟨(219, 1), "RTC51.5.19901262", 7, "(2) ",
   .meaning "Clerical errors" .means "only those defects of a mechanical, mathematical, or clerical nature, not involving judgment as to value, where it can be shown  from papers in the assessor’s office or other evidence that the defect resulted in a base year value that was not intended by the assessor at the time it was determined", "", by rfl⟩
def clause2215 : Clause snapshot :=
  ⟨(220, 9), "RTC53001.20267401", 1, "(a) ",
   .meaning "Department" .means "the California Department of Tax and Fee Administration", "", by rfl⟩
def clause2216 : Clause snapshot :=
  ⟨(220, 9), "RTC53001.20267401", 2, "(b) ",
   .meaning "Fiscal year" .means "the 12-month period beginning on July 1 and ending on the following June 30", "", by rfl⟩
def clause2217 : Clause snapshot :=
  ⟨(220, 9), "RTC53001.20267401", 3, "(c) ",
   .meaning "Gross\n\t\t\t\t\t\t\t income" .means "gross income, as that term is defined in Sections 17071 and 24271, derived from or attributable to this state", "", by rfl⟩
def clause2218 : Clause snapshot :=
  ⟨(220, 18), "RTC5303.201135119", 0, "(a) ",
   .meaning "Aircraft" .means "any contrivance used or designed for the navigation of or for flight in the air which has been flown at least once, other than a parachute or similar emergency safety device", "", by rfl⟩
def clause2219 : Clause snapshot :=
  ⟨(220, 19), "RTC5304.19611703", 0, "",
   .meaning "In this State" .means "within the exterior limits of the State of California, and includes all territory within these limits owned by or ceded to the United States of America", "", by rfl⟩
def clause2220 : Clause snapshot :=
  ⟨(222, 9), "RTC55003.2021432168", 0, "",
   .meaning "Department" .means "the California Department of Tax and Fee Administration", "", by rfl⟩
def clause2221 : Clause snapshot :=
  ⟨(222, 10), "RTC55004.19924071", 0, "",
   .meaning "Feepayer" .means "any person liable for the payment of the fees collected pursuant to this part", "", by rfl⟩
def clause2222 : Clause snapshot :=
  ⟨(222, 16), "RTC55041.5.202247499", 1, "(b) ",
   .procedure .exemptRequest "If the department makes an extension pursuant to subdivision (a), any person in an area identified in a state of emergency proclamation shall not be required to file a request for the extension.", "", by rfl⟩
def clause2223 : Clause snapshot :=
  ⟨(222, 18), "RTC55042.5.2021432169", 5, "(c) ",
   .procedure .businessDay "For purposes of this section, “business day” means any day other than a Saturday, Sunday, or any day designated as a state holiday.", "", by rfl⟩
def clause2224 : Clause snapshot :=
  ⟨(222, 19), "RTC55044.2022474100", 3, "(2) ",
   .procedure .emergencyWindow "The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.", "", by rfl⟩
def clause2225 : Clause snapshot :=
  ⟨(222, 23), "RTC55046.5.2022474101", 3, "(2) ",
   .procedure .emergencyWindow "The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.", "", by rfl⟩
def clause2226 : Clause snapshot :=
  ⟨(223, 0), "RTC55050.200551921", 2, "(c) Any person remitting amounts due pursuant to subdivision (a) or (b) shall perform electronic funds transfer in compliance with the due dates prescribed for the payment of the fee. Payment is deemed complete on the date the electronic funds transfer is initiated if settlement to the state’s demand account occurs on or before the banking day following the date the transfer is initiated. ",
   .procedure .lateSettlement "If settlement to the state’s demand account does not occur on or before the banking day following the date the transfer is initiated, payment is deemed to occur on the date settlement occurs.", "", by rfl⟩
def clause2227 : Clause snapshot :=
  ⟨(223, 2), "RTC55052.200092371", 1, "(b) ",
   .meaning "Automated clearinghouse" .means "any federal reserve bank, or an organization established in agreement with the National Automated Clearing House Association, that operates as a clearinghouse for transmitting or receiving entries between banks or bank accounts and which authorizes an electronic transfer of funds between these banks or bank accounts", "", by rfl⟩
def clause2228 : Clause snapshot :=
  ⟨(223, 4), "RTC55061.2024499111", 1, "(b) ",
   .procedure .negligence "If any part of the deficiency for which a determination of an additional amount due is found to have been occasioned by negligence or intentional disregard of this part or authorized regulations, a penalty of 10 percent of the amount of the determination shall be added, plus interest as provided in subdivision (a).", "", by rfl⟩
def clause2229 : Clause snapshot :=
  ⟨(223, 9), "RTC55082.19924071", 0, "",
   .procedure .writing "Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded.", " The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision upon the petition for redetermination.", by rfl⟩
def clause2230 : Clause snapshot :=
  ⟨(223, 9), "RTC55082.19924071", 0, "Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded. ",
   .procedure .amendment "The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision upon the petition for redetermination.", "", by rfl⟩
def clause2231 : Clause snapshot :=
  ⟨(223, 10), "RTC55083.19924071", 0, "",
   .procedure .hearing "If a petition for redetermination is filed within the 30-day period, the board shall reconsider the amount determined to be due, and if the person has so requested in his or her petition, the board shall grant him or her an oral hearing and shall give him or her 10 days’ notice of the time and place of the hearing.", " The board may continue the hearing from time to time as may be necessary.", by rfl⟩
def clause2232 : Clause snapshot :=
  ⟨(223, 12), "RTC55085.19924071", 0, "",
   .procedure .finality "The order or decision of the board upon a petition for redetermination shall become final 30 days after service upon the petitioner of notice thereof.", "", by rfl⟩
def clause2233 : Clause snapshot :=
  ⟨(224, 21), "RTC55222.1.2000105293", 2, "(2) ",
   .procedure .activeAgent "A person shall not be treated as financially disabled during any period that the person’s spouse or any other person is authorized to act on behalf of the person in financial matters.", "", by rfl⟩
def clause2234 : Clause snapshot :=
  ⟨(224, 23), "RTC55222.200154353", 2, "(c) ",
   .procedure .writing "Every claim for refund or credit shall be in writing and shall state the specific grounds upon which the claim is founded.", "", by rfl⟩
def clause2235 : Clause snapshot :=
  ⟨(225, 1), "RTC55223.19924071", 0, "",
   .procedure .waiver "Failure to file a claim within the time prescribed in this article constitutes a waiver of all demands against the state on account of the overpayment.", "", by rfl⟩
def clause2236 : Clause snapshot :=
  ⟨(225, 4), "RTC55226.199842014", 0, "(a) ",
   .procedure .overpayment "If the board determines that any overpayment has been made intentionally or by reason of carelessness, it shall not allow any interest thereon.", "", by rfl⟩
def clause2237 : Clause snapshot :=
  ⟨(225, 5), "RTC55242.19924071", 0, "",
   .procedure .claimRequired "No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally assessed or collected unless a claim for refund or credit has been duly filed.", "", by rfl⟩
def clause2238 : Clause snapshot :=
  ⟨(225, 7), "RTC55244.19924071", 0, "",
   .procedure .noAction "If the board fails to mail notice of action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the board, consider the claim disallowed and bring an action against the board on the grounds set forth in the claim for the recovery of the whole or any part of the amount claimed as an overpayment.", "", by rfl⟩
def clause2239 : Clause snapshot :=
  ⟨(225, 8), "RTC55245.19924071", 0, "",
   .procedure .waiver "Failure to bring suit or action within the time specified in this article constitutes a waiver of all demands against the state on account of any alleged overpayments.", "", by rfl⟩
def clause2240 : Clause snapshot :=
  ⟨(225, 16), "RTC55281.2022474106", 1, "(b) ",
   .procedure .publicAfter "Any determination by the department that is in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination.", "", by rfl⟩
def clause2241 : Clause snapshot :=
  ⟨(226, 2), "RTC55306.4.201410555", 0, "",
   .procedure .managedInterest "Upon completion of the managed audit and verification by the board, interest on any unpaid liability shall be computed at one-half the rate that would otherwise be imposed for liabilities covered by the audit period.", " Payment of the liabilities and interest shall be made within the time period specified by the board. If the requirements for the managed audit are not satisfied, the board may proceed to examine the records of the feepayer in a manner to be determined by the board\n\t\t\t\t\t\tunder law.", by rfl⟩
def clause2242 : Clause snapshot :=
  ⟨(226, 12), "RTC55330.2000105295", 8, "(d) ",
   .procedure .awardBefore "Any proposed award by the board pursuant to this section shall be available as a public record for at least 10 days prior to the effective date of the award.", "", by rfl⟩
def clause2243 : Clause snapshot :=
  ⟨(226, 13), "RTC55331.19924071", 5, "(1) ",
   .meaning "Investigation" .means "any oral or written inquiry directed to any person, organization, or governmental agency", "", by rfl⟩
def clause2244 : Clause snapshot :=
  ⟨(226, 13), "RTC55331.19924071", 6, "(2) ",
   .meaning "Surveillance" .means "the monitoring of persons, places, or events by means of electronic interception, overt or covert observations, or photography, and the use of\n\t\t\t\t\t\tinformants", "", by rfl⟩
def clause2245 : Clause snapshot :=
  ⟨(226, 15), "RTC55332.5.2022474107", 37, "(q) ",
   .window "This section" .ends ⟨2028, 1, 1⟩, "", by rfl⟩
def clause2246 : Clause snapshot :=
  ⟨(226, 16), "RTC55332.5.2022474108", 29, "(n) ",
   .window "This section" .startsOn ⟨2028, 1, 1⟩, "", by rfl⟩
def clause2247 : Clause snapshot :=
  ⟨(226, 20), "RTC55335.201325311", 3, "(b) Claims pursuant to this section shall be filed within 90 days from the date the bank and third-party charges were incurred by the taxpayer. ",
   .procedure .response "Within 30 days from the date the claim is received, the board shall respond to the claim.", " If the board denies the claim, the taxpayer shall be notified in writing of the reason or reasons for the denial of the claim.", by rfl⟩
def clause2248 : Clause snapshot :=
  ⟨(227, 2), "RTC55363.5.20135322", 7, "(2) ",
   .meaning "Electronic cash register" .means "a device that keeps a register or supporting documents through the means of an electronic device or computer system designed to record transaction data for the purpose of computing, compiling, or processing retail sales transaction data in whatever manner", "", by rfl⟩
def clause2249 : Clause snapshot :=
  ⟨(227, 2), "RTC55363.5.20135322", 8, "(3) ",
   .meaning "Phantom-ware" .means "a hidden, preinstalled, or installed at a later time programming option embedded in the operating system of an electronic cash register or hardwired into the electronic cash register\n\t\t\t\t\t that can be used to create a virtual second till or may eliminate or manipulate transaction records that may or may not be preserved in digital formats to represent the true or manipulated record of transactions in the electronic cash register", "", by rfl⟩
def clause2250 : Clause snapshot :=
  ⟨(227, 2), "RTC55363.5.20135322", 9, "(4) ",
   .meaning "Transaction data" .includes "information regarding items purchased by a customer, the price for each item, a taxability determination for each item, a segregated tax or fee amount for each of the items subject to the tax or fee, the amount of cash or credit tendered, the net amount returned to the customer in change, the date and time of the purchase, the name, address, and identification number of the vendor, and the receipt or invoice number of the transaction", "", by rfl⟩
def clause2251 : Clause snapshot :=
  ⟨(227, 11), "RTC5705.1972665", 0, "",
   .meaning "Annual tax" .means "a tax that is imposed on the owner for any racehorse domiciled in the State of California", "", by rfl⟩
def clause2252 : Clause snapshot :=
  ⟨(227, 12), "RTC5706.1972665", 0, "",
   .meaning "Current calendar year" .means "the yearly period from the first day of January to the last day of December, inclusive for which the tax is imposed", "", by rfl⟩
def clause2253 : Clause snapshot :=
  ⟨(227, 13), "RTC5707.1972665", 0, "",
   .meaning "Previous calendar year" .means "the calendar year immediately preceding the calendar year for which the annual tax is imposed", "", by rfl⟩
def clause2254 : Clause snapshot :=
  ⟨(227, 14), "RTC5710.1972665", 0, "",
   .meaning "Stallion" .means "any racehorse which, during the two previous calendar years, has serviced three or more different broodmares for the purpose of producing a racehorse", "", by rfl⟩
def clause2255 : Clause snapshot :=
  ⟨(227, 15), "RTC5711.1972665", 0, "",
   .meaning "Producing broodmare" .means "a racehorse mare which, during the previous calendar year, has produced a live foal", "", by rfl⟩
def clause2256 : Clause snapshot :=
  ⟨(227, 16), "RTC5712.1972665", 0, "",
   .meaning "Nonproducing broodmare" .means "a racehorse mare which has not produced a live foal during the previous calendar year", "", by rfl⟩
def clause2257 : Clause snapshot :=
  ⟨(227, 17), "RTC5713.1972665", 0, "",
   .meaning "Stakes-winning broodmare" .means "a broodmare which has won at any time during her life a race with a purse to which owners of participating horses have contributed nomination, entry, or starting fees or a recognized stakes race in which all entrants raced by invitation", "", by rfl⟩
def clause2258 : Clause snapshot :=
  ⟨(227, 18), "RTC5714.1972665", 0, "",
   .meaning "Stakes-producing broodmare" .means "a broodmare which has produced at any time during her life a racehorse which has won a race with a purse to which owners of participating horses have contributed nomination, entry, or starting fees or a recognized stakes race in which all entrants raced by invitation", "", by rfl⟩
def clause2259 : Clause snapshot :=
  ⟨(227, 20), "RTC5716.1972665", 0, "",
   .meaning "Yearling" .means "a racehorse which was foaled during the previous calendar year", "", by rfl⟩
def clause2260 : Clause snapshot :=
  ⟨(227, 21), "RTC5716.5.1972665", 0, "",
   .meaning "Foal" .means "a racehorse which is foaled during the current calendar year", "", by rfl⟩
def clause2261 : Clause snapshot :=
  ⟨(227, 22), "RTC5717.1972665", 0, "",
   .meaning "Active racehorse" .means "a racehorse which has participated in a horseracing contest on which parimutuel wagering was permitted during the previous calendar year", "", by rfl⟩
def clause2262 : Clause snapshot :=
  ⟨(227, 23), "RTC5718.1972665", 0, "",
   .meaning "Nonactive racehorse" .means "any racehorse which has not participated in any horseracing contest on which parimutuel wagering was permitted during the previous calendar year, except a racehorse three years of age or younger", "", by rfl⟩
def clause2263 : Clause snapshot :=
  ⟨(228, 0), "RTC5719.19711759", 0, "",
   .meaning "Live foal" .means "a foal which has lived for a period of three days or more", "", by rfl⟩
def clause2264 : Clause snapshot :=
  ⟨(228, 21), "RTC5802.200277536.5", 4, "(e) ",
   .window "This section" .startsOn ⟨1999, 1, 1⟩, "", by rfl⟩
def clause2265 : Clause snapshot :=
  ⟨(230, 5), "RTC60003.1.20095457", 0, "",
   .meaning "Fuel production facility" .means "a facility, other than a refinery, in which diesel fuel is produced", "", by rfl⟩
def clause2266 : Clause snapshot :=
  ⟨(230, 7), "RTC60004.199491217", 0, "",
   .meaning "Refinery" .means "a facility used to produce diesel fuel from crude oil, unfinished oils, natural gas liquids, or other hydrocarbons and from which diesel fuel may be removed by pipeline, by vessel, or at a rack", "", by rfl⟩
def clause2267 : Clause snapshot :=
  ⟨(230, 8), "RTC60005.199491217", 0, "",
   .meaning "Approved terminal or refinery" .means "a terminal or refinery that is operated, respectively, by a diesel fuel registrant that is a terminal operator, or by a diesel fuel registrant that is a refiner", "", by rfl⟩
def clause2268 : Clause snapshot :=
  ⟨(230, 9), "RTC60006.199491217", 0, "",
   .meaning "Rack" .means "a mechanism for delivering diesel fuel from a refinery or terminal into a truck, trailer, railroad car, or other means of nonbulk transfer", "", by rfl⟩
def clause2269 : Clause snapshot :=
  ⟨(230, 11), "RTC60008.199549738", 0, "",
   .meaning "Person" .includes "any individual, firm, partnership, joint venture, limited liability company, association, corporation, estate, trust, business trust, receiver, syndicate, this state, any county, city and county, municipality, district, or other political subdivision thereof, or any other group or combination acting as a unit", "", by rfl⟩
def clause2270 : Clause snapshot :=
  ⟨(230, 12), "RTC60009.199491217", 0, "",
   .meaning "Terminal operator" .includes "any person that owns, operates, or otherwise controls a terminal", "", by rfl⟩
def clause2271 : Clause snapshot :=
  ⟨(230, 15), "RTC60011.199491217", 0, "",
   .meaning "Refiner" .includes "any person that owns, operates, or otherwise controls a refinery", "", by rfl⟩
def clause2272 : Clause snapshot :=
  ⟨(230, 16), "RTC60012.2000105350", 0, "",
   .meaning "Blender" .includes "any person that produces or converts blended diesel fuel outside the bulk transfer/terminal system", "", by rfl⟩
def clause2273 : Clause snapshot :=
  ⟨(230, 19), "RTC60015.200142938", 0, "",
   .meaning "Diesel fuel registrant" .includes "any enterer, positionholder, refiner, throughputter, or terminal operator, that is licensed as a supplier pursuant to Section 60131", "", by rfl⟩
def clause2274 : Clause snapshot :=
  ⟨(230, 20), "RTC60016.199491217", 0, "",
   .meaning "Highway" .includes "any way or place, of whatever nature, that is publicly maintained and open to the use of the public for purposes of vehicular travel", "", by rfl⟩
def clause2275 : Clause snapshot :=
  ⟨(230, 22), "RTC60018.199491217", 0, "",
   .meaning "Fuel tank" .means "any receptacle on a motor vehicle from which fuel is supplied for the operation of the motor vehicle", "", by rfl⟩
def clause2276 : Clause snapshot :=
  ⟨(230, 23), "RTC60019.199491217", 0, "",
   .meaning "Motor vehicle" .includes "every self-propelled vehicle operated or suitable for operation on the highway, except a vehicle used exclusively upon stationary rails or tracks", "", by rfl⟩
def clause2277 : Clause snapshot :=
  ⟨(231, 2), "RTC60022.200360517", 2, "",
   .meaning "Diesel fuel" .excludes "kerosene, gasoline, liquified petroleum gas, natural gas in liquid or gaseous form, or alcohol", "", by rfl⟩
def clause2278 : Clause snapshot :=
  ⟨(231, 2), "RTC60022.200360517", 3, "(b) ",
   .window "This section" .startsOn ⟨2007, 1, 1⟩, "", by rfl⟩
def clause2279 : Clause snapshot :=
  ⟨(231, 3), "RTC60023.200185", 1, "(b) ",
   .window "This section" .startsOn ⟨2007, 1, 1⟩, "", by rfl⟩
def clause2280 : Clause snapshot :=
  ⟨(231, 4), "RTC60024.199491217", 0, "",
   .meaning "Colorless marker" .means "material that does not reveal its presence until the diesel fuel into which it is introduced is subjected to a special test", "", by rfl⟩
def clause2281 : Clause snapshot :=
  ⟨(231, 5), "RTC60025.200142940", 0, "",
   .meaning "Gallon" .means "the United States gallon of 231 cubic inches or the volumetric gallon adjusted to 60 degrees Fahrenheit when the invoice and settlement are made on the temperature corrected gallonage", "", by rfl⟩
def clause2282 : Clause snapshot :=
  ⟨(231, 6), "RTC60026.199491217", 0, "",
   .meaning "Diesel-powered highway vehicle" .means "a motor vehicle that is operated by a diesel-powered engine on a highway", "", by rfl⟩
def clause2283 : Clause snapshot :=
  ⟨(231, 8), "RTC60029.199491217", 0, "",
   .meaning "Bulk transfer" .means "any transfer of diesel fuel by pipeline or vessel", "", by rfl⟩
def clause2284 : Clause snapshot :=
  ⟨(231, 9), "RTC6003.194136", 0, "",
   .meaning "Sales tax" .means "the tax imposed by Chapter 2 of this part", "", by rfl⟩
def clause2285 : Clause snapshot :=
  ⟨(231, 11), "RTC60031.199491217", 0, "",
   .meaning "Dyed diesel fuel" .means "diesel fuel that is dyed under United States Environmental Protection Agency or the Internal Revenue Service rules for high sulphur diesel fuel or low sulphur diesel fuel or any other requirements subsequently set by the United States Environmental Protection Agency or the Internal Revenue Service and considered destined for nontaxable, off-highway uses", "", by rfl⟩
def clause2286 : Clause snapshot :=
  ⟨(231, 12), "RTC60032.199491217", 0, "",
   .meaning "Undyed diesel fuel" .means "diesel fuel that is not subject to the United States Environmental Protection Agency or Internal Revenue Service diesel fuel dyeing requirements", "", by rfl⟩
def clause2287 : Clause snapshot :=
  ⟨(231, 15), "RTC60035.199491217", 0, "",
   .meaning "Throughputter" .means "any person that owns diesel fuel within the bulk transfer/terminal system (other than in a terminal) or is a position holder", "", by rfl⟩
def clause2288 : Clause snapshot :=
  ⟨(231, 16), "RTC60036.199491217", 0, "",
   .meaning "Ultimate vendor" .means "a person that sells undyed diesel fuel to the user of the diesel fuel (the ultimate purchaser) for use on a farm for farming purposes or for use in an exempt bus operation", "", by rfl⟩
def clause2289 : Clause snapshot :=
  ⟨(231, 17), "RTC60037.199491217", 0, "",
   .meaning "Ultimate purchaser" .means "a person that uses diesel fuel for use on a farm for farming purposes or an exempt bus operator that uses diesel fuel in an exempt bus operation", "", by rfl⟩
def clause2290 : Clause snapshot :=
  ⟨(231, 18), "RTC60038.199491217", 0, "",
   .meaning "Registered ultimate vendor" .means "a person that is licensed as an ultimate vendor pursuant to Section 60151", "", by rfl⟩
def clause2291 : Clause snapshot :=
  ⟨(231, 20), "RTC6004.194136", 0, "",
   .meaning "Use tax" .means "the tax imposed by Chapter 3 of this part", "", by rfl⟩
def clause2292 : Clause snapshot :=
  ⟨(231, 21), "RTC60040.199491217", 0, "",
   .meaning "Exempt bus operator" .includes "any person that owns, operates, or controls an exempt bus operation", "", by rfl⟩
def clause2293 : Clause snapshot :=
  ⟨(231, 22), "RTC60041.19977610", 0, "",
   .meaning "Train operator" .includes "any person that owns, operates, or controls a diesel-powered train and is licensed as a railroad by a state or federal agency", "", by rfl⟩
def clause2294 : Clause snapshot :=
  ⟨(232, 0), "RTC60043.200551922", 0, "(a) ",
   .meaning "Government entity" .means "this state and its political subdivisions except for a political subdivision that is only an exempt bus operator", "", by rfl⟩
def clause2295 : Clause snapshot :=
  ⟨(232, 1), "RTC60044.1995344", 0, "",
   .meaning "Retail vendor" .means "any person who sells to a highway vehicle operator diesel fuel delivered in this state into a storage tank or into a fuel tank of a diesel-powered highway vehicle and at the time of sale collects diesel fuel tax from the highway vehicle operator", "", by rfl⟩
def clause2296 : Clause snapshot :=
  ⟨(232, 2), "RTC60047.1.200142944", 0, "",
   .meaning "Pipeline operator" .includes "any person that owns, operates, or otherwise controls a pipeline", "", by rfl⟩
def clause2297 : Clause snapshot :=
  ⟨(232, 3), "RTC60047.200142943", 0, "",
   .meaning "Pipeline" .means "a fuel distribution system that moves diesel fuel, in the bulk, through a pipe, from a refinery to a terminal, from a terminal to another terminal, from a vessel to a terminal, or from a refinery or terminal to a vessel", "", by rfl⟩
def clause2298 : Clause snapshot :=
  ⟨(232, 6), "RTC60049.1.200142948", 0, "",
   .meaning "Vessel operator" .means "any person that operates or otherwise controls a vessel", "", by rfl⟩
def clause2299 : Clause snapshot :=
  ⟨(232, 7), "RTC60049.200142947", 0, "",
   .meaning "Vessel" .means "a waterborne vessel used for transporting diesel fuel", "", by rfl⟩
def clause2300 : Clause snapshot :=
  ⟨(232, 8), "RTC6005.1994120046", 0, "",
   .meaning "Person" .includes "any individual, firm, partnership, joint venture, limited liability company, association, social club, fraternal organization, corporation, estate, trust, business trust, receiver, assignee for the benefit of creditors, trustee, trustee in bankruptcy, syndicate, the United States, this state, any county, city and county, municipality, district, or other political subdivision of the state, or any other group or combination acting as a unit", "", by rfl⟩
def clause2301 : Clause snapshot :=
  ⟨(232, 9), "RTC60050.1.199491217", 2, "(1) ",
   .meaning "Storing" .includes "the possession in a storage facility, except an approved terminal or refinery, or a container of any kind, including the fuel tanks of motor vehicles, of undyed diesel fuel and the undyed diesel fuel purchased from and invoiced by the seller prior to July 1, 1995, and in transit on that date", "", by rfl⟩
def clause2302 : Clause snapshot :=
  ⟨(232, 9), "RTC60050.1.199491217", 3, "(2) ",
   .meaning "Owning" .means "having title to the undyed diesel fuel", "", by rfl⟩
def clause2303 : Clause snapshot :=
  ⟨(232, 9), "RTC60050.1.199491217", 4, "(3) ",
   .meaning "Wholesaler" .means "any person who sells diesel fuel in this state for resale to a retailer or to a person who is not a retailer and subsequently uses the diesel fuel and was required to be licensed under Part 3 (commencing with Section 8601) as a wholesaler as in effect on June 30, 1995", "", by rfl⟩
def clause2304 : Clause snapshot :=
  ⟨(232, 10), "RTC60050.2.2017533", 2, "(1) ",
   .meaning "Owning" .means "having title to the diesel fuel", "", by rfl⟩
def clause2305 : Clause snapshot :=
  ⟨(232, 10), "RTC60050.2.2017533", 3, "(2) ",
   .meaning "Retailer" .means "any person who sells diesel fuel in this state to a person who subsequently uses the diesel fuel", "", by rfl⟩
def clause2306 : Clause snapshot :=
  ⟨(232, 10), "RTC60050.2.2017533", 5, "(4) ",
   .meaning "Wholesaler" .means "any person who sells diesel fuel in this state for resale to a\n\t\t\t\t\t retailer or to a person who is not a retailer and subsequently uses the diesel fuel", "", by rfl⟩
def clause2307 : Clause snapshot :=
  ⟨(232, 23), "RTC6006.2026232", 19, "(j) ",
   .window "The amendments made to this section by the act adding this subdivision" .startsOn ⟨2027, 1, 1⟩, "", by rfl⟩
def clause2308 : Clause snapshot :=
  ⟨(233, 10), "RTC6008.194136", 0, "",
   .meaning "Storage" .includes "any keeping or retention in this State for any purpose except sale in the regular course of business or subsequent use solely outside this State of tangible personal property purchased from a retailer", "", by rfl⟩
def clause2309 : Clause snapshot :=
  ⟨(233, 12), "RTC6009.19652", 0, "",
   .meaning "Use" .includes "the exercise of any right or power over tangible personal property incident to the ownership of that property, and also includes the possession of, or the exercise of any right or power over, tangible personal property by a lessee under a lease, except that it does not include the sale of that property in the regular course of business", "", by rfl⟩
def clause2310 : Clause snapshot :=
  ⟨(233, 13), "RTC6009.2.20154273", 1, "(b) ",
   .meaning "Convicted purchaser" .means "a person convicted of a counterfeiting offense, including, but not limited to, a violation under Section 350 or 653w of the Penal Code or Section 2318, 2319, or 2320 of Title 18 of the United States Code on or after the date of purchase", "", by rfl⟩
def clause2311 : Clause snapshot :=
  ⟨(233, 14), "RTC6009.2026233", 0, "(a) ",
   .meaning "Use" .includes "the exercise of any right or power over tangible personal property incident to the ownership of that property, and also includes the possession of, or the exercise of any right or power over, tangible personal property by a lessee under a lease, except that it does not include the sale of that property in the regular course of business", "", by rfl⟩
def clause2312 : Clause snapshot :=
  ⟨(233, 14), "RTC6009.2026233", 2, "(c) ",
   .window "The amendments made to this section by the act adding this subdivision" .startsOn ⟨2027, 1, 1⟩, "", by rfl⟩
def clause2313 : Clause snapshot :=
  ⟨(233, 15), "RTC6009.5.2026234", 1, "(b) ",
   .window "This section" .startsOn ⟨2027, 1, 1⟩, "", by rfl⟩
def clause2314 : Clause snapshot :=
  ⟨(233, 22), "RTC6010.2026235", 17, "(h) ",
   .window "The amendments made to this section by the act adding this subdivision" .startsOn ⟨2027, 1, 1⟩, "", by rfl⟩
def clause2315 : Clause snapshot :=
  ⟨(234, 3), "RTC6010.5.1.2026237", 2, "(c) ",
   .window "This section" .startsOn ⟨2027, 1, 1⟩, "", by rfl⟩
def clause2316 : Clause snapshot :=
  ⟨(234, 5), "RTC6010.5.2026236", 15, "(c) ",
   .window "The amendments made to this section by the act adding this subdivision" .startsOn ⟨2027, 1, 1⟩, "", by rfl⟩
def clause2317 : Clause snapshot :=
  ⟨(234, 7), "RTC6010.6.198811571", 6, "(1) ",
   .meaning "Motion picture" .means "any audiovisual work (at any stage of the production thereof) consisting of a series of related images, either on film, tape, or other embodiment, whether photographic, or otherwise, and for these purposes, includes all physical materials comprising part of, or synchronized with, the motion picture, including the original, duplicate, and other negatives, intermediary film products, tapes, prints and original, duplicate, and other sound or visual recordings created to accompany the pictorial material depicted in the motion picture", "", by rfl⟩
def clause2318 : Clause snapshot :=
  ⟨(234, 7), "RTC6010.6.198811571", 7, "(2) ",
   .meaning "Produce or production of any qualified motion picture" .means "to originate, create, invent, design, devise, develop, photograph, edit, record, imprint, adapt, alter, make, process, fabricate, assemble, construct, or manufacture all or any part of that qualified motion picture by any means, method, or devise of any kind or\n\t\t\t\t\t character, whether before or after commencement of principal photography", "", by rfl⟩
def clause2319 : Clause snapshot :=
  ⟨(234, 7), "RTC6010.6.198811571", 10, "(5) ",
   .meaning "Transfer" .means "any change of title or possession in any manner or form by any means\n\t\t\t\t\t whatsoever, conditional or otherwise, including, but not limited to, any sale, assignment, exchange, lease, license, or barter", "", by rfl⟩
def clause2320 : Clause snapshot :=
  ⟨(234, 10), "RTC6010.8.20252116", 3, "(c) ",
   .window "This section" .ends ⟨2028, 1, 1⟩, "", by rfl⟩
def clause2321 : Clause snapshot :=
  ⟨(234, 11), "RTC6010.8.20252117", 1, "(b) ",
   .window "This section" .startsOn ⟨2028, 1, 1⟩, "", by rfl⟩
def clause2322 : Clause snapshot :=
  ⟨(234, 12), "RTC6010.9.198212742", 2, "(a) ",
   .meaning "Storage media" .includes "punched cards, tapes, discs, diskettes, or drums on which computer programs may be embodied or stored", "", by rfl⟩
def clause2323 : Clause snapshot :=
  ⟨(234, 12), "RTC6010.9.198212742", 3, "(b) ",
   .meaning "Computer" .excludes "tape-controlled automatic drilling, milling, or other manufacturing machinery or equipment", "", by rfl⟩
def clause2324 : Clause snapshot :=
  ⟨(234, 12), "RTC6010.9.198212742", 4, "(c) ",
   .meaning "Computer program" .means "the complete plan for the solution of a problem, such as the complete sequence of automatic data-processing equipment instructions necessary to solve a problem and includes both systems and application programs and subdivisions, such as assemblers, compilers, routines, generators, and utility programs", "", by rfl⟩
def clause2325 : Clause snapshot :=
  ⟨(234, 13), "RTC6010.9.2026238", 3, "(2) ",
   .meaning "Computer" .means "an electronic device, including word processing equipment, that is programmable and includes a processor (CPU) and internal memory", "", by rfl⟩
def clause2326 : Clause snapshot :=
  ⟨(234, 13), "RTC6010.9.2026238", 4, "(3) ",
   .meaning "Computer software" .means "a set of coded instructions designed to cause a computer or automatic data processing equipment to perform a task", "", by rfl⟩
def clause2327 : Clause snapshot :=
  ⟨(234, 13), "RTC6010.9.2026238", 5, "(4) (A) ",
   .meaning "Custom computer software" .means "computer software prepared to the special order of a single customer and includes those services represented by separately stated charges for modifications to existing prewritten computer software that are prepared to the special order of the customer", "", by rfl⟩
def clause2328 : Clause snapshot :=
  ⟨(234, 13), "RTC6010.9.2026238", 7, "(c) ",
   .window "The amendments made to this section by the act adding this subdivision" .startsOn ⟨2027, 1, 1⟩, "", by rfl⟩
def clause2329 : Clause snapshot :=
  ⟨(234, 14), "RTC60100.199555574", 26, "(1) ",
   .meaning "Carrier" .means "a person or firm engaged in the business of transporting for compensation property owned by other persons, and includes both common and contract carriers", "", by rfl⟩
def clause2330 : Clause snapshot :=
  ⟨(234, 14), "RTC60100.199555574", 27, "(2) ",
   .meaning "Forwarding agent" .means "a person or firm engaged in the business of preparing property for shipment or arranging for its shipment", "", by rfl⟩
def clause2331 : Clause snapshot :=
  ⟨(235, 4), "RTC60111.199555577", 0, "",
   .meaning "Interstate user" .includes "any person who uses diesel fuel in the operation of a qualified motor vehicle in this state and who operates the qualified motor vehicle within and without this state or the United States", "", by rfl⟩
def clause2332 : Clause snapshot :=
  ⟨(235, 7), "RTC60114.199555579", 0, "",
   .meaning "Diesel vendor" .means "every person who sells diesel fuel in this state and places, or causes to be placed, the diesel fuel into a fuel tank of a qualified motor vehicle and at the time of sale, collects the diesel fuel tax from an interstate user", "", by rfl⟩
def clause2333 : Clause snapshot :=
  ⟨(235, 13), "RTC6012.3.20253546", 1, "(b) ",
   .window "This section" .ends ⟨2026, 10, 1⟩, "", by rfl⟩
def clause2334 : Clause snapshot :=
  ⟨(235, 14), "RTC6012.3.20253547", 1, "(b) ",
   .window "This section" .starts ⟨2026, 10, 1⟩, "", by rfl⟩
def clause2335 : Clause snapshot :=
  ⟨(236, 0), "RTC6013.194136", 0, "",
   .meaning "Business" .includes "any activity engaged in by any person or caused to be engaged in by him with the object of gain, benefit, or advantage, either direct or indirect", "", by rfl⟩
def clause2336 : Clause snapshot :=
  ⟨(236, 6), "RTC6014.19831841", 0, "",
   .meaning "Seller" .includes "every person engaged in the business of selling tangible personal property of a kind the gross receipts from the retail sale of which are required to be included in the measure of the sales tax", "", by rfl⟩
def clause2337 : Clause snapshot :=
  ⟨(236, 15), "RTC6016.1.20262310", 0, "(a) ",
   .meaning "Digital product" .means "prewritten computer software transferred on tangible storage media, transferred electronically, or accessed remotely", "", by rfl⟩
def clause2338 : Clause snapshot :=
  ⟨(236, 15), "RTC6016.1.20262310", 13, "(4) ",
   .meaning "Digital asset" .means "a digital representation of value that is recorded on a cryptographically secured distributed ledger or any similar technology, as specified by the Secretary of the Treasury of the United States", "", by rfl⟩
def clause2339 : Clause snapshot :=
  ⟨(236, 15), "RTC6016.1.20262310", 14, "(5) ",
   .meaning "Digital audio work" .means "a work that results from the fixation of a series\n\t\t\t\t\t\tof musical, spoken, or other sounds, including a ringtone or music, that is transferred electronically or accessed remotely", "", by rfl⟩
def clause2340 : Clause snapshot :=
  ⟨(236, 15), "RTC6016.1.20262310", 15, "(6) ",
   .meaning "Digital audiovisual work" .means "a series of related images that when shown in succession impart an impression of motion, together with accompanying sounds, if any, that is transferred electronically or accessed remotely", "", by rfl⟩
def clause2341 : Clause snapshot :=
  ⟨(236, 15), "RTC6016.1.20262310", 16, "(7) ",
   .meaning "Digital book" .means "a work that is generally recognized in the ordinary and usual sense as a book that is transferred electronically or accessed remotely", "", by rfl⟩
def clause2342 : Clause snapshot :=
  ⟨(236, 15), "RTC6016.1.20262310", 17, "(8) ",
   .meaning "Digital infrastructure" .means "a cloud-based service provided remotely that allows a user to create, deploy, scale, or run the user’s own computer software on the service provider’s digital platform without managing, operating, or maintaining the user’s own infrastructure, including any hardware, software,\n\t\t\t\t\t\tnetworks, and facilities that are required to allow the user to create, deploy, scale, or run the user’s own computer software, required to complete the task", "", by rfl⟩
def clause2343 : Clause snapshot :=
  ⟨(236, 15), "RTC6016.1.20262310", 18, "(9) ",
   .meaning "Digital video game product" .means "an electronic, interactive game played for entertainment purposes by manipulating an input device to produce visual feedback on a screen that is transferred electronically or accessed remotely", "", by rfl⟩
def clause2344 : Clause snapshot :=
  ⟨(236, 15), "RTC6016.1.20262310", 19, "(10) ",
   .meaning "Digital visual work" .means "artwork created by using computer hardware and software processes which results in artwork in a digital format that is transferred electronically or accessed remotely", "", by rfl⟩
def clause2345 : Clause snapshot :=
  ⟨(236, 15), "RTC6016.1.20262310", 20, "(11) ",
   .meaning "Prewritten computer software" .means "computer software that is held or existing for general or repeated sale or lease, even if the prewritten software was initially developed on a custom basis or for in-house use, including the\n\t\t\t\t\t\tcombination of two or more prewritten programs", "", by rfl⟩
def clause2346 : Clause snapshot :=
  ⟨(236, 15), "RTC6016.1.20262310", 21, "(d) ",
   .window "This section" .startsOn ⟨2027, 1, 1⟩, "", by rfl⟩
def clause2347 : Clause snapshot :=
  ⟨(236, 16), "RTC6016.194136", 0, "",
   .meaning "Tangible personal property" .means "personal property which may be seen, weighed, measured, felt, or touched, or which is in any other manner perceptible to the senses", "", by rfl⟩
def clause2348 : Clause snapshot :=
  ⟨(236, 17), "RTC6016.2.20262311", 0, "(a) ",
   .meaning "Accessed remotely" .means "to have accessed for consideration by use of a digital code, password, or other means prewritten computer software that resides on the vendor’s server or the server of a third party", "", by rfl⟩
def clause2349 : Clause snapshot :=
  ⟨(236, 17), "RTC6016.2.20262311", 1, "(b) ",
   .meaning "Tangible storage media" .means "any tangible device or material capable of storing a digital product, including, but not limited to, any internal or external drive, disk, memory card, or other item capable of storing a digital product", "", by rfl⟩
def clause2350 : Clause snapshot :=
  ⟨(236, 17), "RTC6016.2.20262311", 2, "(c) ",
   .meaning "Transferred electronically" .means "obtained by the purchaser, by means other than tangible storage media, in a manner that allows the purchaser to open, view, access, download, copy, possess, store, manipulate, update, or\n\t\t\t\t\t\totherwise use the digital product", "", by rfl⟩
def clause2351 : Clause snapshot :=
  ⟨(236, 17), "RTC6016.2.20262311", 3, "(d) ",
   .window "This section" .startsOn ⟨2027, 1, 1⟩, "", by rfl⟩
def clause2352 : Clause snapshot :=
  ⟨(236, 18), "RTC6016.2026239", 3, "(b) ",
   .window "The amendments made this section by the act adding this subdivision" .startsOn ⟨2027, 1, 1⟩, "", by rfl⟩
def clause2353 : Clause snapshot :=
  ⟨(237, 5), "RTC6018.10.20252121", 13, "(e) ",
   .window "This section" .ends ⟨2031, 1, 1⟩, "", by rfl⟩
def clause2354 : Clause snapshot :=
  ⟨(237, 7), "RTC6018.2.20146432", 5, "(2) ",
   .meaning "Qualified repayment" .means "an amount equal to the amount described in subparagraph (B) of paragraph (1), less any amounts previously refunded, credited, or paid to a qualified veteran through any means whatsoever", "", by rfl⟩
def clause2355 : Clause snapshot :=
  ⟨(237, 10), "RTC6018.6.2010328212", 5, "(1) ",
   .meaning "Cleaning" .means "wet cleaning and drycleaning", "", by rfl⟩
def clause2356 : Clause snapshot :=
  ⟨(237, 10), "RTC6018.6.2010328212", 6, "(2) ",
   .meaning "Wet cleaning" .means "the process of cleaning a garment by immersion in water, or by applying manually or by any mechanical device, water, or any detergent and water, or by spraying or brushing the garment with water or water and any detergent, or water vapor, or steam, and includes self-service or coin-operated equipment in whole or in part", "", by rfl⟩
def clause2357 : Clause snapshot :=
  ⟨(237, 10), "RTC6018.6.2010328212", 7, "(3) ",
   .meaning "Drycleaning" .means "the process of cleaning or renovating wearing apparel, feathers, furs, hats, fabrics, household items, or textiles by immersion and agitation, spraying, vaporization, or immersion only, in a volatile, commercially moisture-free solvent or by the use of a volatile or inflammable product, applied either manually or by means of a mechanical appliance and including self-service or coin-operated equipment in whole or in part", "", by rfl⟩
def clause2358 : Clause snapshot :=
  ⟨(237, 10), "RTC6018.6.2010328212", 8, "(4) ",
   .meaning "Dyeing" .means "the process of coloring wearing apparel, feathers, furs, hats, fabrics, or textiles by the use of aniline dyes, mordants, or acids, with or without steam, excluding, however, the use of any dye or combination of dyes which is directly soluble or dispersible in water and which does not require chemical alteration of its structure for application, where that dye or combination of dyes is applied to cotton, viscose rayon, or cuprammonium rayon other than wearing apparel", "", by rfl⟩
def clause2359 : Clause snapshot :=
  ⟨(237, 10), "RTC6018.6.2010328212", 9, "(5) ",
   .meaning "Spotting" .means "the process of removing spots or stains or localized areas of soil from a garment, either before or after, and with or without drycleaning or wet cleaning, by brushing, spraying, or other means of manual or mechanical application, other than immersion, with water, detergents, and volatile or inflammable solvents, chemicals, or any, or all of them", "", by rfl⟩
def clause2360 : Clause snapshot :=
  ⟨(237, 10), "RTC6018.6.2010328212", 10, "(6) ",
   .meaning "Pressing" .means "the process of restoring the garment to the original shape, dimensions, or contour thereof, or to those in which the same was received from the customer, or as directed by the customer, and the removal of wrinkles, stresses, bulges, and impressions, imprint marks and shine, from a garment by the application of pressure, heat, moisture, water vapor, or steam, or all of them, whether applied manually, or by any mechanical means", "", by rfl⟩
def clause2361 : Clause snapshot :=
  ⟨(238, 13), "RTC60207.5.2021432172", 5, "(c) ",
   .procedure .businessDay "For purposes of this section, “business day” means any day other than a Saturday, Sunday, or any day designated as a state holiday.", "", by rfl⟩
def clause2362 : Clause snapshot :=
  ⟨(238, 15), "RTC60208.5.2022474110", 1, "(b) ",
   .procedure .exemptRequest "If the department makes an extension pursuant to subdivision (a), any person in an area identified in a state of emergency proclamation shall not be required to file a request for the extension.", "", by rfl⟩
def clause2363 : Clause snapshot :=
  ⟨(238, 16), "RTC60209.2022474111", 3, "(2) ",
   .procedure .emergencyWindow "The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.", "", by rfl⟩
def clause2364 : Clause snapshot :=
  ⟨(238, 20), "RTC60211.2022474112", 3, "(2) ",
   .procedure .emergencyWindow "The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.", "", by rfl⟩
def clause2365 : Clause snapshot :=
  ⟨(239, 2), "RTC60250.200551923", 2, "(c) Any person remitting amounts due pursuant to subdivision (a) or (b) shall perform electronic funds transfer in compliance with the due dates set forth in Article 1 (commencing with Section 60201). Payment is deemed complete on the date the electronic funds transfer is initiated if settlement to the state’s demand account occurs on or before the banking day following the date the transfer is initiated. ",
   .procedure .lateSettlement "If settlement to the state’s demand account does not occur on or before the banking day following the date the transfer is initiated, payment is deemed to occur on the date settlement occurs.", "", by rfl⟩
def clause2366 : Clause snapshot :=
  ⟨(239, 4), "RTC60252.200092376", 1, "(b) ",
   .meaning "Automated clearinghouse" .means "any federal reserve bank, or an organization established in agreement with the National Automated Clearing House Association, that operates as a clearinghouse for transmitting or receiving entries between banks or bank accounts and which authorizes an electronic transfer of funds between these banks or bank accounts", "", by rfl⟩
def clause2367 : Clause snapshot :=
  ⟨(239, 6), "RTC6026.20037021", 1, "(a) ",
   .meaning "Agreement" .means "the Streamlined Sales and Use Tax Agreement", "", by rfl⟩
def clause2368 : Clause snapshot :=
  ⟨(239, 6), "RTC6026.20037021", 2, "(b) ",
   .meaning "Board" .means "the board of governance, as defined in this act, or the board’s designee", "", by rfl⟩
def clause2369 : Clause snapshot :=
  ⟨(239, 6), "RTC6026.20037021", 3, "(c) ",
   .meaning "Certified automated system" .means "software certified jointly by the states that are signatories to the agreement to calculate the tax imposed by each jurisdiction on a transaction,\n\t\t\t\t\t determine the amount of tax to remit to the appropriate state, and maintain a record of the transaction", "", by rfl⟩
def clause2370 : Clause snapshot :=
  ⟨(239, 6), "RTC6026.20037021", 4, "(d) ",
   .meaning "Certified service provider" .means "an agent certified jointly by the states that are signatories to the agreement to perform all of the seller’s sales tax functions", "", by rfl⟩
def clause2371 : Clause snapshot :=
  ⟨(239, 6), "RTC6026.20037021", 5, "(e) ",
   .meaning "Person" .means "an individual, trust, estate, fiduciary, partnership, limited liability company, limited liability partnership, corporation, or any other legal entity", "", by rfl⟩
def clause2372 : Clause snapshot :=
  ⟨(239, 6), "RTC6026.20037021", 6, "(f) ",
   .meaning "Sales tax" .means "the tax levied by Chapter 2 (commencing with Section 6051) of Part 1 of Division 2 of the Revenue and Taxation Code", "", by rfl⟩
def clause2373 : Clause snapshot :=
  ⟨(239, 6), "RTC6026.20037021", 7, "(g) ",
   .meaning "Purchaser" .means "a person to whom a sale of tangible personal property is made or to whom a service is provided", "", by rfl⟩
def clause2374 : Clause snapshot :=
  ⟨(239, 6), "RTC6026.20037021", 8, "(h) ",
   .meaning "Seller" .means "any person making sales, leases, or rentals of personal property of services", "", by rfl⟩
def clause2375 : Clause snapshot :=
  ⟨(239, 6), "RTC6026.20037021", 9, "(i) ",
   .meaning "Sourcing" .means "determining the tax situs of a transaction", "", by rfl⟩
def clause2376 : Clause snapshot :=
  ⟨(239, 6), "RTC6026.20037021", 10, "(j) ",
   .meaning "State" .means "any state of the United States and the District of Columbia", "", by rfl⟩
def clause2377 : Clause snapshot :=
  ⟨(239, 6), "RTC6026.20037021", 11, "(k) ",
   .meaning "Signatory state" .means "a state that has entered into the agreement", "", by rfl⟩
def clause2378 : Clause snapshot :=
  ⟨(239, 6), "RTC6026.20037021", 12, "(l) ",
   .meaning "Use tax" .means "the tax levied by Chapter 3 (commencing with Section 6201) of Part 1 of Division 2 of the Revenue and Taxation Code", "", by rfl⟩
def clause2379 : Clause snapshot :=
  ⟨(239, 18), "RTC60312.199491217", 0, "",
   .procedure .negligence "If any part of the deficiency for which a deficiency determination is made is due to negligence or intentional disregard of this part or authorized rules and regulations, a penalty of 10 percent of the amount of the determination shall be added thereto.", "", by rfl⟩
def clause2380 : Clause snapshot :=
  ⟨(239, 19), "RTC60313.199491217", 0, "",
   .procedure .fraud "If any part of the deficiency for which a deficiency determination is made is due to fraud or an intent to evade the tax, a penalty of 25 percent of the amount of the determination shall be added thereto.", "", by rfl⟩
def clause2381 : Clause snapshot :=
  ⟨(240, 12), "RTC60351.199491217", 0, "",
   .procedure .writing "Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded.", " The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision upon the petition for redetermination.", by rfl⟩
def clause2382 : Clause snapshot :=
  ⟨(240, 12), "RTC60351.199491217", 0, "Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded. ",
   .procedure .amendment "The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision upon the petition for redetermination.", "", by rfl⟩
def clause2383 : Clause snapshot :=
  ⟨(240, 13), "RTC60352.199491217", 0, "",
   .procedure .hearing "If a petition for redetermination is filed within the 30-day period, the board shall reconsider the determination and, if the person has so requested in his or her petition, shall grant him or her an oral hearing and shall give 10 days’ notice of the time and place of the hearing.", " Service of notice shall be as prescribed by Section 60173. The board may continue the hearing from time to time as may be necessary.", by rfl⟩
def clause2384 : Clause snapshot :=
  ⟨(240, 15), "RTC60354.199491217", 0, "",
   .procedure .finality "The order or decision of the board upon a petition for redetermination becomes final 30 days after the giving of notice thereof to the person as prescribed by Section 60173.", "", by rfl⟩
def clause2385 : Clause snapshot :=
  ⟨(241, 13), "RTC6041.20214211", 1, "(a) ",
   .meaning "Marketplace" .means "a physical or electronic place, including, but not limited to, a store, booth, internet website, catalog, television or radio broadcast, or a dedicated sales software application, where a marketplace seller sells or offers for sale tangible personal property for delivery in this state regardless of whether the tangible personal property, marketplace seller, or marketplace has a physical presence in this state", "", by rfl⟩
def clause2386 : Clause snapshot :=
  ⟨(241, 13), "RTC6041.20214211", 16, "(c) ",
   .meaning "Marketplace seller" .means "a person who has an agreement with a marketplace facilitator and makes retail sales of tangible personal property through a marketplace owned, operated, or controlled by a marketplace facilitator, even if that person would not have been required to hold a seller’s permit or permits, or required to collect the taxes imposed pursuant to Chapter 2 (commencing with Section 6051) or Chapter 3 (commencing with Section 6201), or a fee administered pursuant to Part 30 (commencing with Section 55001), had the sale not been made through that\n\t\t\t\t\t\tmarketplace", "", by rfl⟩
def clause2387 : Clause snapshot :=
  ⟨(241, 14), "RTC6041.5.2019344", 2, "(1) ",
   .meaning "Delivery network company" .means "a business entity that\n\t\t\t\t\t\tmaintains an internet website or mobile application used to facilitate delivery services for the sale of local products", "", by rfl⟩
def clause2388 : Clause snapshot :=
  ⟨(241, 14), "RTC6041.5.2019344", 4, "(3) ",
   .meaning "Local merchant" .means "a third-party merchant, including, but not limited to, a kitchen, restaurant, grocery store, retail store, convenience store, or business of another type, that is not under common ownership or control with the delivery network company", "", by rfl⟩
def clause2389 : Clause snapshot :=
  ⟨(241, 14), "RTC6041.5.2019344", 5, "(4) ",
   .meaning "Local product" .means "any item, including food, other than freight, mail, or a package to which postage has been affixed", "", by rfl⟩
def clause2390 : Clause snapshot :=
  ⟨(241, 15), "RTC6041.6.20222281", 5, "(4) ",
   .meaning "Rental company" .means "a person or entity in the business of leasing passenger vehicles to the public and that is registered with the\n\t\t\t\t  department under Chapter 2 (commencing with Section 6051) or Chapter 3 (commencing with Section 6201)", "", by rfl⟩
def clause2391 : Clause snapshot :=
  ⟨(241, 15), "RTC6041.6.20222281", 6, "(5) ",
   .meaning "Vehicle rental broker" .means "a person that facilitates, for a commission, fee, or other consideration, passenger vehicle rentals through an online marketplace owned, operated, or controlled by the person or a related person", "", by rfl⟩
def clause2392 : Clause snapshot :=
  ⟨(242, 20), "RTC6049.5.201952", 0, "(a) ",
   .window "This chapter" .startsOn ⟨2019, 10, 1⟩, "", by rfl⟩
def clause2393 : Clause snapshot :=
  ⟨(244, 5), "RTC6052.20262312", 9, "(e) ",
   .window "This section" .startsOn ⟨2027, 1, 1⟩, "", by rfl⟩
def clause2394 : Clause snapshot :=
  ⟨(244, 8), "RTC60522.1.20001052101", 2, "(2) ",
   .procedure .activeAgent "A person shall not be treated as financially disabled during any period that the person’s spouse or any other person is authorized to act on behalf of the person in financial matters.", "", by rfl⟩
def clause2395 : Clause snapshot :=
  ⟨(244, 12), "RTC60523.199491217", 0, "",
   .procedure .writing "The claim shall be in writing and shall state the specific grounds upon which it is founded.", "", by rfl⟩
def clause2396 : Clause snapshot :=
  ⟨(244, 14), "RTC60525.199842015", 0, "(a) ",
   .procedure .overpayment "If the board determines that any overpayment has been made intentionally or by reason of carelessness, it shall not allow any interest thereon.", "", by rfl⟩
def clause2397 : Clause snapshot :=
  ⟨(244, 15), "RTC6054.20262313", 1, "(b) ",
   .window "This section" .startsOn ⟨2027, 1, 1⟩, "", by rfl⟩
def clause2398 : Clause snapshot :=
  ⟨(244, 17), "RTC60542.199491217", 0, "",
   .procedure .claimRequired "No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally assessed or collected unless a claim for refund or credit has been duly filed.", "", by rfl⟩
def clause2399 : Clause snapshot :=
  ⟨(244, 19), "RTC60544.199491217", 0, "",
   .procedure .noAction "If the board fails to mail notice of action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the board, consider the claim disallowed and bring an action against the board on the grounds set forth in the claim for recovery of the whole or any part of the amount claimed as an overpayment.", "", by rfl⟩
def g2200 := [clause2200, clause2201, clause2202, clause2203, clause2204, clause2205, clause2206, clause2207, clause2208, clause2209, clause2210, clause2211, clause2212, clause2213, clause2214, clause2215, clause2216, clause2217, clause2218, clause2219, clause2220, clause2221, clause2222, clause2223, clause2224, clause2225, clause2226, clause2227, clause2228, clause2229, clause2230, clause2231, clause2232, clause2233, clause2234, clause2235, clause2236, clause2237, clause2238, clause2239, clause2240, clause2241, clause2242, clause2243, clause2244, clause2245, clause2246, clause2247, clause2248, clause2249, clause2250, clause2251, clause2252, clause2253, clause2254, clause2255, clause2256, clause2257, clause2258, clause2259, clause2260, clause2261, clause2262, clause2263, clause2264, clause2265, clause2266, clause2267, clause2268, clause2269, clause2270, clause2271, clause2272, clause2273, clause2274, clause2275, clause2276, clause2277, clause2278, clause2279, clause2280, clause2281, clause2282, clause2283, clause2284, clause2285, clause2286, clause2287, clause2288, clause2289, clause2290, clause2291, clause2292, clause2293, clause2294, clause2295, clause2296, clause2297, clause2298, clause2299, clause2300, clause2301, clause2302, clause2303, clause2304, clause2305, clause2306, clause2307, clause2308, clause2309, clause2310, clause2311, clause2312, clause2313, clause2314, clause2315, clause2316, clause2317, clause2318, clause2319, clause2320, clause2321, clause2322, clause2323, clause2324, clause2325, clause2326, clause2327, clause2328, clause2329, clause2330, clause2331, clause2332, clause2333, clause2334, clause2335, clause2336, clause2337, clause2338, clause2339, clause2340, clause2341, clause2342, clause2343, clause2344, clause2345, clause2346, clause2347, clause2348, clause2349, clause2350, clause2351, clause2352, clause2353, clause2354, clause2355, clause2356, clause2357, clause2358, clause2359, clause2360, clause2361, clause2362, clause2363, clause2364, clause2365, clause2366, clause2367, clause2368, clause2369, clause2370, clause2371, clause2372, clause2373, clause2374, clause2375, clause2376, clause2377, clause2378, clause2379, clause2380, clause2381, clause2382, clause2383, clause2384, clause2385, clause2386, clause2387, clause2388, clause2389, clause2390, clause2391, clause2392, clause2393, clause2394, clause2395, clause2396, clause2397, clause2398, clause2399]
end California.Statute
