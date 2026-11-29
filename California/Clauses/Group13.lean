import California.Snapshot
import California.Reading

namespace California.Statute
open Code
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def clause2600 : Clause snapshot :=
  ⟨(280, 16), "RTC7390.200010536", 0, "",
   .meaning "Fuel tank" .means "any receptacle on an aircraft from which fuel is supplied for the propulsion of the aircraft", "", by rfl⟩
def clause2601 : Clause snapshot :=
  ⟨(280, 17), "RTC7391.200010536", 0, "",
   .meaning "Use" .means "the placing of aircraft jet fuel into the fuel tank of an aircraft in this state", "", by rfl⟩
def clause2602 : Clause snapshot :=
  ⟨(281, 1), "RTC74.19992001", 3, "(1) ",
   .meaning "Fire sprinkler system" .means "any system intended to discharge water for the purpose of suppressing or extinguishing a fire, and includes a fire sprinkler system that derives its water from the domestic water supply of the building or structure of which it is a part", "", by rfl⟩
def clause2603 : Clause snapshot :=
  ⟨(281, 1), "RTC74.19992001", 9, "(5) ",
   .meaning "Existing building" .means "any building or structure already erected at the time that a fire sprinkler system, other fire extinguishing system, fire detection system, or fire-related egress improvement is constructed or installed in that building or structure", "", by rfl⟩
def clause2604 : Clause snapshot :=
  ⟨(281, 3), "RTC74.5.20113515", 2, "(1) ",
   .meaning "Seismic retrofitting components" .means "seismic retrofitting improvements and improvements utilizing earthquake hazard mitigation technologies", "", by rfl⟩
def clause2605 : Clause snapshot :=
  ⟨(281, 5), "RTC74.7.20034714", 2, "(1) ",
   .meaning "Substantially damaged or destroyed" .means "the structure sustains physical damage amounting to more than 50 percent of its full cash value immediately prior to the damage", "", by rfl⟩
def clause2606 : Clause snapshot :=
  ⟨(281, 5), "RTC74.7.20034714", 3, "(2) ",
   .meaning "Similar in function" .means "the replacement structure is subject to similar governmental restrictions, including, but not limited to, zoning", "", by rfl⟩
def clause2607 : Clause snapshot :=
  ⟨(281, 6), "RTC74.8.201811", 11, "(f) ",
   .window "This section" .ends ⟨2029, 1, 1⟩, "", by rfl⟩
def clause2608 : Clause snapshot :=
  ⟨(281, 7), "RTC7401.200010538", 21, "(1) ",
   .meaning "Carrier" .means "a person or firm engaged in the business of transporting for compensation property owned by other persons, and includes both common and contract carriers", "", by rfl⟩
def clause2609 : Clause snapshot :=
  ⟨(281, 7), "RTC7401.200010538", 22, "(2) ",
   .meaning "Forwarding agent" .means "a person or firm engaged in the business of preparing property for shipment or arranging for its shipment", "", by rfl⟩
def clause2610 : Clause snapshot :=
  ⟨(281, 14), "RTC741.1976877", 0, "",
   .procedure .writing "A petition for reassessment of unitary or nonunitary property shall be in writing and shall state the specific grounds upon which it is claimed a correction or adjustment of the assessment is founded.", " The petition shall be delivered to the board at its headquarters office in Sacramento.", by rfl⟩
def clause2611 : Clause snapshot :=
  ⟨(282, 12), "RTC75.12.20136073", 9, "(1) ",
   .meaning "Occupy or use" .means "the occupancy or use by the owner, including the rental or lease of the property, except as provided in paragraph (2)", "", by rfl⟩
def clause2612 : Clause snapshot :=
  ⟨(282, 18), "RTC75.2.1983498133", 0, "",
   .meaning "Current roll" .means "the roll for the fiscal year during which the change in ownership occurs or the new construction is completed", "", by rfl⟩
def clause2613 : Clause snapshot :=
  ⟨(282, 23), "RTC75.3.1983498133", 0, "",
   .meaning "The roll being prepared" .means "the roll for the fiscal year following the fiscal year in which the change in ownership occurs or the new construction is completed", "", by rfl⟩
def clause2614 : Clause snapshot :=
  ⟨(283, 2), "RTC75.4.198311021.5", 0, "",
   .meaning "Current tax rate" .means "the tax rate applicable to the current roll, including any rate in excess of the limitation prescribed by subdivision (a) of Section 1 of Article XIIIA of the California Constitution", "", by rfl⟩
def clause2615 : Clause snapshot :=
  ⟨(283, 14), "RTC75.6.1983498133", 0, "",
   .meaning "Fiscal year" .means "a fiscal year beginning July 1 and ending June 30", "", by rfl⟩
def clause2616 : Clause snapshot :=
  ⟨(283, 18), "RTC75.7.1983498133", 0, "",
   .meaning "Supplemental roll" .means "the roll prepared or amended in accordance with the provisions of this chapter and containing properties which have changed ownership or had new construction completed", "", by rfl⟩
def clause2617 : Clause snapshot :=
  ⟨(283, 22), "RTC75.8.1983498133", 0, "",
   .meaning "New base year value" .means "the full cash value of property on the date it changes ownership or of new construction on the date it is completed", "", by rfl⟩
def clause2618 : Clause snapshot :=
  ⟨(284, 22), "RTC7655.5.202143216", 5, "(c) ",
   .procedure .businessDay "For purposes of this section, “business day” means any day other than a Saturday, Sunday, or any day designated as a state holiday.", "", by rfl⟩
def clause2619 : Clause snapshot :=
  ⟨(285, 0), "RTC7656.5.202247413", 1, "(b) ",
   .procedure .exemptRequest "If the department makes an extension pursuant to subdivision (a), any person in an area identified in a state of emergency proclamation shall not be required to file a request for the extension.", "", by rfl⟩
def clause2620 : Clause snapshot :=
  ⟨(285, 1), "RTC7657.1.2000105312", 11, "(d) ",
   .procedure .reliance "Only the person making the written request shall be entitled to rely on the board’s written advice to that person.", "", by rfl⟩
def clause2621 : Clause snapshot :=
  ⟨(285, 2), "RTC7657.202247414", 3, "(2) ",
   .procedure .emergencyWindow "The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.", "", by rfl⟩
def clause2622 : Clause snapshot :=
  ⟨(285, 5), "RTC7658.202247415", 3, "(2) ",
   .procedure .emergencyWindow "The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.", "", by rfl⟩
def clause2623 : Clause snapshot :=
  ⟨(285, 16), "RTC7659.9.20055192", 2, "(c) Any person remitting amounts due pursuant to subdivision (a) or (b) shall perform an electronic funds transfer in compliance with the due dates set forth in Article 1 (commencing with Section 7651) and Article 1.1 (commencing with Section 7659). Payment is deemed complete on the date the electronic funds transfer is initiated, if settlement to the state’s demand account occurs on or before the banking day following the date the transfer is initiated. ",
   .procedure .lateSettlement "If settlement to the state’s demand account does not occur on or before the banking day following the date the transfer is initiated, payment is deemed to occur on the date settlement occurs.", "", by rfl⟩
def clause2624 : Clause snapshot :=
  ⟨(285, 18), "RTC7659.92.200125113", 1, "(b) ",
   .meaning "Automated clearinghouse" .means "any federal reserve bank, or an organization established in agreement with the National Automated Clearing House Association, that operates as a clearinghouse for transmitting or receiving entries between banks or bank accounts and which authorizes an electronic transfer of funds between these banks or bank accounts", "", by rfl⟩
def clause2625 : Clause snapshot :=
  ⟨(286, 3), "RTC7673.2000105312", 0, "",
   .procedure .fraud "If any part of the deficiency for which a deficiency determination is made is due to fraud or an intent to evade the tax, a penalty of 25 percent of the amount of the determination shall be added thereto.", "", by rfl⟩
def clause2626 : Clause snapshot :=
  ⟨(286, 20), "RTC7710.5.2000105312", 0, "",
   .procedure .writing "Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded.", " The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision upon the petition for the redetermination.", by rfl⟩
def clause2627 : Clause snapshot :=
  ⟨(286, 21), "RTC7711.2000105312", 0, "",
   .procedure .hearing "If a petition for redetermination is filed within the 30-day period, the board shall reconsider the determination and, if the supplier has so requested in his or her petition shall grant him or her an oral hearing and shall give him or her 10 days notice of the time and place of the hearing.", " Service of notice shall be as prescribed by Section 7671. The board may continue the hearing from time to time as may be necessary.", by rfl⟩
def clause2628 : Clause snapshot :=
  ⟨(286, 23), "RTC7712.2000105312", 0, "",
   .procedure .finality "The order or decision of the board upon a petition for redetermination becomes final 30 days after the giving of notice thereof to the supplier as prescribed by Section 7671.", "", by rfl⟩
def clause2629 : Clause snapshot :=
  ⟨(289, 13), "RTC8126.202247416", 0, "If the department determines that any amount not required to be paid under this part has been paid by any person to the state, the department shall set forth that fact in its records and certify the amount collected in excess of the amount legally due and the person from whom it was collected and certify the amount to the Controller for credit or refund. ",
   .procedure .publicAfter "Any determination by the department pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination.", "", by rfl⟩
def clause2630 : Clause snapshot :=
  ⟨(289, 16), "RTC8128.1.200010529", 2, "(2) ",
   .procedure .activeAgent "A person shall not be treated as financially disabled during any period that the person’s spouse or any other person is authorized to act on behalf of the person in financial matters.", "", by rfl⟩
def clause2631 : Clause snapshot :=
  ⟨(289, 18), "RTC8129.194137", 0, "",
   .procedure .writing "The claim shall be in writing and shall state the specific grounds upon which it is founded.", "", by rfl⟩
def clause2632 : Clause snapshot :=
  ⟨(289, 20), "RTC8131.19984202", 0, "(a) ",
   .procedure .overpayment "If the board determines that any overpayment has been made intentionally or by reason of carelessness, it shall not allow any interest thereon.", "", by rfl⟩
def clause2633 : Clause snapshot :=
  ⟨(289, 22), "RTC8147.1959508", 0, "",
   .procedure .claimRequired "No suit or proceeding shall be maintained in any court for the recovery of any amount collected or paid under this part unless a claim for refund or credit has been duly filed under Article 1 or 2 of this chapter.", "", by rfl⟩
def clause2634 : Clause snapshot :=
  ⟨(290, 0), "RTC8149.1959508", 0, "",
   .procedure .noAction "If the board or the Controller fails to mail notice of action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice, consider the claim disallowed and bring an action against the Controller or the board on the grounds set forth in the claim for the recovery of the whole or any part of the amount claimed.", "", by rfl⟩
def clause2635 : Clause snapshot :=
  ⟨(290, 1), "RTC8149.5.1959508", 0, "",
   .procedure .waiver "Failure to bring suit or action within the time specified in this article constitutes a waiver of all demands against the State on account of any alleged claim.", "", by rfl⟩
def clause2636 : Clause snapshot :=
  ⟨(290, 9), "RTC8191.202247417", 0, "If the department determines that any amount has been illegally determined to be due from any person either by the person filing the return or by the department, the department shall set forth that fact in its records, certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made, and authorize the cancellation of the amount upon the records of the department and the Controller. ",
   .procedure .publicAfter "Any determination by the department pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination.", "", by rfl⟩
def clause2637 : Clause snapshot :=
  ⟨(290, 22), "RTC8258.4.20141055", 0, "",
   .procedure .managedInterest "Upon completion of the managed audit and verification by the board, interest on any unpaid liability shall be computed at one-half the rate that would otherwise be imposed for liabilities covered by the audit period.", " Payment of the liabilities and interest shall be made within the time period specified by the board. If the requirements for the managed audit are not satisfied, the board may proceed to examine the records of the taxpayer in a manner to be determined by the board under\n\t\t\t\t\t\tlaw.", by rfl⟩
def clause2638 : Clause snapshot :=
  ⟨(291, 9), "RTC8269.2000105211", 8, "(d) ",
   .procedure .awardBefore "Any proposed award by the board pursuant to subdivision (a) shall be available as a public record for at least 10 days prior to the effective date of the award.", "", by rfl⟩
def clause2639 : Clause snapshot :=
  ⟨(291, 11), "RTC8270.2000105341", 5, "(1) ",
   .meaning "Investigation" .means "any oral or written inquiry directed to any person, organization, or governmental agency", "", by rfl⟩
def clause2640 : Clause snapshot :=
  ⟨(291, 11), "RTC8270.2000105341", 6, "(2) ",
   .meaning "Surveillance" .means "the monitoring of persons, places, or events by means of electronic interception, overt or covert observations, or photography, and the use of informants", "", by rfl⟩
def clause2641 : Clause snapshot :=
  ⟨(293, 1), "RTC8501.19978781", 2, "(b) ",
   .meaning "Region" .means "the region comprising the commission’s jurisdiction, prescribed by Section 66502 of the Government Code", "", by rfl⟩
def clause2642 : Clause snapshot :=
  ⟨(294, 6), "RTC8604.19949122", 0, "",
   .meaning "Fuel" .includes "any combustible gas or liquid, by whatever name the gas or liquid may be known or sold, of a kind used in an internal combustion engine for the generation of power to propel a motor vehicle on the highways, except fuel that is subject to the tax imposed by Part 2 (commencing with Section 7301) or Part 31 (commencing with Section 60001)", "", by rfl⟩
def clause2643 : Clause snapshot :=
  ⟨(294, 7), "RTC8605.19571051", 0, "",
   .meaning "Highway" .includes "a way or place, of whatever nature, publicly maintained and open to the use of the public for purposes of vehicular travel", "", by rfl⟩
def clause2644 : Clause snapshot :=
  ⟨(294, 8), "RTC8606.1994120049", 0, "",
   .meaning "Person" .includes "any individual, firm, partnership, joint venture, limited liability company, association, corporation, estate, trust, business trust, receiver, syndicate, this state, any county, city and county, municipality, district, or other political subdivision thereof, or any other group or combination acting as a unit", "", by rfl⟩
def clause2645 : Clause snapshot :=
  ⟨(294, 13), "RTC8610.1982158922.5", 0, "",
   .meaning "Vendor" .includes "every person who sells fuel in this state and places, or causes to be placed, the fuel into any receptacle on a motor vehicle from which receptacle fuel is supplied for the propulsion of the vehicle", "", by rfl⟩
def clause2646 : Clause snapshot :=
  ⟨(294, 14), "RTC8611.19531814", 0, "",
   .meaning "Sell" .includes "any transfer of title or possession, exchange, or barter, in any manner or by any means whatsoever, for a consideration", "", by rfl⟩
def clause2647 : Clause snapshot :=
  ⟨(294, 15), "RTC8612.19571830", 0, "",
   .meaning "Fuel tank" .means "any receptacle on a motor vehicle from which fuel is supplied for the propulsion of the vehicle, exclusive of a cargo tank even though fuel is withdrawn directly therefrom for the propulsion of the vehicle", "", by rfl⟩
def clause2648 : Clause snapshot :=
  ⟨(294, 16), "RTC8613.19701509", 0, "",
   .meaning "Natural gas" .means "naturally occurring mixtures of hydrocarbon gases and vapors consisting principally of methane, whether in gaseous or liquid form", "", by rfl⟩
def clause2649 : Clause snapshot :=
  ⟨(294, 18), "RTC8619.199555516", 0, "",
   .meaning "Interstate user" .includes "any person who uses fuel in the propulsion of a motor vehicle in this state and who operates the motor vehicle within and without the state or the United States", "", by rfl⟩
def clause2650 : Clause snapshot :=
  ⟨(296, 20), "RTC8754.5.202247418", 1, "(b) ",
   .procedure .exemptRequest "If the department makes an extension pursuant to subdivision (a), any person in an area identified in a state of emergency proclamation shall not be required to file a request for the extension.", "", by rfl⟩
def clause2651 : Clause snapshot :=
  ⟨(296, 22), "RTC8760.20055193", 2, "(c) Any person remitting amounts due pursuant to subdivision (a) or (b) shall perform electronic funds transfer in compliance with the due dates set forth in Article 1 (commencing with Section 8751). Payment is deemed complete on the date the electronic funds transfer is initiated, if settlement to the state’s demand account occurs on or before the banking day following the date the transfer is initiated. ",
   .procedure .lateSettlement "If settlement to the state’s demand account does not occur on or before the banking day following the date the transfer is initiated, payment is deemed to occur on the date settlement occurs.", "", by rfl⟩
def clause2652 : Clause snapshot :=
  ⟨(297, 0), "RTC8762.200092311", 1, "(b) ",
   .meaning "Automated clearinghouse" .means "any federal reserve bank, or an organization established in agreement with the National Automated Clearing House Association, that operates as a clearinghouse for transmitting or receiving entries between banks or bank accounts and which authorizes an electronic transfer of funds between these banks or bank accounts", "", by rfl⟩
def clause2653 : Clause snapshot :=
  ⟨(297, 5), "RTC8779.19572129", 0, "",
   .procedure .negligence "If any part of the deficiency for which a deficiency determination is made is due to negligence or intentional disregard of this part or the rules and regulations adopted under this part, a penalty of 10 percent of the amount of the determination shall be added thereto.", "", by rfl⟩
def clause2654 : Clause snapshot :=
  ⟨(297, 6), "RTC8780.19572129", 0, "",
   .procedure .fraud "If any part of the deficiency for which a deficiency determination is made is due to fraud or an intent to evade this part or the rules and regulations adopted under this part, a penalty of 25 percent of the amount of the determination shall be added thereto.", "", by rfl⟩
def clause2655 : Clause snapshot :=
  ⟨(297, 22), "RTC8851.5.1967881", 0, "",
   .procedure .writing "Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded.", " The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision upon the petition for redetermination.", by rfl⟩
def clause2656 : Clause snapshot :=
  ⟨(297, 22), "RTC8851.5.1967881", 0, "Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded. ",
   .procedure .amendment "The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision upon the petition for redetermination.", "", by rfl⟩
def clause2657 : Clause snapshot :=
  ⟨(297, 23), "RTC8852.19572129", 0, "",
   .procedure .hearing "If a petition for redetermination is filed within the 30-day period, the board shall reconsider the determination and, if the user has so requested in his petition, shall grant him an oral hearing and shall give him 10 days’ notice of the time and place of the hearing.", " The board may continue the hearing from time to time as may be necessary.", by rfl⟩
def clause2658 : Clause snapshot :=
  ⟨(298, 1), "RTC8853.202449928", 0, "",
   .procedure .finality "The order or decision of the department upon a petition for redetermination becomes final 30 days after serving of notice thereof.", "", by rfl⟩
def clause2659 : Clause snapshot :=
  ⟨(298, 5), "RTC8876.5.202143217", 5, "(c) ",
   .procedure .businessDay "For purposes of this section, “business day” means any day other than a Saturday, Sunday, or any day designated as a state holiday.", "", by rfl⟩
def clause2660 : Clause snapshot :=
  ⟨(298, 6), "RTC8877.202247419", 3, "(2) ",
   .procedure .emergencyWindow "The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.", "", by rfl⟩
def clause2661 : Clause snapshot :=
  ⟨(298, 7), "RTC8878.202247420", 3, "(2) ",
   .procedure .emergencyWindow "The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.", "", by rfl⟩
def clause2662 : Clause snapshot :=
  ⟨(300, 3), "RTC9152.1.2000105217", 2, "(2) ",
   .procedure .activeAgent "A person shall not be treated as financially disabled during any period that the person’s spouse or any other person is authorized to act on behalf of the person in financial matters.", "", by rfl⟩
def clause2663 : Clause snapshot :=
  ⟨(300, 7), "RTC9153.194138", 0, "",
   .procedure .writing "The claim shall be in writing and shall state the specific grounds upon which it is founded.", "", by rfl⟩
def clause2664 : Clause snapshot :=
  ⟨(300, 9), "RTC9156.19984203", 0, "(a) ",
   .procedure .overpayment "If the board determines that any overpayment has been made intentionally or by reason of carelessness, it shall not allow any interest thereon.", "", by rfl⟩
def clause2665 : Clause snapshot :=
  ⟨(300, 11), "RTC9172.19572129", 0, "",
   .procedure .claimRequired "No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally assessed or collected unless a claim for refund or credit has been duly filed.", "", by rfl⟩
def clause2666 : Clause snapshot :=
  ⟨(300, 13), "RTC9173.5.19572129", 0, "",
   .procedure .noAction "If the board fails to mail notice of action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the board, consider the claim disallowed and bring an action against the board on the grounds set forth in the claim for the recovery of the whole or any part of the amount claimed as an overpayment.", "", by rfl⟩
def clause2667 : Clause snapshot :=
  ⟨(300, 14), "RTC9173.6.19572129", 0, "",
   .procedure .waiver "Failure to bring suit or action within the time specified in this article constitutes a waiver of all demands against the State on account of any alleged overpayments.", "", by rfl⟩
def clause2668 : Clause snapshot :=
  ⟨(300, 21), "RTC9196.202247423", 0, "If any amount has been illegally determined either by the person filing the return or by the department, the department shall set forth that fact in its records, certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made, and authorize the cancellation of the amount upon the records of the department. ",
   .procedure .publicAfter "Any determination by the department pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination.", "", by rfl⟩
def clause2669 : Clause snapshot :=
  ⟨(301, 12), "RTC9259.4.201410510", 0, "",
   .procedure .managedInterest "Upon completion of the managed audit and verification by the board, interest on any unpaid liability shall be computed at one-half the rate that would otherwise be imposed for liabilities covered by the audit period.", " Payment of the liabilities and interest shall be made within the time period specified by the board. If the requirements for the managed audit are not satisfied, the board may proceed to examine the records of the taxpayer in a manner to be determined by the board under\n\t\t\t\t\t\tlaw.", by rfl⟩
def clause2670 : Clause snapshot :=
  ⟨(301, 22), "RTC9269.2000105219", 8, "(d) ",
   .procedure .awardBefore "Any proposed award by the board pursuant to subdivision (a) shall be available as a public record for at least 10 days prior to the effective date of the award.", "", by rfl⟩
def clause2671 : Clause snapshot :=
  ⟨(301, 23), "RTC9270.2006538618", 5, "(1) ",
   .meaning "Investigation" .means "any oral or written inquiry directed to any person, organization, or governmental agency", "", by rfl⟩
def clause2672 : Clause snapshot :=
  ⟨(301, 23), "RTC9270.2006538618", 6, "(2) ",
   .meaning "Surveillance" .means "the monitoring of persons, places, or events by means of electronic interception, overt or covert observations, or photography, and the use of informants", "", by rfl⟩
def clause2673 : Clause snapshot :=
  ⟨(302, 4), "RTC9274.20132532", 3, "(b) Claims pursuant to this section shall be filed within 90 days from the date the bank and third-party charges were incurred by the taxpayer. ",
   .procedure .response "Within 30 days from the date the claim is received, the board shall respond to the claim.", " If the board denies the claim, the taxpayer shall be notified in writing of the reason or reasons for the denial of the claim.", by rfl⟩
def clause2674 : Clause snapshot :=
  ⟨(302, 8), "RTC9278.202247425", 36, "(o) ",
   .window "This section" .ends ⟨2028, 1, 1⟩, "", by rfl⟩
def clause2675 : Clause snapshot :=
  ⟨(303, 0), "RTC9410.199555538", 0, "",
   .meaning "Contractor" .includes "a subcontractor", "", by rfl⟩
def clause2676 : Clause snapshot :=
  ⟨(303, 8), "RTC95.20183362", 1, "(a) ",
   .meaning "Local agency" .means "a city, county, and special district", "", by rfl⟩
def clause2677 : Clause snapshot :=
  ⟨(303, 8), "RTC95.20183362", 2, "(b) (1) (A) ",
   .meaning "Jurisdiction" .means "a local agency, school district, community college district, or county superintendent of schools", "", by rfl⟩
def clause2678 : Clause snapshot :=
  ⟨(303, 8), "RTC95.20183362", 8, "(d) ",
   .meaning "Taxable assessed value" .means "total assessed value minus all exemptions other than the homeowners’ and business inventory exemptions", "", by rfl⟩
def clause2679 : Clause snapshot :=
  ⟨(303, 8), "RTC95.20183362", 11, "(f) ",
   .meaning "School entities" .means "school districts, community college districts, the Educational Revenue Augmentation Fund, and county superintendents of schools", "", by rfl⟩
def clause2680 : Clause snapshot :=
  ⟨(303, 8), "RTC95.20183362", 19, "(i) ",
   .meaning "City clerk" .means "the clerk of the governing body of a city or city and county", "", by rfl⟩
def clause2681 : Clause snapshot :=
  ⟨(303, 8), "RTC95.20183362", 20, "(j) ",
   .meaning "Executive officer" .means "the\n\t\t\t\t  executive officer of a local agency formation commission", "", by rfl⟩
def clause2682 : Clause snapshot :=
  ⟨(303, 8), "RTC95.20183362", 21, "(k) ",
   .meaning "City" .means "any city whether general law or charter, except a city and county", "", by rfl⟩
def clause2683 : Clause snapshot :=
  ⟨(303, 15), "RTC95.60.202256953", 2, "(1) ",
   .meaning "Authority" .means "a county assessor’s joint powers authority", "", by rfl⟩
def clause2684 : Clause snapshot :=
  ⟨(303, 15), "RTC95.60.202256953", 3, "(2) ",
   .meaning "Department" .means "the Department of Finance", "", by rfl⟩
def clause2685 : Clause snapshot :=
  ⟨(303, 15), "RTC95.60.202256953", 4, "(3) ",
   .meaning "Lead county" .means "a county designated by the department to accept program funds on behalf of an authority", "", by rfl⟩
def clause2686 : Clause snapshot :=
  ⟨(303, 15), "RTC95.60.202256953", 5, "(4) ",
   .meaning "Program" .means "the County Assessors’ Grant Program, as established by this section", "", by rfl⟩
def clause2687 : Clause snapshot :=
  ⟨(306, 0), "RTC97.68.20224511", 8, "(3) ",
   .meaning "In lieu local\n\t\t\t\t\t\tsales and use tax revenues" .means "those revenues that are transferred under this section to a county or a city from a Sales and Use Tax Compensation Fund or an Educational Revenue Augmentation Fund", "", by rfl⟩
def clause2688 : Clause snapshot :=
  ⟨(306, 10), "RTC97.81.201052", 9, "(2) ",
   .meaning "County equity amount" .means "one hundred thousand dollars ($100,000) in the 2011–12 fiscal year, and two hundred thousand dollars ($200,000) in the 2012–13 fiscal year and each fiscal year thereafter", "", by rfl⟩
def clause2689 : Clause snapshot :=
  ⟨(307, 8), "RTC99.3.20147844", 2, "(1) ",
   .meaning "Local agency" .means "a local agency as defined by subdivision (a) of Section 95, and does not include any school entity as defined in subdivision (f) of Section 95", "", by rfl⟩
def clause2690 : Clause snapshot :=
  ⟨(307, 8), "RTC99.3.20147844", 3, "(2) ",
   .meaning "Consenting local agency" .means "a local agency that has adopted a resolution of its governing body consenting to the annexation development plan", "", by rfl⟩
def clause2691 : Clause snapshot :=
  ⟨(307, 8), "RTC99.3.20147844", 4, "(3) ",
   .meaning "Territory" .means "all or part of the land that is included in the resolution of application for change of organization or reorganization filed by the local agency", "", by rfl⟩
def clause2692 : Clause snapshot :=
  ⟨(307, 8), "RTC99.3.20147844", 15, "(i) ",
   .window "This section" .ends ⟨2025, 1, 1⟩, "", by rfl⟩
def clause2693 : Clause snapshot :=
  ⟨(0, 5), "RTC100.11.20067913", 15, "(A) The original cost of the completed facility, including land, but not including, track and track materials, is equal to or ",
   .amount "exceeds" 100000000, ".", by rfl⟩
def clause2694 : Clause snapshot :=
  ⟨(2, 6), "RTC10753.20035949", 2, "(c) (1) In the event that any commercial vehicle is modified or additions are made to the chassis or body at a cost of ",
   .amount "or more" 2000, ", but not including any change of engine of the same type or any cost of repairs to a commercial vehicle, the owner of the commercial vehicle shall report any modification or addition to the department and the department shall\n\t\t\t\t\t\tclassify or reclassify the commercial vehicle in its proper class as provided in Section 10753.2, taking into consideration the increase in the market value of the commercial vehicle due to those modifications or additions, and any reclassification resulting in an increase in market value shall be based on the cost to the consumer of those modifications or additions. In the event any vehicle is modified or altered resulting in a decrease in the market value thereof of two hundred dollars ($200) or more as reported to and determined by the department, the department shall classify or reclassify the vehicle in its proper class as provided in Section 10753.2.", by rfl⟩
def clause2695 : Clause snapshot :=
  ⟨(2, 6), "RTC10753.20035949", 2, "(c) (1) In the event that any commercial vehicle is modified or additions are made to the chassis or body at a cost of two thousand dollars ($2,000) or more, but not including any change of engine of the same type or any cost of repairs to a commercial vehicle, the owner of the commercial vehicle shall report any modification or addition to the department and the department shall\n\t\t\t\t\t\tclassify or reclassify the commercial vehicle in its proper class as provided in Section 10753.2, taking into consideration the increase in the market value of the commercial vehicle due to those modifications or additions, and any reclassification resulting in an increase in market value shall be based on the cost to the consumer of those modifications or additions. In the event any vehicle is modified or altered resulting in a decrease in the market value thereof of ",
   .amount "or more" 200, " as reported to and determined by the department, the department shall classify or reclassify the vehicle in its proper class as provided in Section 10753.2.", by rfl⟩
def clause2696 : Clause snapshot :=
  ⟨(2, 6), "RTC10753.20035949", 4, "(A) When the cost of any modification or addition to the chassis or body of a commercial vehicle is ",
   .amount "less than" 2000, ".", by rfl⟩
def clause2697 : Clause snapshot :=
  ⟨(3, 0), "RTC10770.19986012", 0, "(a) If the fee for an original registration is not paid ",
   .deadline false 20, " it becomes delinquent, a penalty equal to 20 percent of the fee shall be added and collected with the fee.", by rfl⟩
def clause2698 : Clause snapshot :=
  ⟨(3, 20), "RTC10856.19986001", 2, "(c) Upon receipt of an application for original registration, the department shall collect the required fee for the current registration year. No penalty shall be imposed if the department receives the application and fee ",
   .deadline false 20, " the fee becomes\n\t\t\t\t\t\tdue.", by rfl⟩
def clause2699 : Clause snapshot :=
  ⟨(4, 2), "RTC10879.199412112", 6, "(3) Upon a bona fide sale or transfer of the vehicle, the lien on the vehicle being sold or transferred shall be released if the lessor has paid the registration and license fees ",
   .deadline false 30, " the lessor is issued notice and demand by the Franchise Tax Board in accordance with subdivision (b).", by rfl⟩
def clause2700 : Clause snapshot :=
  ⟨(4, 2), "RTC10879.199412112", 8, "(b) If, ",
   .deadline false 30, " notice and demand is issued to the lessor by the Franchise Tax Board, the lessor fails to pay the registration and license fees required to register the vehicle, all of the following shall apply to the lessor:", by rfl⟩
def clause2701 : Clause snapshot :=
  ⟨(4, 15), "RTC11001.5.201929136", 4, "(b) (1) Notwithstanding Section 11001, net funds collected as a\n\t\t\t\t\t result of procedures developed for greater compliance with vehicle license fee laws in order to increase the amount of vehicle license fee collections shall be reported monthly to the Controller, and at the same time, deposited in the State Treasury to the credit of the Vehicle License Collection Account of the Local Revenue Fund as established pursuant to Section 17600 of the Welfare and Institutions Code. All revenues ",
   .amount "in excess of" 14000000, " in the 2004–05 fiscal year and in any fiscal year thereafter shall be allocated to cities, counties, and cities and counties as follows:", by rfl⟩
def clause2702 : Clause snapshot :=
  ⟨(4, 15), "RTC11001.5.201929136", 8, "(2) The amendments made to this section by the act that added this paragraph are operative upon the enactment of that act. However, the amendments made by the act that added this paragraph apply to revenues in the Vehicle License Collection Account ",
   .amount "in excess of" 14000000, " in the 2004–05 fiscal year and any fiscal year thereafter.", by rfl⟩
def clause2703 : Clause snapshot :=
  ⟨(5, 9), "RTC11101.19671221", 0, "This part is applicable only in a county which has adopted a general plan providing for a network of county expressways and has financed the first phase of the construction of such highways from a county highway bond issue totaling ",
   .amount "at least" 70000000, ". This part is necessary to provide needed revenue to continue further construction of such an expressway system without increasing the property tax.", by rfl⟩
def clause2704 : Clause snapshot :=
  ⟨(5, 14), "RTC11106.19671221", 1, "(a) A provision fixing the annual amount of the license fee which shall be an amount ",
   .amount "not exceeding" 10, " for every vehicle of a type subject to registration under the Vehicle Code. The ordinance may provide a different fee for any class of vehicles provided no fee\n\t\t\t\t  shall exceed ten dollars ($10) per vehicle.", by rfl⟩
def clause2705 : Clause snapshot :=
  ⟨(8, 18), "RTC11451.198749814", 2, "(c) In the case of a deposit or other credits or personal property for which the transfer or other disposition is prevented, the depository institution required to prevent transfer or other disposition shall send a notice by first-class mail to each person named on a deposit, other credits, or personal property included in the notice from the board, provided a current address for each person is available to the depository institution. This notice shall inform each person as to the reason for preventing transfer or disposition of the deposit or other credits or personal property, the amount thereof which is prevented from transfer or other disposition, and the date by which that amount is to be remitted to\n\t\t\t\t\t\tthe board. An institution may assess the deposit or other credits or personal property of each person receiving this notice a reasonable service charge ",
   .amount "not to exceed" 3, ".", by rfl⟩
def clause2706 : Clause snapshot :=
  ⟨(9, 21), "RTC11522.199123614", 0, "If the purchaser of a business fails to withhold a sufficient amount of the purchase price as required, the purchaser becomes personally liable for the payment of the amount required to be withheld by him or her to the extent of the purchase price, valued in money. ",
   .deadline true 60, " receiving a written request from the purchaser for a certificate, or within 60 days from the date the former owner’s records are made available for audit, whichever period expires later, but in any event not later than 90 days after receiving the request, or 90 days from the date of the sale of the business, whichever period expires later,\n\t\t\t\t\t\tthe board shall either issue the certificate or mail notice to the purchaser, at his or her address as it appears on the records of the board, of the amount that must be paid as a condition of issuing the certificate. Failure of the board to mail the notice will release the purchaser from any further obligation to withhold from the purchase price as provided in this article. The last date upon which the obligation of the successor may be enforced shall be not later than three years after the date the board is notified of the purchase of the business.", by rfl⟩
def clause2707 : Clause snapshot :=
  ⟨(10, 7), "RTC11551.201135120", 0, "If the board determines that any amount, penalty, or interest has been paid more than once or has been erroneously or illegally collected or computed, the board shall set forth that fact in the records of the board and shall certify the amount collected in excess of the amount legally due and the person from whom it was collected or by whom paid. The excess amount collected or paid shall be credited by the board on any\n\t\t\t\t\t\tamounts then due and payable from the person from whom the excess amount was collected or by whom it was paid under this part, and the balance shall be refunded to the person, or his or her successors, administrators, or executors. Any proposed determination by the board pursuant to this section with respect to an amount ",
   .amount "in excess of" 50000, " shall be available as a public record for at least 10 days prior to the effective date of that determination.", by rfl⟩
def clause2708 : Clause snapshot :=
  ⟨(10, 16), "RTC11573.1957808", 0, "",
   .deadline true 90, " the mailing of the notice of the board’s action upon a claim for refund or credit, the claimant may bring an action against the board on the grounds set forth in the claim in a court of competent jurisdiction in any city or city and county of this State in which the Attorney General has an office for the recovery of the whole or any part of the amount with respect to which the claim has been disallowed.", by rfl⟩
def clause2709 : Clause snapshot :=
  ⟨(10, 22), "RTC11596.201135121", 0, "If any amount for taxes, penalty, and interest has been illegally determined either by the person filing the return or by the board, the board shall set forth that fact in its records, certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made, and authorize the cancellation of the amount upon the records of the board. Any proposed determination by the\n\t\t\t\t\t\tboard pursuant to this section with respect to an amount ",
   .amount "in excess of" 50000, " shall be available as a public record for at least 10 days prior to the effective date of that determination.", by rfl⟩
def clause2710 : Clause snapshot :=
  ⟨(10, 23), "RTC11597.2000105221.3", 0, "(a) Any penalty provided for in Section 11341, 11354, 11405, or 11430 may be canceled by the board upon a finding that (1) the failure to make a timely payment is due to reasonable cause and circumstances beyond the taxpayer’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, provided the principal payment is made ",
   .deadline false 30, " the delinquency date, or (2) there was an inadvertent error in the amount of payment made by the taxpayer, provided the principal payment for the\n\t\t\t\t\t\tproper amount of tax due is made within 10 days after the notice of shortage is mailed by the board.", by rfl⟩
def clause2711 : Clause snapshot :=
  ⟨(10, 23), "RTC11597.2000105221.3", 0, "(a) Any penalty provided for in Section 11341, 11354, 11405, or 11430 may be canceled by the board upon a finding that (1) the failure to make a timely payment is due to reasonable cause and circumstances beyond the taxpayer’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, provided the principal payment is made within 30 days after the delinquency date, or (2) there was an inadvertent error in the amount of payment made by the taxpayer, provided the principal payment for the\n\t\t\t\t\t\tproper amount of tax due is made ",
   .deadline false 10, " the notice of shortage is mailed by the board.", by rfl⟩
def clause2712 : Clause snapshot :=
  ⟨(10, 23), "RTC11597.2000105221.3", 1, "(b) Except as provided in subdivision (c), any taxpayer seeking cancellation of the penalty shall file with the board a petition for cancellation or refund within 20 days of payment of the principal amount of the tax or ",
   .deadline false 20, " the board mails notice of the entry of the penalty, whichever date is later. The petition shall be accompanied by a statement under penalty of perjury setting forth the facts upon which the claim for relief is based.", by rfl⟩
def clause2713 : Clause snapshot :=
  ⟨(11, 10), "RTC11656.2000105221.5", 0, "(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 2 (commencing with Section 11251) of this part, or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined ",
   .amount "not more than" 1000, " or imprisoned no more than one year, or both,\n\t\t\t\t\t together with the costs of prosecution:", by rfl⟩
def clause2714 : Clause snapshot :=
  ⟨(11, 21), "RTC11911.19671332", 0, "(a) The board of supervisors of any county or city and county, by an ordinance adopted pursuant to this part, may impose, on each deed, instrument, or writing by which any lands, tenements, or other realty sold within the county shall be granted, assigned, transferred, or otherwise conveyed to, or vested in, the purchaser or purchasers, or any other person or persons, by his or their direction, when the consideration or value of the interest or property conveyed (exclusive of the value of any lien or encumbrance remaining thereon at the time of sale) ",
   .amount "exceeds" 100, " a tax at the rate of fifty-five cents ($0.55) for each five hundred\n\t\t\t\t\t dollars ($500) or fractional part thereof.", by rfl⟩
def clause2715 : Clause snapshot :=
  ⟨(11, 21), "RTC11911.19671332", 1, "(b) The legislative body of any city which is within a county which has imposed a tax pursuant to subdivision (a) may, by an ordinance adopted pursuant to this part, impose, on each deed, instrument, or writing by which any lands, tenements, or other realty sold within the city shall be granted, assigned, transferred, or otherwise conveyed to, or vested in, the purchaser or purchasers, or any other person or persons, by his or their direction, when the consideration or value of the interest or property conveyed (exclusive of the value of any lien or encumbrance remaining thereon at the time of sale) ",
   .amount "exceeds" 100, ", a tax at the rate of one-half the amount specified in subdivision (a) for each five hundred dollars ($500) or fractional part thereof.", by rfl⟩
def clause2716 : Clause snapshot :=
  ⟨(14, 2), "RTC12206.20269312", 90, "(B) Five hundred million dollars ($500,000,000) for the 2020 calendar year, and ",
   .amount "up to" 500000000, " for the 2021 calendar year and every year thereafter.\n\t\t\t\t\t\tAllocations shall only be available pursuant to this subparagraph in the 2021 calendar year and thereafter if the annual Budget Act, or if any bill providing for appropriations related to the Budget Act, specifies an amount to be available for allocation in that calendar year by the California Tax Credit Allocation Committee, after the California Tax Credit Allocation Committee and the California Debt Limit Allocation Committee have adopted regulations, rules, or guidelines to align the programs of both committees with the objective of increasing production and containing costs as described in clause (iii). The California Tax Credit Allocation Committee shall accept applications for the 2021 calendar year not sooner than 30 days after these regulations, rules, or guidelines have been adopted. The California Debt Limit Allocation Committee shall not accept applications for the 2021 calendar year\n\t\t\t\t\t\tfor bond allocations for an eligible project under this section prior to issuing, reviewing, and publishing a new tax-exempt private activity bond demand survey. A housing sponsor receiving a nonfederally subsidized allocation under subdivision (c) shall not be eligible for receipt of the housing credit allocated from the increased amount under this subparagraph. Except as provided in clause (vi), a housing sponsor receiving a nonfederally subsidized allocation under subdivision (c) shall remain eligible for receipt of the housing credit allocated from the credit ceiling amount under subparagraph (A).", by rfl⟩
def clause2717 : Clause snapshot :=
  ⟨(14, 3), "RTC12206.20269312.5", 86, "(B) Five\n\t\t\t\t\t\thundred million dollars ($500,000,000) for the 2020 calendar year, and ",
   .amount "up to" 500000000, " for the 2021 calendar year and every year thereafter. Allocations shall only be available pursuant to this subparagraph in the 2021 calendar year and thereafter if the annual Budget Act, or if any bill providing for appropriations related to the Budget Act, specifies an amount to be available for allocation in that calendar year by the California Tax Credit Allocation Committee, after the California Tax Credit Allocation Committee and the California Debt Limit Allocation Committee have adopted regulations, rules, or guidelines to align the programs of both committees with the objective of increasing production and containing costs as described in clause (iii). The California Tax Credit Allocation Committee shall accept applications for the 2021 calendar year not sooner than 30 days after these regulations, rules, or guidelines have been adopted. The California Debt Limit Allocation\n\t\t\t\t\t\tCommittee shall not accept applications for the 2021 calendar year for bond allocations for an eligible project under this section prior to issuing, reviewing, and publishing a new tax-exempt private activity bond demand survey. A housing sponsor receiving a nonfederally subsidized allocation under subdivision (c) shall not be eligible for receipt of the housing credit allocated from the increased amount under this subparagraph. Except as provided in clause (vi), a housing sponsor receiving a nonfederally subsidized allocation under subdivision (c) shall remain eligible for receipt of the housing credit allocated from the credit ceiling amount under subparagraph (A).", by rfl⟩
def clause2718 : Clause snapshot :=
  ⟨(14, 3), "RTC12206.20269312.5", 98, "(iv) Of the amount available pursuant to this subparagraph, and notwithstanding any other requirement of this section, the California Tax Credit Allocation Committee may allocate ",
   .amount "up to" 200000000, " for housing financed by the California Housing Finance Agency under its Mixed-Income Program.", by rfl⟩
def clause2719 : Clause snapshot :=
  ⟨(14, 4), "RTC12207.20229762", 1, "(b) (1) The aggregate amount of credit that may be allocated and certified pursuant to this section, Section 17053.87, and Section 23687 shall be an amount ",
   .amount "equal to" 500000000, ".", by rfl⟩
def clause2720 : Clause snapshot :=
  ⟨(14, 6), "RTC12209.202235", 0, "(a) Notwithstanding Sections 12207 and 12208 to the contrary, for the years 2020 and 2021, the total amount of all credits otherwise allowable under Sections 12207 and 12208, including any credit amount allowed to be carried over pursuant to those sections or subdivision (c), shall not reduce the “tax,” as described by Section 12201, by ",
   .amount "more than" 5000000, " for a given year.", by rfl⟩
def clause2721 : Clause snapshot :=
  ⟨(14, 15), "RTC12251.20143627", 0, "(a) Each calendar year, insurers transacting insurance in this state and whose annual tax for the preceding calendar year was ",
   .amount "or more" 20000, " shall make prepayments of the annual tax for the current calendar year imposed by Section 28 of Article XIII of the California Constitution and this part, provided that prepayments shall not be made with respect to the tax on ocean\n\t\t\t\t\t\tmarine insurance underwriting profit or any retaliatory tax.", by rfl⟩
def clause2722 : Clause snapshot :=
  ⟨(14, 23), "RTC12260.20143628", 0, "(a) Notwithstanding any other provision of this article, the commissioner may relieve an insurer of its obligation to make prepayments if the insurer establishes to the satisfaction of the commissioner that either the insurer has ceased to transact insurance in this state, or the insurer’s annual tax for the current year will be ",
   .amount "less than" 20000, ".", by rfl⟩
def clause2723 : Clause snapshot :=
  ⟨(16, 0), "RTC12428.20133367", 0, "(a) An insurer or surplus line broker against which a deficiency assessment is made under Section 12424 or 12425 may petition for redetermination of the deficiency assessment ",
   .deadline false 30, " service upon the insurer or surplus line broker of the notice thereof, by filing with the board a written petition setting forth the grounds of objection to the deficiency assessment and the correction sought.\n\t\t\t\t\t\tAt the time the petition is filed with the board, a copy of the petition shall be filed with the commissioner.", by rfl⟩
def clause2724 : Clause snapshot :=
  ⟨(16, 22), "RTC12602.20133394", 0, "(a) On and after January 1, 1994, and before January 1, 1995, each insurer whose annual taxes ",
   .amount "exceed" 50000, " shall make payment by electronic funds transfer, as defined by Section 45 of the Insurance Code. On and after January 1, 1995, each insurer whose annual taxes exceed twenty thousand dollars ($20,000) shall make payment by electronic funds transfer. The insurer shall\n\t\t\t\t\t\tchoose one of the acceptable methods described in Section 45 of the Insurance Code for completing the electronic funds transfer.", by rfl⟩
def clause2725 : Clause snapshot :=
  ⟨(16, 22), "RTC12602.20133394", 0, "(a) On and after January 1, 1994, and before January 1, 1995, each insurer whose annual taxes exceed fifty thousand dollars ($50,000) shall make payment by electronic funds transfer, as defined by Section 45 of the Insurance Code. On and after January 1, 1995, each insurer whose annual taxes ",
   .amount "exceed" 20000, " shall make payment by electronic funds transfer. The insurer shall\n\t\t\t\t\t\tchoose one of the acceptable methods described in Section 45 of the Insurance Code for completing the electronic funds transfer.", by rfl⟩
def clause2726 : Clause snapshot :=
  ⟨(17, 20), "RTC12832.19831092371", 0, "Every person who attempts or purports to exercise any of the rights, privileges or powers of a suspended domestic insurer or attempts to transact any intrastate business in this state in behalf of a forfeited foreign insurer is guilty of a misdemeanor. Upon conviction he shall be punished by a fine ",
   .amount "not exceeding" 2000, ", or by imprisonment in a county jail not exceeding one year, or by both such fine and imprisonment.", by rfl⟩
def clause2727 : Clause snapshot :=
  ⟨(18, 0), "RTC12951.202449932", 0, "(a) If any amount has been illegally assessed, the board shall set forth that fact in its records, certify the amount determined to be assessed in excess of the amount legally assessed and the insurer or surplus line broker against which the assessment was made, and authorize the cancellation of the amount upon the records of the Controller and the board. The board shall mail a notice to the insurer or surplus line broker of any cancellation authorized. Any determination by the board pursuant to this section with respect to an amount ",
   .amount "in excess of" 50000, " shall be available as a public record for at least 10 days after the effective date of that determination.", by rfl⟩
def clause2728 : Clause snapshot :=
  ⟨(18, 2), "RTC12977.202449933", 2, "(c) Any determination by the board pursuant to this section with\n\t\t\t\t  respect to an amount ",
   .amount "in excess of" 50000, " shall be available as a public record for at least 10 days after the effective date of that determination.", by rfl⟩
def clause2729 : Clause snapshot :=
  ⟨(18, 6), "RTC12981.1961740", 0, "",
   .deadline true 30, " disallowing any claim for refund or credit in whole or in part the board shall mail notice of its action to the claimant at its address as it appears in the records of the board.", by rfl⟩
def clause2730 : Clause snapshot :=
  ⟨(18, 10), "RTC12983.5.1982327167", 0, "If any overpayment of taxes imposed by this part is refunded or credited ",
   .deadline false 90, " the due date of the tax for the year for which the overpayment was made, no interest shall be allowed on that overpayment.", by rfl⟩
def clause2731 : Clause snapshot :=
  ⟨(18, 16), "RTC13103.1961740", 0, "",
   .deadline true 90, " the mailing of the notice of the board’s action upon a claim for refund or credit, the claimant may bring an action against the board on the grounds set forth in the claim in a court of competent jurisdiction in any county or city and county in the State in which the Attorney General has an office for the recovery of the whole or any part of the amount with respect to which the claim has been disallowed. The Attorney General shall defend the action.", by rfl⟩
def clause2732 : Clause snapshot :=
  ⟨(19, 5), "RTC13220.199311423", 6, "(2) If an amount refunded as provided under paragraph (2) of subdivision (a) of Section 13210 ",
   .deadline false 120, " a claim or return is filed, or\n\t\t\t\t  within 120 days after the last date for filing the tax return, whichever is later, no interest shall be allowed on the amount of the refund.", by rfl⟩
def clause2733 : Clause snapshot :=
  ⟨(19, 5), "RTC13220.199311423", 6, "(2) If an amount refunded as provided under paragraph (2) of subdivision (a) of Section 13210 within 120 days after a claim or return is filed, or\n\t\t\t\t  ",
   .deadline false 120, " the last date for filing the tax return, whichever is later, no interest shall be allowed on the amount of the refund.", by rfl⟩
def clause2734 : Clause snapshot :=
  ⟨(20, 5), "RTC13504.1982153515", 0, "Upon final determination of the federal estate tax due, the personal representative shall, ",
   .deadline false 60, " that determination, give written notice of it to the Controller. If any additional tax is due under this part by reason of this determination, the personal representative shall pay the same, together with interest as provided in Section 13550, at the same time he or she files the notice.", by rfl⟩
def clause2735 : Clause snapshot :=
  ⟨(20, 22), "RTC13557.1982153515", 0, "If the bond is not filed ",
   .deadline false 20, " the date of the filing of the order requiring it, the letters of the personal representative affected shall be revoked upon motion of the Controller.", by rfl⟩
def clause2736 : Clause snapshot :=
  ⟨(22, 2), "RTC13810.1982153515", 0, "When the Controller claims that a decedent was domiciled in this state at the time of his or her death and the taxing authorities of another state or states make a like claim on behalf of their state or states, the Controller may make a written agreement of compromise with the other taxing authorities and the executor or administrator that a certain sum shall be accepted in full satisfaction of any and all death taxes imposed by this state, including any interest to the date of filing the agreement. The agreement shall also fix the amount to be accepted by the other states in full satisfaction of death taxes. The executor or administrator is hereby\n\t\t\t\t\t\tauthorized to make that agreement. Either the Controller or the executor or administrator shall file the agreement, or a duplicate, with the authority that would be empowered to determine death taxes for this state if there had been no agreement; and thereupon the tax shall be deemed conclusively fixed as therein provided. Unless the tax is paid ",
   .deadline false 90, " filing the agreement, interest shall thereafter accrue upon the amount fixed in the agreement but the time between the decedent’s death and the filing shall not be included in computing the interest.", by rfl⟩
def clause2737 : Clause snapshot :=
  ⟨(22, 20), "RTC13830.1.1982153515", 0, "In any case in which this state and one or more other states each claims that it was the domicile of a decedent at his or her death, at any time prior to the commencement of legal action for determination of domicile within this state or within 60 days thereafter, any executor, or the taxing official of any such state, may elect to invoke the provisions of this article. That executor or taxing official shall send a notice of that election by registered mail, receipt requested, to the taxing official of each such state and to each executor, ancillary administrator, and interested person. ",
   .deadline true 40, " the receipt of that notice of election, any\n\t\t\t\t\t\texecutor may reject that election by sending a notice, by registered mail, receipt requested, to all persons originally required to be sent a notice of election. When an election has been rejected by an executor, no further proceedings shall be had under this article. If that election is not rejected within the 40-day period, the dispute as to death taxes shall be determined solely as provided in this article. No other proceedings to determine or assess those death taxes shall thereafter be prosecuted in any court of this state or otherwise.", by rfl⟩
def clause2738 : Clause snapshot :=
  ⟨(24, 10), "RTC155.20.20244981", 1, "(b) (1) (A) The board of supervisors shall have no authority to exempt property with a total base\n\t\t\t\t\t\tyear value, as adjusted by an annual inflation factor pursuant to subdivision (f) of Section 110.1, or full value of ",
   .amount "more than" 10000, ", except as otherwise provided in subparagraph (B).", by rfl⟩
def clause2739 : Clause snapshot :=
  ⟨(25, 2), "RTC1606.20014077", 0, "(a) (1) Any applicant for a change of an assessment on the local roll or the assessor, in those cases where the assessed value of the property involved, as shown on the current assessment roll, ",
   .amount "exceeds" 100000, " without regard to any exemptions, may initiate an exchange of information with the other party by submitting the following data to the other party and the clerk in writing:", by rfl⟩
def clause2740 : Clause snapshot :=
  ⟨(26, 4), "RTC1622.1974180", 0, "An assessment appeals board shall consist of three members selected by lot by the presiding judge of the superior court of the county from among those persons nominated for that purpose by the members of the county board of supervisors. ",
   .deadline true 60, " the adoption of the ordinance providing for the creation of assessment appeals boards, each member of the board of supervisors shall nominate not less than three nor more than five persons for appointment to the assessment appeals boards.", by rfl⟩
def clause2741 : Clause snapshot :=
  ⟨(26, 16), "RTC1624.4.1996108723", 1, "(b) ",
   .deadline true 10, " the filing of the statement, or within 10 days after the service of the statement as provided in subdivision (a), whichever is later, the board member alleged therein to be disqualified may file with the clerk his or her consent in writing that the action or proceeding be tried before another member, or may file with the clerk his or her written answer admitting or denying any or all of the allegations contained in the statement and setting forth any additional fact or facts material or relevant to the question of his or her disqualification.  The clerk shall transmit a copy of the member’s consent or answer to each party who shall have appeared in the proceeding.  Every statement and every answer shall be verified by oath in the manner prescribed by Section 446 of the Code of Civil Procedure for the verification of pleadings.  The statement of a party objecting to the member on the ground of the member’s disqualification, shall be presented at the earliest practicable opportunity, after discovery of the facts constituting the ground of the member’s disqualification, and in any event before the commencement of the hearing of any issue of fact in the proceeding before the member.", by rfl⟩
def clause2742 : Clause snapshot :=
  ⟨(26, 16), "RTC1624.4.1996108723", 1, "(b) Within 10 days after the filing of the statement, or ",
   .deadline false 10, " the service of the statement as provided in subdivision (a), whichever is later, the board member alleged therein to be disqualified may file with the clerk his or her consent in writing that the action or proceeding be tried before another member, or may file with the clerk his or her written answer admitting or denying any or all of the allegations contained in the statement and setting forth any additional fact or facts material or relevant to the question of his or her disqualification.  The clerk shall transmit a copy of the member’s consent or answer to each party who shall have appeared in the proceeding.  Every statement and every answer shall be verified by oath in the manner prescribed by Section 446 of the Code of Civil Procedure for the verification of pleadings.  The statement of a party objecting to the member on the ground of the member’s disqualification, shall be presented at the earliest practicable opportunity, after discovery of the facts constituting the ground of the member’s disqualification, and in any event before the commencement of the hearing of any issue of fact in the proceeding before the member.", by rfl⟩
def clause2743 : Clause snapshot :=
  ⟨(26, 23), "RTC1630.1966147", 1, "(b) The written statement of intention may be granted or denied by the governing body at its discretion.  A reasonable fee ",
   .amount "not to exceed" 10, " may be charged for each such statement.", by rfl⟩
def clause2744 : Clause snapshot :=
  ⟨(27, 1), "RTC1637.19951643", 2, "(2) For counties in which the board of supervisors has not adopted the provisions of Section 1641.1, the total assessed value of the property under consideration, as shown on the current assessment roll, does ",
   .amount "not exceed" 500000, "; or the property under consideration is a single-family dwelling, condominium or cooperative, or a multiple-family dwelling of four units or less regardless of value.", by rfl⟩
def clause2745 : Clause snapshot :=
  ⟨(27, 7), "RTC1641.1.1983122414", 3, "If a request is not filed with the county board of equalization or assessment appeals board, the protesting party or the assessor may, ",
   .deadline false 14, " mailing of the hearing officer’s report and recommendation, make application for a hearing before the county board or the assessment appeals board, and the application shall be set for hearing by the county board or the assessment appeals board.  The board may consider, but shall not be bound by, the recommendation of the assessment hearing officer.", by rfl⟩
def clause2746 : Clause snapshot :=
  ⟨(27, 11), "RTC1642.198814801", 0, "(a) An assessee of mining or mineral property located in more than one county and alleged to be unitary property, may, within the time specified in Sections 1603 and 1605, request a hearing before a panel comprising one assessment hearing officer from each county in which that unitary property is located by filing in each county concerned a multicounty application for reduction of assessment.  The board of supervisors of each county in which the unitary property is located shall appoint one assessment hearing officer pursuant to Section 1636.  In the event that the unitary property is located in an even number of counties, the assessment hearing officers shall designate one additional assessment hearing officer who shall be included in the panel.  If the assessment hearing officers fail to designate the additional hearing officer ",
   .deadline false 60, " the application is filed, the Office of Administrative Hearings shall designate the additional assessment hearing officer.", by rfl⟩
def clause2747 : Clause snapshot :=
  ⟨(27, 18), "RTC1647.1973710", 0, "Annually, on or before August 15th, the auditor shall prepare duplicate valuation statements, verified by his attached affidavit, from the local roll as corrected for changes made during July. ",
   .deadline true 60, " the close of the assessment year, he shall prepare new statements to reflect all corrections of the roll.", by rfl⟩
def clause2748 : Clause snapshot :=
  ⟨(29, 8), "RTC16860.19771079", 0, "Within four years from the last date prescribed for filing the return or within one year from the date the tax was paid, or ",
   .deadline false 90, " a determination under Section 16851 is issued, whichever is later, any person who has paid the tax may bring an action against the state in the superior court having jurisdiction to have the tax refunded, in whole or in part.", by rfl⟩
def clause2749 : Clause snapshot :=
  ⟨(30, 3), "RTC170.20255492", 7, "(b) Upon receiving a proper application, the assessor shall appraise the property and determine separately the full cash value of land, improvements and personalty immediately before and after the damage or destruction. If the sum of the full cash values of the land, improvements and personalty before the damage or destruction exceeds the sum of the values after\n\t\t\t\t\t\tthe damage by ",
   .amount "or more" 10000, ", the assessor shall also separately determine the percentage reductions in value of land, improvements and personalty due to the damage or destruction. The assessor shall reduce the values appearing on the assessment roll by the percentages of damage or destruction computed pursuant to this subdivision, and the taxes due on the property shall be adjusted as provided in subdivision (e). However, the amount of the reduction shall not exceed the actual loss.", by rfl⟩
def clause2750 : Clause snapshot :=
  ⟨(30, 17), "RTC17014.199412434", 10, "(2)This subdivision shall not apply to any individual, including any spouse described in paragraph (3), who has income from stocks, bonds, notes, or other intangible personal property ",
   .amount "in excess of" 200000, " in any taxable year in which the employment-related contract\n\t\t\t\t\t is in effect. In the case of an individual who is married, this paragraph shall be applied to the income of each spouse separately.", by rfl⟩
def clause2751 : Clause snapshot :=
  ⟨(32, 11), "RTC17039.2.2009172", 14, "(g) The provisions of this section shall not apply to a taxpayer with net business income of ",
   .amount "less than" 500000, " for the taxable year. For purposes of this subdivision, business income means:", by rfl⟩
def clause2752 : Clause snapshot :=
  ⟨(32, 13), "RTC17039.3.202237", 0, "(a) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, for taxpayers not required to be included in a combined report under Section 25101 or 25110, or taxpayers not authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2020, and before January 1, 2022, the total of all business credits otherwise allowable under any provision of Chapter 2 (commencing with Section 17041), including the carryover of any business credit under a former provision of that chapter, for the taxable year shall not reduce the “net tax,” as defined in Section 17039, by ",
   .amount "more than" 5000000, ".", by rfl⟩
def clause2753 : Clause snapshot :=
  ⟨(32, 13), "RTC17039.3.202237", 1, "(b) Notwithstanding any provision of this part or Part\n\t\t\t\t  10.2 (commencing with Section 18401) to the contrary, for taxpayers required to be included in a combined report under Section 25101 or 25110, or taxpayers authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2020, and before January 1, 2022, the total of all business credits otherwise allowable under any provision of Chapter 2 (commencing with Section 17041), including the carryover of any business credit under a former provision of that chapter, by all members of the combined report shall not reduce the aggregate amount of “tax,” as defined in Section 23036, of all members of the combined report by ",
   .amount "more than" 5000000, ".", by rfl⟩
def clause2754 : Clause snapshot :=
  ⟨(32, 14), "RTC17039.4.20263441", 0, "(a) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, for taxpayers not required to be included in a combined report under Section 25101 or 25110, or taxpayers not authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2024, and before January 1, 2030, the total of all business credits otherwise allowable under any provision of Chapter 2 (commencing with Section 17041), including the carryover of any business credit under a former provision of that chapter, for the taxable year shall not reduce the “net tax,” as defined in Section 17039, by ",
   .amount "more than" 5000000, ".", by rfl⟩
def clause2755 : Clause snapshot :=
  ⟨(32, 14), "RTC17039.4.20263441", 1, "(b) Notwithstanding any provision of this part or\n\t\t\t\t\t\tPart 10.2 (commencing with Section 18401) to the contrary, for taxpayers required to be included in a combined report under Section 25101 or 25110, or taxpayers authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2024, and before January 1, 2030, the total of all business credits otherwise allowable under any provision of Chapter 2 (commencing with Section 17041), including the carryover of any business credit under a former provision of that chapter, by all members of the combined report shall not reduce the aggregate amount of “tax,” as defined in Section 23036, of all members of the combined report by ",
   .amount "more than" 5000000, ".", by rfl⟩
def clause2756 : Clause snapshot :=
  ⟨(32, 20), "RTC17043.200412", 0, "(a) For each taxable year beginning on or after January 1, 2005, in addition to any other taxes imposed by this part, an additional tax shall be imposed at the rate of 1 percent on that portion of a taxpayer’s taxable income ",
   .amount "in excess of" 1000000, ".", by rfl⟩
def clause2757 : Clause snapshot :=
  ⟨(32, 23), "RTC17048.198811701", 0, "(a) In lieu of the tax imposed under Section 17041, individuals with taxable income of such amounts as prescribed by the Franchise Tax Board, shall compute their taxes under tax tables prescribed by the Franchise Tax Board. The tax tables shall reflect the tax imposed under Section 17041 in income progressions of ",
   .amount "not less than" 100, ", giving effect to the marital or other status of the individual. For purposes of this part, the tax imposed by this section shall be treated as tax imposed by Section 17041.", by rfl⟩
def clause2758 : Clause snapshot :=
  ⟨(33, 0), "RTC17049.20053491", 0, "(a) If an item of income was included in the gross income of an individual for a preceding taxable year or years because it appeared that the individual had an unrestricted right to that item, a deduction is allowable for the taxable year based on the repayment of the item by the individual during the taxable year, and the amount of that deduction ",
   .amount "exceeds" 3000, ", then the tax imposed by this part for the taxable year on that individual shall be the lesser of the following:", by rfl⟩
def clause2759 : Clause snapshot :=
  ⟨(33, 1), "RTC17052.1.202567179", 1, "(2) (A) (i) The amount of the young child tax credit shall be ",
   .amount "equal to" 1176, ", multiplied by the earned income tax credit adjustment factor for the taxable year as specified for in Section 17052.", by rfl⟩
def clause2760 : Clause snapshot :=
  ⟨(33, 1), "RTC17052.1.202567179", 7, "(III) The Franchise Tax Board shall calculate a graduated reduction amount in such a manner that, for a qualified taxpayer with earned income of ",
   .amount "or more" 1, " in excess of the maximum earned income that results in a credit amount greater than zero dollars ($0) pursuant to Section 17052, the amount of the credit under this section is equal to zero. For taxable\n\t\t\t\t  years beginning on or after January 1, 2024, the graduated reduction amount calculated pursuant to this subclause shall be substituted for the twenty dollars ($20) in clause (i).", by rfl⟩
def clause2761 : Clause snapshot :=
  ⟨(33, 1), "RTC17052.1.202567179", 7, "(III) The Franchise Tax Board shall calculate a graduated reduction amount in such a manner that, for a qualified taxpayer with earned income of one dollar ($1) or more in excess of the maximum earned income that results in a credit amount ",
   .amount "greater than" 0, " pursuant to Section 17052, the amount of the credit under this section is equal to zero. For taxable\n\t\t\t\t  years beginning on or after January 1, 2024, the graduated reduction amount calculated pursuant to this subclause shall be substituted for the twenty dollars ($20) in clause (i).", by rfl⟩
def clause2762 : Clause snapshot :=
  ⟨(33, 1), "RTC17052.1.202567179", 13, "(i) Would otherwise have been allowed a tax credit under Section 17052, but has earned income, as defined in Section 32(c)(2) of the Internal Revenue Code, as modified by Section 17052, of ",
   .amount "or less" 0, ".", by rfl⟩
def clause2763 : Clause snapshot :=
  ⟨(33, 5), "RTC17052.2.20243417", 1, "(2) (A) The amount of the foster youth tax credit shall be ",
   .amount "equal to" 1176, ", multiplied by the earned income tax credit adjustment factor for the taxable year, as specified in Section 17052.", by rfl⟩
def clause2764 : Clause snapshot :=
  ⟨(33, 5), "RTC17052.2.20243417", 6, "(III) The Franchise Tax Board shall calculate a graduated reduction amount in such a manner that, for a qualified taxpayer with earned income of ",
   .amount "or more" 1, " in excess of the maximum earned income that results in a credit amount greater than zero dollars ($0) pursuant to Section 17052, the amount of the credit under this section is equal to zero. For taxable years beginning on or after January 1, 2024, the graduated reduction amount calculated pursuant to this\n\t\t\t\t  subclause shall be substituted for the twenty dollars ($20) in clause (i).", by rfl⟩
def clause2765 : Clause snapshot :=
  ⟨(33, 5), "RTC17052.2.20243417", 6, "(III) The Franchise Tax Board shall calculate a graduated reduction amount in such a manner that, for a qualified taxpayer with earned income of one dollar ($1) or more in excess of the maximum earned income that results in a credit amount ",
   .amount "greater than" 0, " pursuant to Section 17052, the amount of the credit under this section is equal to zero. For taxable years beginning on or after January 1, 2024, the graduated reduction amount calculated pursuant to this\n\t\t\t\t  subclause shall be substituted for the twenty dollars ($20) in clause (i).", by rfl⟩
def clause2766 : Clause snapshot :=
  ⟨(33, 6), "RTC17052.20262362", 42, "(m) (1) For each taxable year beginning on or after January 1, 2017, and before January 1, 2018, if the amount of credit computed pursuant to subdivisions (a) and (b) is ",
   .amount "less than or equal to" 100, " multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with no qualifying children, or less than or equal to two hundred fifty dollars ($250) multiplied by the ratio of the earned income tax credit\n\t\t\t\t\t\tadjustment factor for that taxable year divided by 0.85 for an eligible individual with one or more qualifying children, and the earned income amount is greater than or equal to the corresponding amount in the table set forth in paragraph (2) below, then in lieu of the table prescribed in paragraph (1) of subdivision (b), the credit percentage and the phaseout percentage shall be determined as follows:", by rfl⟩
def clause2767 : Clause snapshot :=
  ⟨(33, 6), "RTC17052.20262362", 42, "(m) (1) For each taxable year beginning on or after January 1, 2017, and before January 1, 2018, if the amount of credit computed pursuant to subdivisions (a) and (b) is less than or equal to one hundred dollars ($100) multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with no qualifying children, or ",
   .amount "less than or equal to" 250, " multiplied by the ratio of the earned income tax credit\n\t\t\t\t\t\tadjustment factor for that taxable year divided by 0.85 for an eligible individual with one or more qualifying children, and the earned income amount is greater than or equal to the corresponding amount in the table set forth in paragraph (2) below, then in lieu of the table prescribed in paragraph (1) of subdivision (b), the credit percentage and the phaseout percentage shall be determined as follows:", by rfl⟩
def clause2768 : Clause snapshot :=
  ⟨(33, 6), "RTC17052.20262362", 44, "(2) For each taxable year beginning on or after January 1, 2017, and before January 1, 2018, if the amount of credit computed pursuant to subdivisions (a) and (b) is ",
   .amount "less than or equal to" 100, " multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with no\n\t\t\t\t\t\tqualifying children, or less than or equal to two hundred fifty dollars ($250) multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with one or more qualifying children, then in lieu of the table prescribed in subparagraph (A) of paragraph (2) of subdivision (b), the earned income amount and the phaseout amount shall be determined as follows:", by rfl⟩
def clause2769 : Clause snapshot :=
  ⟨(33, 6), "RTC17052.20262362", 44, "(2) For each taxable year beginning on or after January 1, 2017, and before January 1, 2018, if the amount of credit computed pursuant to subdivisions (a) and (b) is less than or equal to one hundred dollars ($100) multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with no\n\t\t\t\t\t\tqualifying children, or ",
   .amount "less than or equal to" 250, " multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with one or more qualifying children, then in lieu of the table prescribed in subparagraph (A) of paragraph (2) of subdivision (b), the earned income amount and the phaseout amount shall be determined as follows:", by rfl⟩
def clause2770 : Clause snapshot :=
  ⟨(33, 6), "RTC17052.20262362", 46, "(n) (1) For each taxable year beginning on or after January 1, 2018, and before January 1, 2019, if the amount of credit computed pursuant to subdivisions (a) and (b) is ",
   .amount "less than or equal to" 103, " multiplied by the ratio of the earned income tax credit adjustment factor for that\n\t\t\t\t\t\ttaxable year divided by 0.85 for an eligible individual with no qualifying children, or less than or equal to two hundred fifty-eight dollars ($258) multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with one or more qualifying children, and the earned income amount is greater than or equal to the corresponding amount in the table set forth in paragraph (2) below, then in lieu of the table prescribed in paragraph (1) of subdivision (b), the credit percentage and the phaseout percentage shall be determined as follows:", by rfl⟩
def clause2771 : Clause snapshot :=
  ⟨(33, 6), "RTC17052.20262362", 46, "(n) (1) For each taxable year beginning on or after January 1, 2018, and before January 1, 2019, if the amount of credit computed pursuant to subdivisions (a) and (b) is less than or equal to one hundred three dollars ($103) multiplied by the ratio of the earned income tax credit adjustment factor for that\n\t\t\t\t\t\ttaxable year divided by 0.85 for an eligible individual with no qualifying children, or ",
   .amount "less than or equal to" 258, " multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with one or more qualifying children, and the earned income amount is greater than or equal to the corresponding amount in the table set forth in paragraph (2) below, then in lieu of the table prescribed in paragraph (1) of subdivision (b), the credit percentage and the phaseout percentage shall be determined as follows:", by rfl⟩
def clause2772 : Clause snapshot :=
  ⟨(33, 6), "RTC17052.20262362", 48, "(2) For each taxable year beginning on or after January 1, 2018, and before January 1, 2019, if the amount of credit computed pursuant to\n\t\t\t\t\t\tsubdivisions (a) and (b) is ",
   .amount "less than or equal to" 103, " multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with no qualifying children, or less than or equal to two hundred fifty-eight dollars ($258) multiplied by the ratio of the earned income tax credit adjustment\n\t\t\t\t\t\tfactor for that taxable year divided by 0.85 for an eligible individual with one or more qualifying children, then in lieu of the table prescribed in subparagraph (A) of paragraph (2) of subdivision (b), the earned income amount and the phaseout amount shall be determined as follows:", by rfl⟩
def clause2773 : Clause snapshot :=
  ⟨(33, 6), "RTC17052.20262362", 48, "(2) For each taxable year beginning on or after January 1, 2018, and before January 1, 2019, if the amount of credit computed pursuant to\n\t\t\t\t\t\tsubdivisions (a) and (b) is less than or equal to one hundred three dollars ($103) multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with no qualifying children, or ",
   .amount "less than or equal to" 258, " multiplied by the ratio of the earned income tax credit adjustment\n\t\t\t\t\t\tfactor for that taxable year divided by 0.85 for an eligible individual with one or more qualifying children, then in lieu of the table prescribed in subparagraph (A) of paragraph (2) of subdivision (b), the earned income amount and the phaseout amount shall be determined as follows:", by rfl⟩
def clause2774 : Clause snapshot :=
  ⟨(33, 6), "RTC17052.20262362", 50, "(o) (1) For each taxable year beginning on or after January 1, 2019, if the amount of credit computed pursuant to subdivisions (a) and (b) is ",
   .amount "less than or equal to" 200, " multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with no qualifying children, or less than or equal to five hundred five dollars ($505) multiplied by the ratio of\n\t\t\t\t\t\tthe earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with one or more qualifying children, and the earned income amount is greater than or equal to the corresponding amount in the table set forth in paragraph (2) below, then in lieu of the table prescribed in paragraph (1) of subdivision (b), the credit percentage and the phaseout percentage shall be determined as follows:", by rfl⟩
def clause2775 : Clause snapshot :=
  ⟨(33, 6), "RTC17052.20262362", 50, "(o) (1) For each taxable year beginning on or after January 1, 2019, if the amount of credit computed pursuant to subdivisions (a) and (b) is less than or equal to two hundred dollars ($200) multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with no qualifying children, or ",
   .amount "less than or equal to" 505, " multiplied by the ratio of\n\t\t\t\t\t\tthe earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with one or more qualifying children, and the earned income amount is greater than or equal to the corresponding amount in the table set forth in paragraph (2) below, then in lieu of the table prescribed in paragraph (1) of subdivision (b), the credit percentage and the phaseout percentage shall be determined as follows:", by rfl⟩
def clause2776 : Clause snapshot :=
  ⟨(33, 6), "RTC17052.20262362", 52, "(2) For each taxable year beginning on or after January 1, 2019, if the amount of credit computed pursuant to subdivisions (a) and (b) is ",
   .amount "less than or equal to" 200, " multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with no qualifying children, or less\n\t\t\t\t\t\tthan or equal to five hundred five dollars ($505) multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with one or more qualifying children, then in lieu of the table prescribed in subparagraph (A) of paragraph (2) of subdivision (b), the earned income amount and the phaseout amount shall be determined as follows:", by rfl⟩
def clause2777 : Clause snapshot :=
  ⟨(33, 6), "RTC17052.20262362", 52, "(2) For each taxable year beginning on or after January 1, 2019, if the amount of credit computed pursuant to subdivisions (a) and (b) is less than or equal to two hundred dollars ($200) multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with no qualifying children, or less\n\t\t\t\t\t\tthan or ",
   .amount "equal to" 505, " multiplied by the ratio of the earned income tax credit adjustment factor for that taxable year divided by 0.85 for an eligible individual with one or more qualifying children, then in lieu of the table prescribed in subparagraph (A) of paragraph (2) of subdivision (b), the earned income amount and the phaseout amount shall be determined as follows:", by rfl⟩
def clause2778 : Clause snapshot :=
  ⟨(33, 7), "RTC17052.25.19983229", 0, "(a) For each taxable year beginning on or after January 1, 1994, there shall be allowed as a credit against the “net tax,” as defined in Section 17039, an amount equal to 50 percent of the costs paid or incurred by a taxpayer for the adoption of any minor child who is a citizen or legal resident of the United States and was in the custody of a public agency of either this state or a political subdivision of this state. The credit shall ",
   .amount "not exceed" 2500, " per minor child.", by rfl⟩
def clause2779 : Clause snapshot :=
  ⟨(33, 11), "RTC17053.40.20262589", 0, "(a) For taxable years beginning on or after January 1, 2026, and before January 1, 2036, there shall be allowed to qualified taxpayer, a credit against the “net tax,” as defined in Section 17039, in an amount equal to 20 percent of the qualified expenditures paid or incurred by the qualified taxpayer during the taxable year, ",
   .amount "not to exceed" 20000000, " per qualified taxpayer per taxable year.", by rfl⟩
def clause2780 : Clause snapshot :=
  ⟨(33, 12), "RTC17053.42.199695411", 1, "(b) The credit amount allowed under this section shall be 50 percent of so much of the eligible access expenditures for the taxable year as do ",
   .amount "not exceed" 250, ".", by rfl⟩
def clause2781 : Clause snapshot :=
  ⟨(33, 13), "RTC17053.5.20252265", 1, "(A) For spouses filing joint returns, heads of household, and surviving spouses, as defined in Section 17046, if adjusted gross income is ",
   .amount "or less" 50000, ", the credit shall be equal to:", by rfl⟩
def clause2782 : Clause snapshot :=
  ⟨(33, 13), "RTC17053.5.20252265", 6, "(B) For other individuals, if adjusted gross income is ",
   .amount "or less" 25000, ", the credit shall be equal to:", by rfl⟩
def clause2783 : Clause snapshot :=
  ⟨(33, 15), "RTC17053.64.20225614", 17, "(c) The total aggregate amount of the credit that may be allocated by credit reservations to all qualified taxpayers pursuant to this section and Section 23664 shall ",
   .amount "not exceed" 20000000, " for all taxable years, cumulatively.", by rfl⟩
def clause2784 : Clause snapshot :=
  ⟨(33, 16), "RTC17053.7.1989135213.5", 5, "(b) The credit under this section shall not apply to wages paid ",
   .amount "in excess of" 3000, " during a taxable year by a taxpayer to the same individual. With respect to each qualified employee, the aggregate credit under this\n\t\t\t\t\t section shall not exceed six hundred dollars ($600).", by rfl⟩
def clause2785 : Clause snapshot :=
  ⟨(33, 16), "RTC17053.7.1989135213.5", 5, "(b) The credit under this section shall not apply to wages paid in excess of three thousand dollars ($3,000) during a taxable year by a taxpayer to the same individual. With respect to each qualified employee, the aggregate credit under this\n\t\t\t\t\t section shall ",
   .amount "not exceed" 600, ".", by rfl⟩
def clause2786 : Clause snapshot :=
  ⟨(33, 18), "RTC17053.73.2023553", 60, "(ii) (I) In the case of a qualified full-time employee employed in a designated pilot area, that portion of wages paid or incurred by the qualified taxpayer during the taxable year to each qualified full-time employee that ",
   .amount "exceeds" 10, " per hour or an equivalent amount for salaried employees, but does not exceed 350 percent of minimum wage. For qualified full-time employees described in the preceding sentence, clause (ii) of subparagraph (A) of\n\t\t\t\t  paragraph (13) is modified by substituting “ten dollars ($10) per hour or an equivalent amount for salaried employees” for “150 percent of the minimum wage.”", by rfl⟩
def clause2787 : Clause snapshot :=
  ⟨(33, 18), "RTC17053.73.2023553", 72, "(18) (A) “Small business” means a trade or business that has aggregate gross receipts, less returns and allowances reportable to this state, of ",
   .amount "less than" 2000000, " during the previous taxable year.", by rfl⟩
def clause2788 : Clause snapshot :=
  ⟨(33, 19), "RTC17053.75.20227373", 2, "(2) The amount equal to dues paid in that taxable year by the qualified taxpayer, not to exceed an amount set pursuant to subdivision (b) of ",
   .amount "up to" 100, ", recomputed annually beginning January 1, 2025, in the same manner as the recomputation of income tax brackets under subdivision\n\t\t\t\t\t\t(h) of Section 17041.", by rfl⟩
def clause2789 : Clause snapshot :=
  ⟨(33, 19), "RTC17053.75.20227373", 4, "(2) It is the intent of the Legislature that the workers’ tax credit adjustment factor and the maximum dollar amount allowed pursuant to paragraph (2) of subdivision (a) shall be set in a manner to limit the annual revenue loss resulting from this section to ",
   .amount "no more than" 400000000, ".", by rfl⟩
def clause2790 : Clause snapshot :=
  ⟨(33, 20), "RTC17053.80.2023131208", 0, "(a) (1) For each taxable year beginning on or after January 1, 2022, and before January 1, 2027, there shall be allowed to a qualified taxpayer that employs an eligible individual a credit against the “net tax,” as defined in Section 17039, an amount as determined pursuant to paragraph (2), ",
   .amount "not to exceed" 30000, " per taxpayer per taxable year.", by rfl⟩
def clause2791 : Clause snapshot :=
  ⟨(33, 21), "RTC17053.82.20225615", 0, "(a) For each taxable year beginning on or after January 1, 2023, and before January 1, 2028, there shall be allowed a credit against the “net tax,” as defined in Section 17039, to a qualified taxpayer in an amount ",
   .amount "equal to" 10000, ".", by rfl⟩
def clause2792 : Clause snapshot :=
  ⟨(33, 22), "RTC17053.85.20128412", 120, "(3) Notwithstanding the foregoing, the California Film Commission shall set aside ",
   .amount "up to" 10000000, " of tax credits each fiscal year for independent films allocated in accordance with rules and regulations developed pursuant to subdivision (e).", by rfl⟩
def clause2793 : Clause snapshot :=
  ⟨(33, 23), "RTC17053.87.20232784", 1, "(b) (1) The aggregate amount of credit that may be allocated and certified pursuant to this section, Section 12207, and Section 23687 shall be an amount ",
   .amount "equal to" 500000000, ".", by rfl⟩
def clause2794 : Clause snapshot :=
  ⟨(34, 1), "RTC17053.91.20265151", 8, "(3) (A) The credit shall be allowed for qualified rehabilitation expenditures for a qualified residence determined by the California Tax Credit Allocation Committee and the State Office of Historic Preservation to\n\t\t\t\t\t\trehabilitate the historic character and improve the integrity of the residence in the year of completion in the percentages specified in paragraphs (1) and (2), as applicable, except that the credit shall only be allowed in an amount equal to or ",
   .amount "more than" 5000, " but not exceeding twenty-five thousand dollars ($25,000). A taxpayer shall only be allowed a credit pursuant to this paragraph once every 10 taxable years.", by rfl⟩
def clause2795 : Clause snapshot :=
  ⟨(34, 1), "RTC17053.91.20265151", 8, "(3) (A) The credit shall be allowed for qualified rehabilitation expenditures for a qualified residence determined by the California Tax Credit Allocation Committee and the State Office of Historic Preservation to\n\t\t\t\t\t\trehabilitate the historic character and improve the integrity of the residence in the year of completion in the percentages specified in paragraphs (1) and (2), as applicable, except that the credit shall only be allowed in an amount equal to or more than five thousand dollars ($5,000) but ",
   .amount "not exceeding" 25000, ". A taxpayer shall only be allowed a credit pursuant to this paragraph once every 10 taxable years.", by rfl⟩
def clause2796 : Clause snapshot :=
  ⟨(34, 1), "RTC17053.91.20265151", 12, "(2) “Qualified residence” has the same meaning as that term is defined in Section 163(h)(4) of the Internal Revenue Code, that will be owned and occupied by an individual taxpayer who has a modified adjusted gross income, as defined by Section 86(b)(2) of the Internal Revenue Code, of ",
   .amount "or less" 200000, ", as the taxpayer’s principal residence or what will be the taxpayer’s principal residence within two years after the rehabilitation of the residence.", by rfl⟩
def clause2797 : Clause snapshot :=
  ⟨(34, 1), "RTC17053.91.20265151", 36, "(B) A taxpayer shall be allocated a tax credit pursuant to the taxpayer’s tax credit allocation upon receipt by the California Tax Credit Allocation Committee of a cost certification for the qualified rehabilitation expenditures. For\n\t\t\t\t\t\tprojects with qualified rehabilitation expenditures ",
   .amount "in excess of" 250000, ", the cost certification shall be issued by a licensed certified public accountant.", by rfl⟩
def clause2798 : Clause snapshot :=
  ⟨(34, 1), "RTC17053.91.20265151", 45, "(B) Eight million dollars ($8,000,000) of tax credits, in the aggregate, for\n\t\t\t\t\t\ttaxpayers with qualified rehabilitation expenditures of ",
   .amount "less than" 1000000, " for any other certified historic building that is not a qualified residence. After providing for the reallocation pursuant to subparagraph (C), to the extent that this amount is not fully allocated in any calendar year, the unused portion shall become available in subsequent calendar years for allocation to other taxpayers, except those taxpayers subject to subparagraph (A).", by rfl⟩
def clause2799 : Clause snapshot :=
  ⟨(34, 1), "RTC17053.91.20265151", 46, "(C) Beginning July 1, 2025, any unused allocation set aside in subparagraphs (A) and (B) for the 2025 calendar year shall be made available within 90 days to taxpayers with qualified rehabilitation expenditures of ",
   .amount "or more" 1000000, " that submitted applications in that same calendar year and did not receive any allocation, are eligible to receive an\n\t\t\t\t\t\tallocation, and would have been the next affordable housing project application to receive an award.", by rfl⟩
def g2600 := [clause2600, clause2601, clause2602, clause2603, clause2604, clause2605, clause2606, clause2607, clause2608, clause2609, clause2610, clause2611, clause2612, clause2613, clause2614, clause2615, clause2616, clause2617, clause2618, clause2619, clause2620, clause2621, clause2622, clause2623, clause2624, clause2625, clause2626, clause2627, clause2628, clause2629, clause2630, clause2631, clause2632, clause2633, clause2634, clause2635, clause2636, clause2637, clause2638, clause2639, clause2640, clause2641, clause2642, clause2643, clause2644, clause2645, clause2646, clause2647, clause2648, clause2649, clause2650, clause2651, clause2652, clause2653, clause2654, clause2655, clause2656, clause2657, clause2658, clause2659, clause2660, clause2661, clause2662, clause2663, clause2664, clause2665, clause2666, clause2667, clause2668, clause2669, clause2670, clause2671, clause2672, clause2673, clause2674, clause2675, clause2676, clause2677, clause2678, clause2679, clause2680, clause2681, clause2682, clause2683, clause2684, clause2685, clause2686, clause2687, clause2688, clause2689, clause2690, clause2691, clause2692, clause2693, clause2694, clause2695, clause2696, clause2697, clause2698, clause2699, clause2700, clause2701, clause2702, clause2703, clause2704, clause2705, clause2706, clause2707, clause2708, clause2709, clause2710, clause2711, clause2712, clause2713, clause2714, clause2715, clause2716, clause2717, clause2718, clause2719, clause2720, clause2721, clause2722, clause2723, clause2724, clause2725, clause2726, clause2727, clause2728, clause2729, clause2730, clause2731, clause2732, clause2733, clause2734, clause2735, clause2736, clause2737, clause2738, clause2739, clause2740, clause2741, clause2742, clause2743, clause2744, clause2745, clause2746, clause2747, clause2748, clause2749, clause2750, clause2751, clause2752, clause2753, clause2754, clause2755, clause2756, clause2757, clause2758, clause2759, clause2760, clause2761, clause2762, clause2763, clause2764, clause2765, clause2766, clause2767, clause2768, clause2769, clause2770, clause2771, clause2772, clause2773, clause2774, clause2775, clause2776, clause2777, clause2778, clause2779, clause2780, clause2781, clause2782, clause2783, clause2784, clause2785, clause2786, clause2787, clause2788, clause2789, clause2790, clause2791, clause2792, clause2793, clause2794, clause2795, clause2796, clause2797, clause2798, clause2799]
end California.Statute
