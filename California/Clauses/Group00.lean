import California.Snapshot
import California.Reading

namespace California.Statute
open Code
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def clause0 : Clause snapshot :=
  ⟨(0, 5), "RTC100.11.20067913", 17, "(2) ",
   .meaning "The amount of assessed value received in the prior fiscal year adjusted for changes in track mileage" .means "the prior year’s amount of assessed value in each county after it has been adjusted upward or downward in direct proportion to the change in the amount of track mileage on unitary property in the current year over the prior year", "", by rfl⟩
def clause1 : Clause snapshot :=
  ⟨(0, 5), "RTC100.11.20067913", 18, "(3) ",
   .meaning "Track mileage" .means "the number of total miles of track in a county", "", by rfl⟩
def clause2 : Clause snapshot :=
  ⟨(0, 7), "RTC100.20117101", 16, "(1) ",
   .meaning "The county’s total ad valorem tax levies for the secured roll" .means "all ad valorem tax levies for the county’s secured roll, including the general tax levy, levies for debt service (including land only and land and improvement rates), and levies for redevelopment agencies", "", by rfl⟩
def clause3 : Clause snapshot :=
  ⟨(0, 7), "RTC100.20117101", 17, "(2) ",
   .meaning "The county’s total ad valorem secured roll" .means "the county’s local roll, after all exemptions except the homeowner’s exemption, and the county’s utility roll", "", by rfl⟩
def clause4 : Clause snapshot :=
  ⟨(0, 7), "RTC100.20117101", 18, "(3) ",
   .meaning "Taxing jurisdiction" .includes "a redevelopment agency", "", by rfl⟩
def clause5 : Clause snapshot :=
  ⟨(1, 1), "RTC103.1939154", 0, "",
   .meaning "Property" .includes "all matters and things, real, personal, and mixed, capable of private ownership", "", by rfl⟩
def clause6 : Clause snapshot :=
  ⟨(1, 5), "RTC106.2020585", 0, "(a) ",
   .meaning "Personal property" .includes "all property except real estate", "", by rfl⟩
def clause7 : Clause snapshot :=
  ⟨(1, 9), "RTC107.19961712", 3, "(2) ",
   .meaning "Durable" .means "for a determinable period with a reasonable certainty that the use, possession, or claim with respect to the property or improvements will continue for that period", "", by rfl⟩
def clause8 : Clause snapshot :=
  ⟨(1, 13), "RTC107.6.1996108714", 5, "(1) ",
   .meaning "Possessory interest" .means "any interest described in Section 107", "", by rfl⟩
def clause9 : Clause snapshot :=
  ⟨(1, 13), "RTC107.6.1996108714", 7, "(3) ",
   .meaning "State" .means "the state and any state agency as defined in Section 11000 of the Government Code and Section 89000 of the Education Code", "", by rfl⟩
def clause10 : Clause snapshot :=
  ⟨(1, 18), "RTC10702.194140", 0, "",
   .meaning "Vehicle" .means "every vehicle subject to registration under the Vehicle Code", "", by rfl⟩
def clause11 : Clause snapshot :=
  ⟨(1, 19), "RTC10703.194140", 0, "",
   .meaning "Department" .means "the Department of Motor Vehicles", "", by rfl⟩
def clause12 : Clause snapshot :=
  ⟨(1, 20), "RTC10704.19711437", 0, "",
   .meaning "Horseless carriage" .means "any vehicle within the provisions of Section 5004 of the Vehicle Code", "", by rfl⟩
def clause13 : Clause snapshot :=
  ⟨(3, 4), "RTC10783.2.20223825", 4, "(c) ",
   .window "This section" .ends ⟨2027, 1, 1⟩, "", by rfl⟩
def clause14 : Clause snapshot :=
  ⟨(3, 5), "RTC10783.2.2023131206", 5, "(c) ",
   .window "This section" .startsOn ⟨2027, 1, 1⟩, "", by rfl⟩
def clause15 : Clause snapshot :=
  ⟨(3, 7), "RTC10783.20223824", 7, "(d) ",
   .window "This section" .startsOn ⟨2027, 1, 1⟩, "", by rfl⟩
def clause16 : Clause snapshot :=
  ⟨(3, 14), "RTC108.1974311", 0, "",
   .meaning "State-assessed property" .means "all property required to be assessed by the board under Section 19 of Article XIII of the Constitution and which is subject to local taxation", "", by rfl⟩
def clause17 : Clause snapshot :=
  ⟨(4, 13), "RTC110.5.1978292", 0, "",
   .meaning "Full value" .means "fair market value, full cash value, or such other value standard as is prescribed by the Constitution or in this code under the authorization of the Constitution", "", by rfl⟩
def clause18 : Clause snapshot :=
  ⟨(5, 0), "RTC11005.3.201636623", 19, "(h) ",
   .window "This section" .starts ⟨1991, 7, 1⟩, "", by rfl⟩
def clause19 : Clause snapshot :=
  ⟨(5, 5), "RTC11050.20172011", 4, "(b) ",
   .meaning "Transportation improvement fee" .means "a supplemental charge added to the fee imposed pursuant to Chapter 2 (commencing with Section 10751)", "", by rfl⟩
def clause20 : Clause snapshot :=
  ⟨(6, 1), "RTC11161.20128382", 1, "(a) ",
   .meaning "Board of supervisors" .means "the board of supervisors of the city and county", "", by rfl⟩
def clause21 : Clause snapshot :=
  ⟨(6, 1), "RTC11161.20128382", 2, "(b) ",
   .meaning "City and county" .means "the City and County of San Francisco", "", by rfl⟩
def clause22 : Clause snapshot :=
  ⟨(6, 1), "RTC11161.20128382", 3, "(c) ",
   .meaning "Department" .means "the Department of Motor Vehicles", "", by rfl⟩
def clause23 : Clause snapshot :=
  ⟨(6, 1), "RTC11161.20128382", 5, "(e) ",
   .meaning "Person" .includes "an individual, a firm, a corporation, a limited liability company, a partnership, or any other legal entity", "", by rfl⟩
def clause24 : Clause snapshot :=
  ⟨(6, 1), "RTC11161.20128382", 6, "(f) ",
   .meaning "Resident of the city and county" .means "a person whose address, as reflected in department registration records, is in the city and county, but does not include a person that establishes to the satisfaction of the department that the person’s place of residence is elsewhere", "", by rfl⟩
def clause25 : Clause snapshot :=
  ⟨(6, 1), "RTC11161.20128382", 7, "(g) ",
   .meaning "Voter-approved local assessment" .means "a supplemental charge added to the fee imposed pursuant to Part 5 (commencing with Section 10701)", "", by rfl⟩
def clause26 : Clause snapshot :=
  ⟨(6, 12), "RTC11204.1994120050", 0, "",
   .meaning "Person" .includes "any individual, firm, partnership, joint venture, limited liability company, association, corporation, estate, trust, business trust, receiver, syndicate, or any other group or combination acting as a unit", "", by rfl⟩
def clause27 : Clause snapshot :=
  ⟨(6, 14), "RTC11206.19952202", 0, "",
   .meaning "Class of private railroad cars" .means "the Association of American Railroad’s, or successor organization’s, one letter alpha component of its car type codes as contained in that organization’s Exhibit D of the UMLER specification manual or successor exhibit", "", by rfl⟩
def clause28 : Clause snapshot :=
  ⟨(7, 15), "RTC11340.1981113212", 0, "",
   .procedure .writing "Every petition for reassessment filed under Section 11338 or Section 11339 shall be in writing and shall state the specific grounds upon which the petition is founded.", " The petition shall include a statement of the petitioner’s opinion of value of the private railroad cars assessed.", by rfl⟩
def clause29 : Clause snapshot :=
  ⟨(9, 19), "RTC1152.20193333", 6, "(f) ",
   .window "This section" .startsOn ⟨2020, 1, 1⟩, "", by rfl⟩
def clause30 : Clause snapshot :=
  ⟨(10, 7), "RTC11551.201135120", 0, "If the board determines that any amount, penalty, or interest has been paid more than once or has been erroneously or illegally collected or computed, the board shall set forth that fact in the records of the board and shall certify the amount collected in excess of the amount legally due and the person from whom it was collected or by whom paid. The excess amount collected or paid shall be credited by the board on any\n\t\t\t\t\t\tamounts then due and payable from the person from whom the excess amount was collected or by whom it was paid under this part, and the balance shall be refunded to the person, or his or her successors, administrators, or executors. ",
   .procedure .publicBefore "Any proposed determination by the board pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days prior to the effective date of that determination.", "", by rfl⟩
def clause31 : Clause snapshot :=
  ⟨(10, 9), "RTC11553.5.2000105221", 2, "(2) ",
   .procedure .activeAgent "A person shall not be treated as financially disabled during any period that the person’s spouse or any other person is authorized to act on behalf of the person in financial matters.", "", by rfl⟩
def clause32 : Clause snapshot :=
  ⟨(10, 10), "RTC11554.194141", 0, "",
   .procedure .writing "The claim shall be in writing and shall state the specific grounds upon which it is founded.", "", by rfl⟩
def clause33 : Clause snapshot :=
  ⟨(10, 15), "RTC11572.1957808", 0, "",
   .procedure .claimRequired "No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally assessed or collected unless a claim for refund or credit has been duly filed.", "", by rfl⟩
def clause34 : Clause snapshot :=
  ⟨(10, 17), "RTC11574.1957808", 0, "",
   .procedure .noAction "If the board fails to mail notice of action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the board, consider the claim disallowed and bring an action against the board on the grounds set forth in the claim for the recovery of the whole or any part of the amount claimed as an overpayment.", "", by rfl⟩
def clause35 : Clause snapshot :=
  ⟨(10, 18), "RTC11574.5.1957808", 0, "",
   .procedure .waiver "Failure to bring suit or action within the time specified in this article constitutes a waiver of all demands against the State on account of any alleged overpayments.", "", by rfl⟩
def clause36 : Clause snapshot :=
  ⟨(11, 0), "RTC116.1939154", 0, "",
   .meaning "Map" .includes "plat", "", by rfl⟩
def clause37 : Clause snapshot :=
  ⟨(11, 1), "RTC1160.20071804", 3, "(2) ",
   .meaning "Fleet" .means "all aircraft operated by a manager of a fractional ownership program", "", by rfl⟩
def clause38 : Clause snapshot :=
  ⟨(11, 1), "RTC1160.20071804", 4, "(3) ",
   .meaning "Fleet type" .means "aircraft classified by make, model, and series operated by a manager of a fractional ownership program", "", by rfl⟩
def clause39 : Clause snapshot :=
  ⟨(11, 1), "RTC1160.20071804", 6, "(5) ",
   .meaning "Landing" .means "physical contact involving the embarking or disembarking of crew, passengers, or freight, and that physical contact did not arise unintentionally as the result of an emergency", "", by rfl⟩
def clause40 : Clause snapshot :=
  ⟨(11, 11), "RTC11657.2000105221.7", 8, "(d) ",
   .procedure .awardBefore "Any proposed award by the board pursuant to this section shall be available as a public record for at least 10 days prior to the effective date of the award.", "", by rfl⟩
def clause41 : Clause snapshot :=
  ⟨(11, 15), "RTC118.1939154", 0, "",
   .meaning "Assessment year" .means "the period beginning with a lien date and ending immediately prior to the succeeding lien date for taxes levied by the same agency", "", by rfl⟩
def clause42 : Clause snapshot :=
  ⟨(11, 16), "RTC119.1939154", 0, "",
   .meaning "County board" .means "the county board of supervisors when sitting as the county board of equalization", "", by rfl⟩
def clause43 : Clause snapshot :=
  ⟨(11, 19), "RTC11903.196817", 0, "",
   .meaning "Recorder" .means "the recorder of a county", "", by rfl⟩
def clause44 : Clause snapshot :=
  ⟨(12, 10), "RTC11930.5.20265842", 2, "(c) ",
   .window "This section" .ends ⟨2031, 1, 1⟩, "", by rfl⟩
def clause45 : Clause snapshot :=
  ⟨(12, 21), "RTC12004.1941113", 0, "",
   .meaning "Marine insurer" .means "an insurer transacting ocean marine insurance", "", by rfl⟩
def clause46 : Clause snapshot :=
  ⟨(12, 22), "RTC12005.1974311", 0, "",
   .meaning "Taxes" .means "the taxes assessed and levied, or which may be assessed and levied, under the provisions of Section 28 of Article XIII of the State Constitution and of this part", "", by rfl⟩
def clause47 : Clause snapshot :=
  ⟨(12, 23), "RTC12006.1961740", 0, "",
   .meaning "Board" .means "the State Board of Equalization", "", by rfl⟩
def clause48 : Clause snapshot :=
  ⟨(13, 0), "RTC12007.1961740", 0, "",
   .meaning "Commissioner" .means "the State Insurance Commissioner", "", by rfl⟩
def clause49 : Clause snapshot :=
  ⟨(13, 1), "RTC12008.1961740", 0, "",
   .meaning "Controller" .means "the State Controller", "", by rfl⟩
def clause50 : Clause snapshot :=
  ⟨(13, 2), "RTC12009.2013332", 1, "(b) ",
   .window "This section" .startsOn ⟨2012, 7, 1⟩, "", by rfl⟩
def clause51 : Clause snapshot :=
  ⟨(13, 4), "RTC12072.1941113", 0, "",
   .meaning "Current calendar year" .means "the calendar year for which underwriting profit is computed pursuant to Section 12073", "", by rfl⟩
def clause52 : Clause snapshot :=
  ⟨(13, 7), "RTC12075.1941113", 0, "",
   .meaning "Losses incurred" .means "gross losses incurred during the current calendar year under ocean marine contracts written within the United States, less reinsurance claims collected or collectible and salvages or recoveries collectible from any source applicable to the losses", "", by rfl⟩
def clause53 : Clause snapshot :=
  ⟨(13, 8), "RTC12076.1941113", 0, "",
   .meaning "Expenses incurred" .includes "specific and general expenses incurred in the current calendar year on ocean marine contracts written within the United States", "", by rfl⟩
def clause54 : Clause snapshot :=
  ⟨(13, 9), "RTC12077.1941113", 0, "",
   .meaning "Specific expenses" .means "expenses incurred directly and specifically in connection with earned ocean marine premiums, including all commissions, agency expenses, taxes, licenses, fees, and loss-adjustment expenses, less recoveries or reimbursements on account of or in connection with the commissions or other expenses collected or collectible because of reinsurance or from any other source", "", by rfl⟩
def clause55 : Clause snapshot :=
  ⟨(13, 10), "RTC12078.1941113", 0, "",
   .meaning "General expenses" .means "the portion of expenses not chargeable specifically to a particular class of insurance which is allocated to earned ocean marine premiums, consisting of that proportion of general or overhead expenses, including salaries of officers and employees, printing and stationery, and taxes of this State and of the United States, which the net premiums of ocean marine insurance written by the insurer bear to the total net premiums from all classes of insurance written by it during the current calendar year", "", by rfl⟩
def clause56 : Clause snapshot :=
  ⟨(13, 19), "RTC122.1939154", 0, "",
   .meaning "Revenue district" .includes "every city and district for which the county officers assess property and collect taxes or assessments", "", by rfl⟩
def clause57 : Clause snapshot :=
  ⟨(13, 20), "RTC12201.2013335", 1, "(b) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause58 : Clause snapshot :=
  ⟨(14, 0), "RTC12204.2013338", 6, "(b) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause59 : Clause snapshot :=
  ⟨(14, 2), "RTC12206.20269312", 22, "(vii) The changes made to this subparagraph by the act adding this clause shall apply for ",
   .period ⟨true, true, .since, ⟨2023, 1, 1⟩, none⟩, ".", by rfl⟩
def clause60 : Clause snapshot :=
  ⟨(14, 3), "RTC12206.20269312.5", 22, "(vii) The changes made to this subparagraph by the act adding this clause shall apply for ",
   .period ⟨true, true, .since, ⟨2023, 1, 1⟩, none⟩, ".", by rfl⟩
def clause61 : Clause snapshot :=
  ⟨(14, 4), "RTC12207.20229762", 0, "(a) For the ",
   .period ⟨true, true, .since, ⟨2017, 1, 1⟩, (some (", and ", ⟨2028, 1, 1⟩))⟩, ", there shall be allowed as a credit against the “tax,” as described in Section 12202 or 12231, an amount equal to 50 percent of the amount contributed by the taxpayer for the taxable year to the College Access Tax Credit Fund, as allocated and certified by the California Educational Facilities Authority.", by rfl⟩
def clause62 : Clause snapshot :=
  ⟨(14, 4), "RTC12207.20229762", 10, "(e) ",
   .window "This section" .ends ⟨2028, 12, 1⟩, "", by rfl⟩
def clause63 : Clause snapshot :=
  ⟨(14, 15), "RTC12251.20143627", 1, "(b) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause64 : Clause snapshot :=
  ⟨(14, 16), "RTC12253.20133316", 1, "(b) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause65 : Clause snapshot :=
  ⟨(14, 17), "RTC12254.20163201", 5, "(d) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause66 : Clause snapshot :=
  ⟨(14, 20), "RTC12257.20133322", 1, "(b) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause67 : Clause snapshot :=
  ⟨(14, 23), "RTC12260.20143628", 1, "(b) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause68 : Clause snapshot :=
  ⟨(15, 5), "RTC12301.20133331", 1, "(b) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause69 : Clause snapshot :=
  ⟨(15, 6), "RTC12302.20133334", 5, "(b) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause70 : Clause snapshot :=
  ⟨(15, 7), "RTC12303.20133337", 1, "(b) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause71 : Clause snapshot :=
  ⟨(15, 8), "RTC12304.20133340", 1, "(b) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause72 : Clause snapshot :=
  ⟨(15, 11), "RTC12307.20133346", 1, "(b) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause73 : Clause snapshot :=
  ⟨(15, 14), "RTC12412.20133349", 1, "(b) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause74 : Clause snapshot :=
  ⟨(15, 15), "RTC12413.20133352", 1, "(b) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause75 : Clause snapshot :=
  ⟨(15, 18), "RTC12422.20133358", 2, "(c) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause76 : Clause snapshot :=
  ⟨(15, 19), "RTC12423.20133361", 1, "(b) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause77 : Clause snapshot :=
  ⟨(15, 23), "RTC12427.20133364", 1, "(b) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause78 : Clause snapshot :=
  ⟨(16, 0), "RTC12428.20133367", 2, "(b) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause79 : Clause snapshot :=
  ⟨(16, 1), "RTC12429.20133370", 1, "(b) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause80 : Clause snapshot :=
  ⟨(16, 3), "RTC12431.20133373", 0, "(a) ",
   .procedure .finality "The order or decision of the board upon a petition for redetermination of a deficiency assessment becomes final 30 days after service on the insurer or surplus line broker of a notice thereof, and any resulting deficiency assessment is due and payable at the time the order or decision becomes final.", "", by rfl⟩
def clause81 : Clause snapshot :=
  ⟨(16, 5), "RTC12433.20133376", 1, "(b) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause82 : Clause snapshot :=
  ⟨(16, 6), "RTC12434.20133379", 1, "(b) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause83 : Clause snapshot :=
  ⟨(16, 10), "RTC12493.20133385", 1, "(b) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause84 : Clause snapshot :=
  ⟨(16, 13), "RTC125.1939154", 0, "",
   .meaning "Current roll" .means "the roll containing the property on which current taxes are a lien", "", by rfl⟩
def clause85 : Clause snapshot :=
  ⟨(16, 21), "RTC12601.20133391", 1, "(b) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause86 : Clause snapshot :=
  ⟨(16, 22), "RTC12602.20133394", 1, "(b) Payment shall be deemed complete on the date the electronic funds transfer is initiated, if settlement to the state’s demand account occurs on or before the banking day following the date the transfer is initiated. ",
   .procedure .lateSettlement "If settlement to the state’s demand account does not occur on or before the banking day following the date the transfer is initiated, payment shall be deemed to occur on the date settlement occurs.", "", by rfl⟩
def clause87 : Clause snapshot :=
  ⟨(16, 22), "RTC12602.20133394", 5, "(d) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause88 : Clause snapshot :=
  ⟨(16, 23), "RTC12631.20133397", 1, "(b) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause89 : Clause snapshot :=
  ⟨(17, 0), "RTC12631.5.202143219", 5, "(c) ",
   .procedure .businessDay "For purposes of this section, “business day” means any day other than a Saturday, Sunday, or any day designated as a state holiday.", "", by rfl⟩
def clause90 : Clause snapshot :=
  ⟨(17, 1), "RTC12632.201333100", 1, "(b) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause91 : Clause snapshot :=
  ⟨(17, 6), "RTC12636.5.201333106", 4, "(b) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause92 : Clause snapshot :=
  ⟨(17, 11), "RTC12679.201333109", 1, "(b) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause93 : Clause snapshot :=
  ⟨(17, 13), "RTC12681.201333112", 6, "(b) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause94 : Clause snapshot :=
  ⟨(17, 16), "RTC128.1939154", 0, "",
   .meaning "Assessor" .means "the assessing officer of a county, by whatever title he may be known", "", by rfl⟩
def clause95 : Clause snapshot :=
  ⟨(17, 17), "RTC12801.201333115", 1, "(b) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause96 : Clause snapshot :=
  ⟨(18, 0), "RTC12951.202449932", 0, "(a) If any amount has been illegally assessed, the board shall set forth that fact in its records, certify the amount determined to be assessed in excess of the amount legally assessed and the insurer or surplus line broker against which the assessment was made, and authorize the cancellation of the amount upon the records of the Controller and the board. The board shall mail a notice to the insurer or surplus line broker of any cancellation authorized. ",
   .procedure .publicAfter "Any determination by the board pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination.", "", by rfl⟩
def clause97 : Clause snapshot :=
  ⟨(18, 2), "RTC12977.202449933", 3, "(d) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause98 : Clause snapshot :=
  ⟨(18, 4), "RTC12979.1961740", 0, "",
   .procedure .writing "Every claim for refund or credit shall be in writing and shall state the specific grounds upon which it is founded.", "", by rfl⟩
def clause99 : Clause snapshot :=
  ⟨(18, 5), "RTC12980.1961740", 0, "",
   .procedure .waiver "Failure to file a claim for refund or credit within the time prescribed in this article constitutes a waiver of any demand against the State on account of overpayment.", "", by rfl⟩
def clause100 : Clause snapshot :=
  ⟨(18, 9), "RTC12983.201333124", 4, "(c) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause101 : Clause snapshot :=
  ⟨(18, 11), "RTC12984.201333127", 2, "(c) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause102 : Clause snapshot :=
  ⟨(18, 13), "RTC130.1975224", 0, "(a) ",
   .meaning "Vessel" .includes "every description of watercraft used or capable of being used as a means of transportation on water, but does not include aircraft", "", by rfl⟩
def clause103 : Clause snapshot :=
  ⟨(18, 13), "RTC130.1975224", 2, "(c) ",
   .meaning "Vessel of the United States" .means "a documented vessel, that is, a vessel registered, enrolled and licensed, or licensed under the laws of the United States, except documented yachts of the United States", "", by rfl⟩
def clause104 : Clause snapshot :=
  ⟨(18, 13), "RTC130.1975224", 3, "(d) ",
   .meaning "Port of documentation" .means "the home port of a vessel as shown in the marine document in force and issued to the owner of such vessel by the Bureau of Customs of the United States or any federal agency successor thereto", "", by rfl⟩
def clause105 : Clause snapshot :=
  ⟨(18, 13), "RTC130.1975224", 4, "(e) ",
   .meaning "Marine document" .includes "registry, enrollment and license, and license", "", by rfl⟩
def clause106 : Clause snapshot :=
  ⟨(18, 13), "RTC130.1975224", 5, "(f) ",
   .meaning "In this state" .means "within the exterior limits of the State of California, and includes all territory within these limits owned by, or ceded to, the United States of America", "", by rfl⟩
def clause107 : Clause snapshot :=
  ⟨(18, 13), "RTC130.1975224", 7, "(h) ",
   .meaning "Oceanographic research vessel" .means "a vessel which the secretary of the department in which the United States Coast Guard is operating, or his successor, finds is an oceanographic research vessel under the laws of the United States", "", by rfl⟩
def clause108 : Clause snapshot :=
  ⟨(18, 15), "RTC13102.1961740", 0, "",
   .procedure .claimRequired "No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally assessed or collected unless a claim for refund or credit has been duly filed in accordance with Article 2 of Chapter 7 of this part.", "", by rfl⟩
def clause109 : Clause snapshot :=
  ⟨(18, 21), "RTC13108.201333130", 1, "(b) ",
   .window "This section" .startsOn ⟨2013, 7, 1⟩, "", by rfl⟩
def clause110 : Clause snapshot :=
  ⟨(19, 3), "RTC13203.19941010223.6", 1, "(a) ",
   .meaning "Person" .means "an individual, bank, corporation, partnership, limited liability company, society, association, organization, joint stock company, estate, or trust, or a receiver, trustee, assignee, referee or any other person acting in a fiduciary capacity, whether appointed by a court or otherwise, or any combination thereof", "", by rfl⟩
def clause111 : Clause snapshot :=
  ⟨(19, 3), "RTC13203.19941010223.6", 2, "(b) ",
   .meaning "Taxpayer" .means "any person subject to the tax imposed by this\n\t\t\t\t  part", "", by rfl⟩
def clause112 : Clause snapshot :=
  ⟨(19, 16), "RTC13403.1982153515", 0, "",
   .meaning "Personal representative" .means "the personal representative of the decedent or, if there is no personal representative appointed, qualified and acting within this state, any person who is in actual or constructive possession of any property included in the gross estate of the decedent", "", by rfl⟩
def clause113 : Clause snapshot :=
  ⟨(19, 17), "RTC13404.20003634", 0, "",
   .meaning "Transfer" .means "the inclusion of any property or other interest included in the gross estate of a decedent", "", by rfl⟩
def clause114 : Clause snapshot :=
  ⟨(19, 19), "RTC13406.1982153515", 0, "",
   .meaning "Transferee" .means "any person to whom a transfer is made, and includes any legatee, devisee, heir, next of kin, grantee, donee, vendee, assignee, successor, survivor, or beneficiary", "", by rfl⟩
def clause115 : Clause snapshot :=
  ⟨(20, 0), "RTC13411.1982153515", 0, "",
   .meaning "Federal credit" .means "the maximum amount of the credit for state death taxes allowed by Section 2011 of the United States Internal Revenue Code of 1954, as amended or renumbered in respect to a decedent’s taxable estate", "", by rfl⟩
def clause116 : Clause snapshot :=
  ⟨(23, 1), "RTC13830.1982153515", 1, "(a) ",
   .meaning "Executor" .means "an executor of the will or administrator of the estate of the decedent, but does not include an ancillary administrator nor an administrator with the will annexed if an executor named in the will has been appointed and has qualified in another state", "", by rfl⟩
def clause117 : Clause snapshot :=
  ⟨(23, 1), "RTC13830.1982153515", 2, "(b) ",
   .meaning "Taxing official" .means "the Controller of the State of California and the designated authority of a reciprocal state", "", by rfl⟩
def clause118 : Clause snapshot :=
  ⟨(23, 1), "RTC13830.1982153515", 4, "(d) ",
   .meaning "Interested person" .means "any person who may be entitled to receive, or who has received, any property or interest which may be required to be considered in computing the death tax of any state involved", "", by rfl⟩
def clause119 : Clause snapshot :=
  ⟨(23, 1), "RTC13830.1982153515", 6, "(f) ",
   .meaning "Board" .means "board of arbitration", "", by rfl⟩
def clause120 : Clause snapshot :=
  ⟨(23, 10), "RTC14.1939154", 0, "",
   .meaning "City" .includes "incorporated city, city and county, municipal corporation, municipality, town, and incorporated town", "", by rfl⟩
def clause121 : Clause snapshot :=
  ⟨(24, 9), "RTC15.1939154", 0, "",
   .meaning "County" .includes "city and county", "", by rfl⟩
def clause122 : Clause snapshot :=
  ⟨(26, 22), "RTC163.5.1957155", 2, "(b) ",
   .meaning "Controller" .means "the governing body of the taxing agency", "", by rfl⟩
def clause123 : Clause snapshot :=
  ⟨(26, 22), "RTC163.5.1957155", 3, "(c) ",
   .meaning "District attorney" .means "the attorney or legal counsel of the taxing agency", "", by rfl⟩
def clause124 : Clause snapshot :=
  ⟨(28, 3), "RTC16702.198711382", 0, "",
   .meaning "Generation-skipping transfer" .includes "every transfer subject to the tax imposed under Chapter 13 of Subtitle B of the Internal Revenue Code of 1986, as amended, where the original transferor is a resident of the State of California at the date of original transfer, or the property transferred is real or personal property in California", "", by rfl⟩
def clause125 : Clause snapshot :=
  ⟨(28, 4), "RTC16703.19771079", 0, "",
   .meaning "Original transferor" .means "any grantor, donor, trustor or testator who by grant, gift, trust or will makes a transfer of real or personal property that results in a federal generation skipping transfer tax under applicable provisions of the Internal Revenue Code", "", by rfl⟩
def clause126 : Clause snapshot :=
  ⟨(28, 5), "RTC16704.198711383", 0, "",
   .meaning "Federal generation-skipping transfer tax" .means "the tax imposed by Chapter 13 of Subtitle B of the Internal Revenue Code of 1986, as amended", "", by rfl⟩
def clause127 : Clause snapshot :=
  ⟨(30, 1), "RTC17.1957323", 0, "",
   .meaning "Oath" .includes "affirmation and written declarations signed under the penalties of perjury", "", by rfl⟩
def clause128 : Clause snapshot :=
  ⟨(30, 7), "RTC17004.19969522", 0, "",
   .meaning "Taxpayer" .includes "any individual, fiduciary, estate, or trust subject to any tax imposed by this part or any partnership", "", by rfl⟩
def clause129 : Clause snapshot :=
  ⟨(30, 8), "RTC17005.1955939", 0, "",
   .meaning "Individual" .means "a natural person", "", by rfl⟩
def clause130 : Clause snapshot :=
  ⟨(30, 9), "RTC17006.1955939", 0, "",
   .meaning "Fiduciary" .means "a guardian, trustee, executor, administrator, receiver, conservator, or any person, whether individual or corporate, acting in any fiduciary capacity for any person, estate or trust", "", by rfl⟩
def clause131 : Clause snapshot :=
  ⟨(30, 10), "RTC17007.1994120051", 0, "",
   .meaning "Person" .includes "individuals, fiduciaries, partnerships, limited liability companies, and corporations", "", by rfl⟩
def clause132 : Clause snapshot :=
  ⟨(30, 11), "RTC17008.1955939", 0, "",
   .meaning "Partnership" .includes "a syndicate, group, pool, joint venture, or other unincorporated organization, through or by means of which any business, financial operation, or venture is carried on, and which is not, within the meaning of this part, a trust or estate or a corporation", "", by rfl⟩
def clause133 : Clause snapshot :=
  ⟨(30, 11), "RTC17008.1955939", 1, "",
   .meaning "Partner" .includes "a member in such a syndicate, group, pool, joint venture, or organization", "", by rfl⟩
def clause134 : Clause snapshot :=
  ⟨(30, 12), "RTC17008.5.2010141", 0, "",
   .irc "7704" "certain publicly traded partnerships treated as corporations" .exceptOtherwise, "", by rfl⟩
def clause135 : Clause snapshot :=
  ⟨(30, 12), "RTC17008.5.2010141", 2, "(b) The\n\t\t\t\t\t amendment made to this section by Chapter 611 of the Statutes of 1997 shall apply to ",
   .period ⟨true, true, .since, ⟨1998, 1, 1⟩, none⟩, ".", by rfl⟩
def clause136 : Clause snapshot :=
  ⟨(30, 12), "RTC17008.5.2010141", 4, "(d) ",
   .window "The amendment to this section by the act amending this subdivision" .yearsFrom ⟨2010, 1, 1⟩, "", by rfl⟩
def clause137 : Clause snapshot :=
  ⟨(30, 15), "RTC17011.1955939", 0, "",
   .meaning "Fiscal year" .means "an accounting period of 12 months ending on the last day of any month other than December", "", by rfl⟩
def clause138 : Clause snapshot :=
  ⟨(30, 17), "RTC17014.199412434", 8, "(d) For any ",
   .period ⟨false, true, .since, ⟨1994, 1, 1⟩, none⟩, ", any individual domiciled in this state who is absent from the state for an uninterrupted period of at least 546 consecutive days under an employment-related contract shall be considered outside this state for other than a temporary or transitory purpose.", by rfl⟩
def clause139 : Clause snapshot :=
  ⟨(30, 18), "RTC17015.1955939", 0, "",
   .meaning "Nonresident" .means "every individual other than a resident", "", by rfl⟩
def clause140 : Clause snapshot :=
  ⟨(30, 22), "RTC17018.1961537", 0, "",
   .meaning "State" .includes "the District of Columbia, and the possessions of the United States", "", by rfl⟩
def clause141 : Clause snapshot :=
  ⟨(30, 23), "RTC17019.1955939", 0, "",
   .meaning "Foreign country" .means "any jurisdiction other than one embraced within the United States", "", by rfl⟩
def clause142 : Clause snapshot :=
  ⟨(31, 3), "RTC17020.13.19938776", 0, "",
   .irc "7701(k)" "treatment of certain amounts paid to charity" .exceptOtherwise, "", by rfl⟩
def clause143 : Clause snapshot :=
  ⟨(31, 4), "RTC17020.15.2010143", 0, "(a) ",
   .irc "7701(n)" "convention or association of churches" .exceptOtherwise, "", by rfl⟩
def clause144 : Clause snapshot :=
  ⟨(31, 5), "RTC17020.1955939", 0, "",
   .meaning "Trade or business" .includes "the performance of the functions of a public office", "", by rfl⟩
def clause145 : Clause snapshot :=
  ⟨(31, 10), "RTC17020.6.2010142", 1, "(a) ",
   .irc "7702" "life insurance contracts" .exceptOtherwise, "", by rfl⟩
def clause146 : Clause snapshot :=
  ⟨(31, 10), "RTC17020.6.2010142", 2, "(b) ",
   .irc "7702A" "modified endowment contract defined" .exceptOtherwise, "", by rfl⟩
def clause147 : Clause snapshot :=
  ⟨(31, 10), "RTC17020.6.2010142", 3, "(c) (1) ",
   .irc "7702B" "treatment of qualified long-term care insurance" .exceptOtherwise, "", by rfl⟩
def clause148 : Clause snapshot :=
  ⟨(31, 11), "RTC17020.7.19938772", 0, "",
   .irc "7701(a)(46)" "determination of whether there is a collective bargaining agreement" .exceptOtherwise, "", by rfl⟩
def clause149 : Clause snapshot :=
  ⟨(31, 15), "RTC17021.5.19938777", 0, "",
   .irc "7703" "determination of marital status" .exceptOtherwise, "", by rfl⟩
def clause150 : Clause snapshot :=
  ⟨(31, 16), "RTC17021.7.20074261", 7, "(3) The amendments made by the act adding this subdivision shall be operative for each ",
   .period ⟨false, true, .since, ⟨2007, 1, 1⟩, none⟩, ".", by rfl⟩
def clause151 : Clause snapshot :=
  ⟨(31, 20), "RTC17024.5.20262361", 19, "(c) (1) The provisions contained in Sections 41 to 44, inclusive, and Section 172 of the Tax Reform Act of 1984 (Public Law 98-369),\n\t\t\t\t\t\trelating to treatment of debt instruments, is not applicable for ",
   .period ⟨true, true, .before, ⟨1987, 1, 1⟩, none⟩, ".", by rfl⟩
def clause152 : Clause snapshot :=
  ⟨(31, 20), "RTC17024.5.20262361", 20, "(2) The provisions contained in Public Law 99-121, relating to the treatment of debt instruments, is not applicable for ",
   .period ⟨true, true, .before, ⟨1987, 1, 1⟩, none⟩, ".", by rfl⟩
def clause153 : Clause snapshot :=
  ⟨(31, 20), "RTC17024.5.20262361", 21, "(3) For each ",
   .period ⟨false, true, .since, ⟨1987, 1, 1⟩, none⟩, ", the provisions referred to by paragraphs (1) and (2) shall be applicable for purposes of this part in the same manner and with respect to the same obligations as the federal provisions, except as otherwise provided in this part.", by rfl⟩
def clause154 : Clause snapshot :=
  ⟨(32, 0), "RTC17029.5.1987113814", 4, "(2) Any adjustments to basis for ",
   .period ⟨true, true, .since, ⟨1987, 1, 1⟩, none⟩, ", shall be computed under the applicable provisions of the act adding this section to the code.", by rfl⟩
def clause155 : Clause snapshot :=
  ⟨(32, 9), "RTC17038.198332382.5", 0, "(a) For purposes of this part, unless expressly otherwise provided, for ",
   .period ⟨true, true, .before, ⟨1984, 1, 1⟩, none⟩, ", references to the California Consumer Price Index shall mean the California Consumer Price Index for All Urban Consumers (old series).", by rfl⟩
def clause156 : Clause snapshot :=
  ⟨(32, 9), "RTC17038.198332382.5", 1, "(b) For ",
   .period ⟨true, true, .since, ⟨1984, 1, 1⟩, none⟩, ", references to the California Consumer Price Index shall mean the California Consumer Price Index for All Urban Consumers as modified for rental equivalence homeownership (new\n\t\t\t\t\t series).", by rfl⟩
def clause157 : Clause snapshot :=
  ⟨(32, 11), "RTC17039.2.2009172", 0, "(a) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, for each ",
   .period ⟨false, true, .since, ⟨2008, 1, 1⟩, (some (", and ", ⟨2010, 1, 1⟩))⟩, ", the total of all business credits otherwise allowable under any credit under any provision of Chapter 2 (commencing with Section 17041), including the carryover of any business credit under a former provision of that chapter, for the taxable year shall not reduce the “net tax” (as defined in Section 17039) below the applicable amount.", by rfl⟩
def clause158 : Clause snapshot :=
  ⟨(32, 12), "RTC17039.202511963", 5, "(5) (A) For ",
   .period ⟨true, true, .since, ⟨2002, 1, 1⟩, (some (", and ", ⟨2022, 1, 1⟩))⟩, ", credits that are allowed to reduce “net tax” below the tentative minimum tax, as defined by Section 17062.", by rfl⟩
def clause159 : Clause snapshot :=
  ⟨(32, 12), "RTC17039.202511963", 6, "(B) For\n\t\t\t\t  ",
   .period ⟨true, true, .since, ⟨2022, 1, 1⟩, none⟩, ", credits that are allowed to reduce “net tax” below the tentative minimum tax, as defined by Section 17062, except the credit described in paragraph (7) and the credit described in paragraph (9).", by rfl⟩
def clause160 : Clause snapshot :=
  ⟨(32, 12), "RTC17039.202511963", 8, "(7) For ",
   .period ⟨true, true, .since, ⟨2022, 1, 1⟩, none⟩, ", the credit allowed by Section 17052.10 (relating to the elective tax under the Small Business Relief Act).", by rfl⟩
def clause161 : Clause snapshot :=
  ⟨(32, 12), "RTC17039.202511963", 9, "(8) For ",
   .period ⟨true, true, .since, ⟨2026, 1, 1⟩, none⟩, ", the credit allowed by Section 17052.11 (relating to the elective tax under the Small Business Relief Act).", by rfl⟩
def clause162 : Clause snapshot :=
  ⟨(32, 12), "RTC17039.202511963", 11, "(10) For ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", the credit allowed by Section 17053.98.1.", by rfl⟩
def clause163 : Clause snapshot :=
  ⟨(32, 12), "RTC17039.202511963", 12, "(11) For ",
   .period ⟨true, true, .since, ⟨2027, 1, 1⟩, none⟩, ", the credit allowed by Section 17039.5.", by rfl⟩
def clause164 : Clause snapshot :=
  ⟨(32, 12), "RTC17039.202511963", 28, "(M) For each ",
   .period ⟨false, true, .since, ⟨1994, 1, 1⟩, none⟩, ", the credit allowed by former Section 17053.17 (relating to Los Angeles Revitalization Zone hiring credit, repealed on December 1, 1998).", by rfl⟩
def clause165 : Clause snapshot :=
  ⟨(32, 12), "RTC17039.202511963", 39, "(X) For ",
   .period ⟨true, true, .since, ⟨2014, 1, 1⟩, none⟩, ", the credit allowed by Section 17059.2 (relating to GO-Biz California Competes Credit).", by rfl⟩
def clause166 : Clause snapshot :=
  ⟨(32, 12), "RTC17039.202511963", 44, "(AC) For ",
   .period ⟨true, true, .since, ⟨2017, 1, 1⟩, none⟩, ", the credit allowed by Section 17053.87 (relating to the College Access Tax Credit Fund).", by rfl⟩
def clause167 : Clause snapshot :=
  ⟨(32, 12), "RTC17039.202511963", 45, "(AD) For ",
   .period ⟨true, true, .since, ⟨2021, 1, 1⟩, none⟩, ", the credit allowed by Section 17052.10 (relating to the elective tax under the Small Business Relief Act).", by rfl⟩
def clause168 : Clause snapshot :=
  ⟨(32, 12), "RTC17039.202511963", 46, "(AE) For ",
   .period ⟨true, true, .since, ⟨2020, 1, 1⟩, none⟩, ", the credit allowed by Section 17053.98 (relating to the California Motion Picture and Television Production Credit).", by rfl⟩
def clause169 : Clause snapshot :=
  ⟨(32, 12), "RTC17039.202511963", 47, "(AF) For ",
   .period ⟨true, true, .since, ⟨2025, 1, 1⟩, none⟩, ", the credit allowed by Section\n\t\t\t\t  17053.98.1 (relating to the California Motion Picture and Television Production Credit).", by rfl⟩
def clause170 : Clause snapshot :=
  ⟨(32, 12), "RTC17039.202511963", 48, "(AG) For ",
   .period ⟨true, true, .since, ⟨2027, 1, 1⟩, none⟩, ", the credit allowed by Section 17039.5.", by rfl⟩
def clause171 : Clause snapshot :=
  ⟨(32, 12), "RTC17039.202511963", 49, "(AH) For ",
   .period ⟨true, true, .since, ⟨2026, 1, 1⟩, none⟩, ", the credit allowed by Section 17052.11 (relating to the elective tax under the Small Business Relief Act).", by rfl⟩
def clause172 : Clause snapshot :=
  ⟨(32, 12), "RTC17039.202511963", 50, "(AI) For ",
   .period ⟨true, true, .since, ⟨2026, 1, 1⟩, (some (", and ", ⟨2036, 1, 1⟩))⟩, ", the credit allowed by Section 17053.40 (relating to eligible transmission projects).", by rfl⟩
def clause173 : Clause snapshot :=
  ⟨(32, 12), "RTC17039.202511963", 64, "(1) ",
   .window "The amendments to subdivisions (a), (e), and (h)" .operativeYearsFrom ⟨2022, 1, 1⟩, "", by rfl⟩
def clause174 : Clause snapshot :=
  ⟨(32, 12), "RTC17039.202511963", 65, "(2) The amendments to subdivision (c) shall be\n\t\t\t\t  operative for ",
   .period ⟨true, true, .since, ⟨2021, 1, 1⟩, none⟩, ".", by rfl⟩
def clause175 : Clause snapshot :=
  ⟨(32, 12), "RTC17039.202511963", 67, "(1) ",
   .window "The amendments to paragraphs (3), (5), and (9) of subdivision (a)" .operativeYearsFrom ⟨2025, 1, 1⟩, "", by rfl⟩
def clause176 : Clause snapshot :=
  ⟨(32, 12), "RTC17039.202511963", 68, "(2) ",
   .window "The amendments to subparagraph (AE) of paragraph (1) of subdivision (c)" .operativeYearsFrom ⟨2020, 1, 1⟩, "", by rfl⟩
def clause177 : Clause snapshot :=
  ⟨(32, 12), "RTC17039.202511963", 69, "(3) ",
   .window "The amendments to subparagraph (AF) of paragraph (1) of subdivision (c)" .operativeYearsFrom ⟨2025, 1, 1⟩, "", by rfl⟩
def clause178 : Clause snapshot :=
  ⟨(32, 13), "RTC17039.3.202237", 0, "(a) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, for taxpayers not required to be included in a combined report under Section 25101 or 25110, or taxpayers not authorized to be included in a combined report under Section 25101.15, for each ",
   .period ⟨false, true, .since, ⟨2020, 1, 1⟩, (some (", and ", ⟨2022, 1, 1⟩))⟩, ", the total of all business credits otherwise allowable under any provision of Chapter 2 (commencing with Section 17041), including the carryover of any business credit under a former provision of that chapter, for the taxable year shall not reduce the “net tax,” as defined in Section 17039, by more than five million dollars ($5,000,000).", by rfl⟩
def clause179 : Clause snapshot :=
  ⟨(32, 13), "RTC17039.3.202237", 1, "(b) Notwithstanding any provision of this part or Part\n\t\t\t\t  10.2 (commencing with Section 18401) to the contrary, for taxpayers required to be included in a combined report under Section 25101 or 25110, or taxpayers authorized to be included in a combined report under Section 25101.15, for each ",
   .period ⟨false, true, .since, ⟨2020, 1, 1⟩, (some (", and ", ⟨2022, 1, 1⟩))⟩, ", the total of all business credits otherwise allowable under any provision of Chapter 2 (commencing with Section 17041), including the carryover of any business credit under a former provision of that chapter, by all members of the combined report shall not reduce the aggregate amount of “tax,” as defined in Section 23036, of all members of the combined report by more than five million dollars ($5,000,000).", by rfl⟩
def clause180 : Clause snapshot :=
  ⟨(32, 13), "RTC17039.3.202237", 18, "(i) ",
   .window "The amendments made to this section by the act adding this subdivision" .operativeYearsFrom ⟨2022, 1, 1⟩, "", by rfl⟩
def clause181 : Clause snapshot :=
  ⟨(32, 14), "RTC17039.4.20263441", 0, "(a) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, for taxpayers not required to be included in a combined report under Section 25101 or 25110, or taxpayers not authorized to be included in a combined report under Section 25101.15, for each ",
   .period ⟨false, true, .since, ⟨2024, 1, 1⟩, (some (", and ", ⟨2030, 1, 1⟩))⟩, ", the total of all business credits otherwise allowable under any provision of Chapter 2 (commencing with Section 17041), including the carryover of any business credit under a former provision of that chapter, for the taxable year shall not reduce the “net tax,” as defined in Section 17039, by more than five million dollars ($5,000,000).", by rfl⟩
def clause182 : Clause snapshot :=
  ⟨(32, 14), "RTC17039.4.20263441", 1, "(b) Notwithstanding any provision of this part or\n\t\t\t\t\t\tPart 10.2 (commencing with Section 18401) to the contrary, for taxpayers required to be included in a combined report under Section 25101 or 25110, or taxpayers authorized to be included in a combined report under Section 25101.15, for each ",
   .period ⟨false, true, .since, ⟨2024, 1, 1⟩, (some (", and ", ⟨2030, 1, 1⟩))⟩, ", the total of all business credits otherwise allowable under any provision of Chapter 2 (commencing with Section 17041), including the carryover of any business credit under a former provision of that chapter, by all members of the combined report shall not reduce the aggregate amount of “tax,” as defined in Section 23036, of all members of the combined report by more than five million dollars ($5,000,000).", by rfl⟩
def clause183 : Clause snapshot :=
  ⟨(32, 14), "RTC17039.4.20263441", 16, "(e) Notwithstanding the operative date in subdivision (a), for ",
   .period ⟨true, true, .since, ⟨2027, 1, 1⟩, none⟩, ", if an election is made pursuant to subdivision (k) of Section 17053.98.1, both the credit allowed against the “net tax” under clause (i) of subparagraph (A) of paragraph (3) of subdivision (k) of Section 17053.98.1 and the annual refundable amount calculated under subdivision (k) of Section 17053.98.1 shall not be included in the limitation set forth in subdivisions (a) and (b).", by rfl⟩
def clause184 : Clause snapshot :=
  ⟨(32, 14), "RTC17039.4.20263441", 18, "(g) For ",
   .period ⟨true, true, .since, ⟨2027, 1, 1⟩, none⟩, ", any credit, or portion thereof, sold pursuant to paragraph (1) of subdivision (c) of Section 17053.95, 17053.98, or 17053.98.1, paragraph (3) of subdivision (c) of Section 23695 or 23698, or paragraph (2) of subdivision (c) of Section 23698.1, is not included in the limitation set forth in subdivision (a) or (b).", by rfl⟩
def clause185 : Clause snapshot :=
  ⟨(32, 14), "RTC17039.4.20263441", 22, "(k) For taxpayers that make the election under subdivision (k) of Section 17053.98.1, any amount of refundable credits pursuant to that subdivision over the five-million-dollar ($5,000,000) limitation under this section shall be allowed in the first ",
   .period ⟨false, true, .since, ⟨2027, 1, 1⟩, none⟩, ".", by rfl⟩
def clause186 : Clause snapshot :=
  ⟨(32, 14), "RTC17039.4.20263441", 25, "(n) ",
   .window "The amendments made to this section by Section 6 of Chapter 17 of the Statutes of 2025" .operativeYearsFrom ⟨2026, 1, 1⟩, "", by rfl⟩
def clause187 : Clause snapshot :=
  ⟨(32, 14), "RTC17039.4.20263441", 26, "(o) ",
   .window "The amendments made to this section by the act adding this subdivision" .operativeYearsFrom ⟨2027, 1, 1⟩, "", by rfl⟩
def clause188 : Clause snapshot :=
  ⟨(32, 15), "RTC17039.5.20262323", 0, "(a) (1) For ",
   .period ⟨true, true, .since, ⟨2024, 1, 1⟩, (some (", and ", ⟨2030, 1, 1⟩))⟩, ", a taxpayer may make an election to receive an annual refundable credit amount of qualified credits for each taxable year to be allowed pursuant to paragraph (2).", by rfl⟩
def clause189 : Clause snapshot :=
  ⟨(32, 15), "RTC17039.5.20262323", 3, "(1) ",
   .meaning "Annual refundable credit amount" .means "20 percent of the\n\t\t\t\t\t\tcredit amount for the taxable year", "", by rfl⟩
def clause190 : Clause snapshot :=
  ⟨(32, 15), "RTC17039.5.20262323", 9, "(4) ",
   .meaning "Refundable period" .means "the first five consecutive taxable years beginning the third taxable year after the taxable year that the taxpayer makes an election under this section", "", by rfl⟩
def clause191 : Clause snapshot :=
  ⟨(32, 15), "RTC17039.5.20262323", 12, "(1) The taxpayer may make an election for each ",
   .period ⟨false, true, .since, ⟨2024, 1, 1⟩, (some (", and ", ⟨2030, 1, 1⟩))⟩, ".", by rfl⟩
def clause192 : Clause snapshot :=
  ⟨(32, 15), "RTC17039.5.20262323", 21, "(g) ",
   .window "This section" .ends ⟨2037, 12, 1⟩, "", by rfl⟩
def clause193 : Clause snapshot :=
  ⟨(32, 16), "RTC17039.6.20263442", 0, "(a) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, for taxpayers not required to be included in a combined report under Section 25101 or 25110, or taxpayers not authorized to be included in a combined report under Section 25101.15, for each ",
   .period ⟨false, true, .since, ⟨2030, 1, 1⟩, none⟩, ", the total of all business credits otherwise allowable under any provision of Chapter 2 (commencing with Section 17041), including the carryover of any business credit under a former provision of that chapter, for the taxable year shall not reduce the “net tax,” as defined in Section 17039, by more than 70 percent or five million dollars ($5,000,000), whichever is greater.", by rfl⟩
def clause194 : Clause snapshot :=
  ⟨(32, 16), "RTC17039.6.20263442", 1, "(b) Notwithstanding any provision of this\n\t\t\t\t\t\tpart or Part 10.2 (commencing with Section 18401) to the contrary, for taxpayers required to be included in a combined report under Section 25101 or 25110, or taxpayers authorized to be included in a combined report under Section 25101.15, for each ",
   .period ⟨false, true, .since, ⟨2030, 1, 1⟩, none⟩, ", the total of all business credits otherwise allowable under any provision of Chapter 2 (commencing with Section 17041), including the carryover of any business credit under a former provision of that chapter, by all members of the combined report shall not reduce the aggregate amount of “tax,” as defined in Section 23036, of all members of the combined report by more than 70 percent or five million dollars ($5,000,000), whichever is greater.", by rfl⟩
def clause195 : Clause snapshot :=
  ⟨(32, 17), "RTC17041.2010145", 2, "(2) For ",
   .period ⟨true, true, .since, ⟨2009, 1, 1⟩, none⟩, ",\n\t\t\t\t\t and before January 1, 2011, the percentages specified in the table in paragraph (1) shall be increased by adding 0.25 percent to each percentage.", by rfl⟩
def clause196 : Clause snapshot :=
  ⟨(32, 17), "RTC17041.2010145", 7, "(2) For ",
   .period ⟨true, true, .since, ⟨2009, 1, 1⟩, (some (", and ", ⟨2011, 1, 1⟩))⟩, ", the percentages specified in the table in paragraph (1) shall be increased by adding 0.25 percent to each percentage.", by rfl⟩
def clause197 : Clause snapshot :=
  ⟨(32, 17), "RTC17041.2010145", 12, "(g) (1) ",
   .irc "1(g)" "certain unearned income of children taxed as if parent’s income" .exceptOtherwise, "", by rfl⟩
def clause198 : Clause snapshot :=
  ⟨(32, 17), "RTC17041.2010145", 14, "(h) For each ",
   .period ⟨false, true, .since, ⟨1988, 1, 1⟩, none⟩, ", the Franchise Tax Board shall recompute the income tax brackets prescribed in subdivisions (a) and (c). That computation shall be made as follows:", by rfl⟩
def clause199 : Clause snapshot :=
  ⟨(32, 20), "RTC17043.200412", 0, "(a) For each ",
   .period ⟨false, true, .since, ⟨2005, 1, 1⟩, none⟩, ", in addition to any other taxes imposed by this part, an additional tax shall be imposed at the rate of 1 percent on that portion of a taxpayer’s taxable income in excess of one million dollars ($1,000,000).", by rfl⟩
def g0 := [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138, clause139, clause140, clause141, clause142, clause143, clause144, clause145, clause146, clause147, clause148, clause149, clause150, clause151, clause152, clause153, clause154, clause155, clause156, clause157, clause158, clause159, clause160, clause161, clause162, clause163, clause164, clause165, clause166, clause167, clause168, clause169, clause170, clause171, clause172, clause173, clause174, clause175, clause176, clause177, clause178, clause179, clause180, clause181, clause182, clause183, clause184, clause185, clause186, clause187, clause188, clause189, clause190, clause191, clause192, clause193, clause194, clause195, clause196, clause197, clause198, clause199]
end California.Statute
