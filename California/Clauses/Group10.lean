import California.Snapshot
import California.Reading

namespace California.Statute
open Code
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def clause2000 : Clause snapshot :=
  ⟨(168, 18), "RTC401.6.19953991", 6, "(3) ",
   .meaning "Special use property" .means "a limited market property with a unique physical design, special construction materials, or a layout that restricts its utility to the use for which it was built", "", by rfl⟩
def clause2001 : Clause snapshot :=
  ⟨(168, 21), "RTC40101.5.202143240", 5, "(c) ",
   .procedure .businessDay "For purposes of this section, “business day” means any day other than a Saturday, Sunday, or any day designated as a state holiday.", "", by rfl⟩
def clause2002 : Clause snapshot :=
  ⟨(168, 22), "RTC40102.202247451", 3, "(2) ",
   .procedure .emergencyWindow "The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.", "", by rfl⟩
def clause2003 : Clause snapshot :=
  ⟨(168, 23), "RTC40103.202247452", 3, "(2) ",
   .procedure .emergencyWindow "The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.", "", by rfl⟩
def clause2004 : Clause snapshot :=
  ⟨(169, 4), "RTC40112.1.2000105242", 2, "(2) ",
   .procedure .activeAgent "A person shall not be treated as financially disabled during any period that the person’s spouse or any other person is authorized to act on behalf of the person in financial matters.", "", by rfl⟩
def clause2005 : Clause snapshot :=
  ⟨(169, 8), "RTC40113.1974991", 0, "",
   .procedure .writing "Every claim shall be in writing and shall state the specific grounds upon which the claim is founded.", "", by rfl⟩
def clause2006 : Clause snapshot :=
  ⟨(169, 9), "RTC40114.1974991", 0, "",
   .procedure .waiver "Failure to file a claim within the time prescribed in this article constitutes a waiver of any demand against the state on account of overpayment.", "", by rfl⟩
def clause2007 : Clause snapshot :=
  ⟨(169, 12), "RTC40117.19984208", 0, "(a) ",
   .procedure .overpayment "If the board determines that any overpayment has been made intentionally or by reason of carelessness, it shall not allow any interest thereon.", "", by rfl⟩
def clause2008 : Clause snapshot :=
  ⟨(169, 13), "RTC40121.202247454", 0, "If any amount has been illegally determined either by the person filing the return or by the department, the department shall set forth that fact in its records, certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made, and authorize the cancellation of the amount upon the records of the department. ",
   .procedure .publicAfter "Any determination by the department pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination.", "", by rfl⟩
def clause2009 : Clause snapshot :=
  ⟨(169, 15), "RTC40126.1974991", 0, "",
   .procedure .claimRequired "No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally determined or collected unless a claim for refund or credit has been duly filed pursuant to Article 1 of this chapter.", "", by rfl⟩
def clause2010 : Clause snapshot :=
  ⟨(169, 17), "RTC40128.1974991", 0, "",
   .procedure .noAction "If the board fails to mail notice of action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the board of its action on the claim, consider the claim disallowed and bring an action against the board on the grounds set forth in the claim for the recovery of the whole or any part of the amount claimed as an overpayment.", "", by rfl⟩
def clause2011 : Clause snapshot :=
  ⟨(171, 7), "RTC40177.4.201410525", 0, "",
   .procedure .managedInterest "Upon completion of the managed audit and verification by the board, interest on any unpaid liability shall be computed at one-half the rate that would otherwise be imposed for liabilities covered by the audit period.", " Payment of the liabilities and interest shall be made within the time period specified by the board. If the requirements for the managed audit are not satisfied, the board may proceed to examine the records of the electric utility in a manner to be determined by the\n\t\t\t\t\t\tboard under law.", by rfl⟩
def clause2012 : Clause snapshot :=
  ⟨(171, 14), "RTC402.1.20245807.5", 42, "(v) ",
   .meaning "Qualified owner" .means "persons and families of low or moderate income, including persons and families of low or moderate income that own a dwelling or unit collectively as member occupants or resident shareholders of a limited equity housing cooperative", "", by rfl⟩
def clause2013 : Clause snapshot :=
  ⟨(172, 6), "RTC40209.2000105247", 8, "(d) ",
   .procedure .awardBefore "Any proposed award by the board pursuant to subdivision (a) shall be available as a public record for at least 10 days prior to the effective date of the award.", "", by rfl⟩
def clause2014 : Clause snapshot :=
  ⟨(172, 7), "RTC40210.19924389", 5, "(1) ",
   .meaning "Investigation" .means "any oral or written inquiry directed to any person, organization, or governmental agency", "", by rfl⟩
def clause2015 : Clause snapshot :=
  ⟨(172, 7), "RTC40210.19924389", 6, "(2) ",
   .meaning "Surveillance" .means "the monitoring of persons, places, or events by means of electronic interception, overt or covert observations, or photography, and the use of\n\t\t\t\t\t\tinformants", "", by rfl⟩
def clause2016 : Clause snapshot :=
  ⟨(172, 13), "RTC40214.20132535", 3, "(b) Claims pursuant to this section shall be filed within 90 days from the date the bank and third-party charges were incurred by the taxpayer. ",
   .procedure .response "Within 30 days from the date the claim is received, the board shall respond to the claim.", " If the board denies the claim, the taxpayer shall be notified in writing of the reason or reasons for the denial of the claim.", by rfl⟩
def clause2017 : Clause snapshot :=
  ⟨(173, 7), "RTC41003.1994120073", 0, "",
   .meaning "Person" .includes "an individual, firm, partnership, joint venture, limited liability company, association, cooperative organization, fraternal organization, nonprofit organization, corporation, estate, trust, business or common law trust, receiver, assignee for the benefit of creditors, trustee or trustee in bankruptcy", "", by rfl⟩
def clause2018 : Clause snapshot :=
  ⟨(173, 7), "RTC41003.1994120073", 1, "",
   .meaning "Person" .excludes "a nonprofit hospital, nonprofit educational organization, or a public agency", "", by rfl⟩
def clause2019 : Clause snapshot :=
  ⟨(173, 8), "RTC41004.2019542", 0, "",
   .meaning "Department" .means "the California Department of Tax and Fee Administration", "", by rfl⟩
def clause2020 : Clause snapshot :=
  ⟨(173, 9), "RTC41005.1974443", 0, "",
   .meaning "In this state" .means "within the exterior limits of the State of California and includes all territory within those limits owned by or ceded to the United States of America", "", by rfl⟩
def clause2021 : Clause snapshot :=
  ⟨(173, 10), "RTC41006.1976443", 0, "",
   .meaning "Public agency" .means "this state, and any city, county, city and county, municipal corporation, public district, or public authority located in whole or in part within this state which provides or has authority to provide firefighting, police, ambulance, medical, or other emergency services", "", by rfl⟩
def clause2022 : Clause snapshot :=
  ⟨(173, 13), "RTC41007.2019544", 1, "(b) ",
   .window "This section" .startsOn ⟨2020, 1, 1⟩, "", by rfl⟩
def clause2023 : Clause snapshot :=
  ⟨(173, 15), "RTC41007.4.2019548", 0, "",
   .meaning "Purchase" .means "any transfer of title or possession, exchange, or barter, conditional or otherwise", "", by rfl⟩
def clause2024 : Clause snapshot :=
  ⟨(173, 16), "RTC41007.5.2019549", 1, "(a) ",
   .meaning "Prepaid consumer" .means "a person who purchases prepaid mobile telephony services in a retail transaction", "", by rfl⟩
def clause2025 : Clause snapshot :=
  ⟨(173, 16), "RTC41007.5.2019549", 3, "(c) ",
   .meaning "Retail transaction" .means "the purchase of prepaid mobile telephony services, either alone or in combination with mobile data or other services, from a seller for any purpose other than resale in the regular course of business", "", by rfl⟩
def clause2026 : Clause snapshot :=
  ⟨(173, 16), "RTC41007.5.2019549", 4, "(d) ",
   .meaning "Seller" .means "a person that sells prepaid mobile telephony service to a person in a retail transaction", "", by rfl⟩
def clause2027 : Clause snapshot :=
  ⟨(173, 18), "RTC41009.20195411", 0, "(a) ",
   .meaning "Service user" .means "any person that subscribes for the right to utilize an access line in this state who is required to pay a surcharge under the provisions of this part", "", by rfl⟩
def clause2028 : Clause snapshot :=
  ⟨(173, 18), "RTC41009.20195411", 1, "(b) ",
   .window "This section" .startsOn ⟨2020, 1, 1⟩, "", by rfl⟩
def clause2029 : Clause snapshot :=
  ⟨(173, 21), "RTC41010.202143243", 0, "",
   .meaning "Access line in this state" .means "a telephone line, as defined in Section 233 of the Public Utilities Code, associated with a billing address located in California", "", by rfl⟩
def clause2030 : Clause snapshot :=
  ⟨(173, 22), "RTC41012.1976443", 0, "",
   .meaning "Public telephone" .means "any coin-operated telephone provided by the serving telephone company accessible to the public", "", by rfl⟩
def clause2031 : Clause snapshot :=
  ⟨(174, 0), "RTC41016.5.20195413", 0, "(a) ",
   .meaning "VoIP service" .means "any service that satisfies the requirements set forth in paragraph (1) and (2)", "", by rfl⟩
def clause2032 : Clause snapshot :=
  ⟨(174, 0), "RTC41016.5.20195413", 13, "(d) ",
   .window "This section" .startsOn ⟨2020, 1, 1⟩, "", by rfl⟩
def clause2033 : Clause snapshot :=
  ⟨(174, 3), "RTC41020.202274710", 9, "(3) ",
   .meaning "Home service provider" .means "the facilities-based carrier or reseller with which the customer contracts for the provision of mobile telecommunications services", "", by rfl⟩
def clause2034 : Clause snapshot :=
  ⟨(174, 3), "RTC41020.202274710", 10, "(4) ",
   .meaning "Licensed service area" .means "the geographic area in which the home service\n\t\t\t\t\t\tprovider is authorized by law or contract to\n\t\t\t\t\t\tprovide commercial mobile radio service to the customer", "", by rfl⟩
def clause2035 : Clause snapshot :=
  ⟨(174, 3), "RTC41020.202274710", 15, "(7) (A) ",
   .meaning "Reseller" .means "a provider who purchases telecommunications services or VoIP service from another telecommunications service provider or VoIP service and then resells the services, or uses the services as a component part of, or integrates the purchased services into, a mobile telecommunications service or VoIP service", "", by rfl⟩
def clause2036 : Clause snapshot :=
  ⟨(174, 3), "RTC41020.202274710", 16, "(B) ",
   .meaning "Reseller" .excludes "a serving carrier with which a home service provider arranges for the services to its customers outside the home service provider’s licensed service area", "", by rfl⟩
def clause2037 : Clause snapshot :=
  ⟨(174, 3), "RTC41020.202274710", 17, "(8) ",
   .meaning "Serving carrier" .means "a facilities-based carrier providing mobile telecommunications service to a customer outside a home service provider’s or reseller’s licensed area", "", by rfl⟩
def clause2038 : Clause snapshot :=
  ⟨(174, 3), "RTC41020.202274710", 18, "(9) ",
   .meaning "Taxing jurisdiction" .means "any of the several states, the District of Columbia, or any territory or possession of the United States, any municipality, city, county, township, parish, transportation district, or assessment jurisdiction, or any other political subdivision within the territorial limits of the United States with the authority to impose a tax, charge, or fee", "", by rfl⟩
def clause2039 : Clause snapshot :=
  ⟨(174, 3), "RTC41020.202274710", 19, "(10) ",
   .meaning "VoIP service provider" .means "that provider of VoIP service with whom the end user customer contracts for the provision of VoIP services for the customer’s own use and not for resale", "", by rfl⟩
def clause2040 : Clause snapshot :=
  ⟨(174, 11), "RTC41030.202625212", 19, "(2) ",
   .meaning "Service user" .means "any person that subscribes for the right to utilize an access line in this state who is required to pay a surcharge under the provisions of this part", "", by rfl⟩
def clause2041 : Clause snapshot :=
  ⟨(174, 19), "RTC41046.202274720", 4, "(b) ",
   .window "This section" .startsOn ⟨2020, 1, 1⟩, "", by rfl⟩
def clause2042 : Clause snapshot :=
  ⟨(175, 7), "RTC41054.5.202247457", 1, "(b) ",
   .procedure .exemptRequest "If the department makes an extension pursuant to subdivision (a), any person in an area identified in a state of emergency proclamation shall not be required to file a request for the extension.", "", by rfl⟩
def clause2043 : Clause snapshot :=
  ⟨(175, 12), "RTC41060.202143274", 2, "(c) Any service supplier remitting amounts due pursuant to subdivision (a) or (b) shall perform electronic funds transfer in compliance with the due dates set forth in Article 1 (commencing with Section 41050). Payment is deemed complete on the date the electronic funds transfer is initiated if settlement to the state’s demand account occurs on or before the banking day following the date the transfer is\n\t\t\t\t\t\tinitiated. ",
   .procedure .lateSettlement "If settlement to the state’s demand account does not occur on or before the banking day following the date the transfer is initiated, payment is deemed to occur on the date settlement occurs.", "", by rfl⟩
def clause2044 : Clause snapshot :=
  ⟨(175, 14), "RTC41062.202143276", 1, "(b) ",
   .meaning "Automated clearinghouse" .means "any federal reserve bank, or an organization established in agreement with the National Automated Clearing House Association, that operates as a clearinghouse for transmitting or\n\t\t\t\t\t\treceiving entries between banks or bank accounts and which authorizes an electronic transfer of funds between these banks or bank accounts", "", by rfl⟩
def clause2045 : Clause snapshot :=
  ⟨(175, 20), "RTC41073.202143280", 0, "",
   .procedure .negligence "If any part of the deficiency for which a deficiency determination is made is due to negligence or intentional disregard of this part or authorized rules and regulations, a penalty of 10 percent of the amount of the determination shall be added thereto.", "", by rfl⟩
def clause2046 : Clause snapshot :=
  ⟨(175, 21), "RTC41074.202143281", 0, "",
   .procedure .fraud "If any part of the deficiency for which a deficiency determination is made is due to fraud or an intent to evade this part or authorized rules and regulations, a penalty of 25 percent of the amount of the determination shall be added thereto.", "", by rfl⟩
def clause2047 : Clause snapshot :=
  ⟨(176, 10), "RTC41086.202143288", 0, "",
   .procedure .writing "Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded.", " The petition may be amended to state additional grounds at any time prior to the date on which the department issues its order or decision upon the petition for redetermination.", by rfl⟩
def clause2048 : Clause snapshot :=
  ⟨(176, 10), "RTC41086.202143288", 0, "Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded. ",
   .procedure .amendment "The petition may be amended to state additional grounds at any time prior to the date on which the department issues its order or decision upon the petition for redetermination.", "", by rfl⟩
def clause2049 : Clause snapshot :=
  ⟨(176, 11), "RTC41087.202143289", 0, "",
   .procedure .hearing "If a petition for redetermination is filed within the 30-day period, the department shall reconsider the determination and, if the person has so requested in the person’s petition, shall grant the person an oral hearing and shall give the person 10 days’ written notice of the time and place of the hearing.", " The department may continue the hearing from time to time as may be necessary.", by rfl⟩
def clause2050 : Clause snapshot :=
  ⟨(176, 13), "RTC41089.202143291", 0, "",
   .procedure .finality "The order or decision of the department upon a petition for redetermination becomes final 30 days after service upon the petitioner of notice thereof.", "", by rfl⟩
def clause2051 : Clause snapshot :=
  ⟨(176, 19), "RTC41095.5.202274727", 6, "(d) ",
   .procedure .businessDay "For purposes of this section, “business day” means any day other than a Saturday, Sunday, or any day designated as a state holiday.", "", by rfl⟩
def clause2052 : Clause snapshot :=
  ⟨(176, 20), "RTC41096.202247459", 3, "(2) ",
   .procedure .emergencyWindow "The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.", "", by rfl⟩
def clause2053 : Clause snapshot :=
  ⟨(176, 21), "RTC41097.202247460", 3, "(2) ",
   .procedure .emergencyWindow "The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.", "", by rfl⟩
def clause2054 : Clause snapshot :=
  ⟨(176, 23), "RTC41098.202274728", 11, "(d) ",
   .procedure .reliance "Only the person making the written request shall be entitled to rely on the department’s written advice to that person.", "", by rfl⟩
def clause2055 : Clause snapshot :=
  ⟨(177, 4), "RTC41101.1.2021432102", 1, "(b) (1) ",
   .procedure .financialDisability "For purposes of subdivision (a), a person is financially disabled if the person is unable to manage the person’s financial affairs by reason of medically determinable physical or mental impairment of the person that can be expected to result in death or that has lasted or can be expected to last for a continuous period of not less than 12 months.", " A person shall not be considered to have an impairment unless proof of the existence thereof is furnished in the form and\n\t\t\t\t\t\tmanner as the department may require.", by rfl⟩
def clause2056 : Clause snapshot :=
  ⟨(177, 4), "RTC41101.1.2021432102", 2, "(2) ",
   .procedure .activeAgent "A person shall not be treated as financially disabled during any period that the person’s spouse or any other person is authorized to act on behalf of the person in financial matters.", "", by rfl⟩
def clause2057 : Clause snapshot :=
  ⟨(177, 8), "RTC41102.1976443", 0, "",
   .procedure .writing "Every claim shall be in writing and shall state the specific grounds upon which the claim is founded.", "", by rfl⟩
def clause2058 : Clause snapshot :=
  ⟨(177, 9), "RTC41103.1976443", 0, "",
   .procedure .waiver "Failure to file a claim within the time prescribed in this article constitutes a waiver of any demand against the state on account of overpayment.", "", by rfl⟩
def clause2059 : Clause snapshot :=
  ⟨(177, 12), "RTC41106.2021432106", 0, "(a) ",
   .procedure .overpayment "If the department determines that any overpayment has been made intentionally or by reason of carelessness, it shall not allow any interest thereon.", "", by rfl⟩
def clause2060 : Clause snapshot :=
  ⟨(177, 13), "RTC41107.202247462", 0, "If any amount has been illegally determined either by the person filing the return or by the department, the department shall set forth that fact in its records, certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made, and authorize the cancellation of the amount upon the records of the department. ",
   .procedure .publicAfter "Any determination by the department pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination.", "", by rfl⟩
def clause2061 : Clause snapshot :=
  ⟨(177, 15), "RTC41109.1976443", 0, "",
   .procedure .claimRequired "No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally determined or collected unless a claim for refund or credit has been duly filed pursuant to Article 1 of this chapter.", "", by rfl⟩
def clause2062 : Clause snapshot :=
  ⟨(177, 17), "RTC41111.2021432109", 0, "",
   .procedure .noAction "If the department fails to mail notice of action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the department of its action on the claim, consider the claim disallowed and bring an action against the department on the grounds set forth in the claim for the recovery of the whole or any part of the amount claimed as an overpayment.", "", by rfl⟩
def clause2063 : Clause snapshot :=
  ⟨(179, 8), "RTC41133.4.2021432134", 0, "",
   .procedure .managedInterest "Upon completion of the managed audit and verification by the department, interest on any unpaid liability shall be computed at one-half the rate that would otherwise be imposed for liabilities covered by the audit period.", " Payment of the liabilities and interest shall be made within the time period specified by the department. If the requirements for the managed audit are not satisfied, the department may proceed to examine the records of the service supplier or seller in a manner to be determined by the department under law.", by rfl⟩
def clause2064 : Clause snapshot :=
  ⟨(180, 12), "RTC41168.2021432146", 2, "(b) ",
   .procedure .recording "The conference may be recorded only if prior notice is given to the taxpayer and the taxpayer is entitled to receive a copy of the recording.", "", by rfl⟩
def clause2065 : Clause snapshot :=
  ⟨(180, 13), "RTC41169.2021432147", 8, "(d) ",
   .procedure .awardBefore "Any proposed award by the department pursuant to subdivision (a) shall be available as a public record for at least 10 days prior to the effective date of the award.", "", by rfl⟩
def clause2066 : Clause snapshot :=
  ⟨(180, 14), "RTC41170.2021432148", 5, "(1) ",
   .meaning "Investigation" .means "any oral or written inquiry directed to any person, organization, or governmental agency", "", by rfl⟩
def clause2067 : Clause snapshot :=
  ⟨(180, 14), "RTC41170.2021432148", 6, "(2) ",
   .meaning "Surveillance" .means "the monitoring of persons, places, or\n\t\t\t\t\t\tevents by means of electronic interception, overt or covert observations, or photography, and the use of informants", "", by rfl⟩
def clause2068 : Clause snapshot :=
  ⟨(180, 17), "RTC41171.5.202247465", 29, "(n) ",
   .window "This section" .startsOn ⟨2028, 1, 1⟩, "", by rfl⟩
def clause2069 : Clause snapshot :=
  ⟨(180, 21), "RTC41174.2021432150", 3, "(b) Claims pursuant to this section shall be filed within 90 days from the date the bank and third-party charges were incurred by the taxpayer. ",
   .procedure .response "Within 30 days from the date the claim is received, the department shall respond to the claim.", " If the department denies the claim, the taxpayer shall be notified in writing of the reason or reasons for the denial of the claim.", by rfl⟩
def clause2070 : Clause snapshot :=
  ⟨(181, 18), "RTC421.19969971", 1, "(a) ",
   .meaning "Agricultural preserve" .means "an agricultural preserve created pursuant to the California Land Conservation Act of 1965 (Williamson Act) (Chapter 7 (commencing with Section 51200) of Part 1 of Division 1 of Title 5 of the Government Code)", "", by rfl⟩
def clause2071 : Clause snapshot :=
  ⟨(181, 18), "RTC421.19969971", 2, "(b) ",
   .meaning "Contract" .means "a contract executed pursuant to the California Land Conservation Act", "", by rfl⟩
def clause2072 : Clause snapshot :=
  ⟨(181, 18), "RTC421.19969971", 3, "(c) ",
   .meaning "Agreement" .means "an agreement executed pursuant to the California Land Conservation Act prior to the 61st day following the final adjournment of the 1969 Regular Session of the Legislature and that, taken as a whole, provides restrictions, terms and conditions that are substantially similar or more restrictive than those required by statute for a contract", "", by rfl⟩
def clause2073 : Clause snapshot :=
  ⟨(181, 18), "RTC421.19969971", 4, "(d) ",
   .meaning "Scenic restriction" .means "any interest or right in real property acquired by a city or county pursuant to Chapter 12 (commencing with Section 6950) of Division 7 of Title 1 of the Government Code, where the deed or other instrument granting such right or interest imposes restrictions that, through limitation of their future use, will effectively preserve for public use and enjoyment, the character of open spaces and areas as defined in Section 6954 of the Government Code", "", by rfl⟩
def clause2074 : Clause snapshot :=
  ⟨(181, 18), "RTC421.19969971", 17, "(i) ",
   .meaning "Wildlife" .means "waterfowl of every kind and any other undomesticated mammal, fish, or bird, or any reptile, amphibian, insect, or plant", "", by rfl⟩
def clause2075 : Clause snapshot :=
  ⟨(181, 19), "RTC421.5.200261637", 2, "(b) ",
   .meaning "Open-space land" .includes "land subject to an agricultural conservation easement", "", by rfl⟩
def clause2076 : Clause snapshot :=
  ⟨(181, 21), "RTC42101.20201792", 1, "(a) ",
   .meaning "Department" .means "the California Department of Tax and Fee Administration", "", by rfl⟩
def clause2077 : Clause snapshot :=
  ⟨(181, 21), "RTC42101.20201792", 7, "(c) ",
   .meaning "In this state" .means "within the exterior limits of the State of California and includes all territory within those limits owned by or ceded to the United States of America", "", by rfl⟩
def clause2078 : Clause snapshot :=
  ⟨(181, 21), "RTC42101.20201792", 13, "(i) ",
   .meaning "Person" .includes "any individual, firm, partnership, joint venture, limited liability company, association, social club, fraternal organization, corporation, estate, trust, business trust, receiver, assignee for the benefit of creditors, trustee, trustee in bankruptcy, or syndicate, the United States, this state, any city, county, city and county, municipality, district, or other political subdivision of the state, or any other group or combination acting as a unit", "", by rfl⟩
def clause2079 : Clause snapshot :=
  ⟨(181, 21), "RTC42101.20201792", 14, "(j) ",
   .meaning "Prepaid consumer" .means "a person who purchases prepaid mobile telephony services in a retail transaction", "", by rfl⟩
def clause2080 : Clause snapshot :=
  ⟨(181, 21), "RTC42101.20201792", 16, "(l) ",
   .meaning "Prepaid MTS provider" .means "a telephone corporation, as defined in Section 234 of the Public Utilities Code, that provides prepaid mobile telephony services", "", by rfl⟩
def clause2081 : Clause snapshot :=
  ⟨(181, 21), "RTC42101.20201792", 18, "(n) ",
   .meaning "Seller" .means "a person that sells prepaid mobile telephony service to a person in a retail transaction", "", by rfl⟩
def clause2082 : Clause snapshot :=
  ⟨(182, 10), "RTC42106.202017912", 1, "(1) ",
   .meaning "Quarterly local charges" .means "the total amount of local charges transmitted by the department to a city, county, or city and county for a calendar quarter", "", by rfl⟩
def clause2083 : Clause snapshot :=
  ⟨(182, 10), "RTC42106.202017912", 2, "(2) ",
   .meaning "Refund" .means "the amount of local charges deducted by the department from a city’s, county’s, or city and county’s quarterly local charges in order to pay the city’s, county’s, or city and county’s share of a local charge refund due to one taxpayer", "", by rfl⟩
def clause2084 : Clause snapshot :=
  ⟨(182, 10), "RTC42106.202017912", 3, "(3) ",
   .meaning "Offset portion" .means "that portion of the refund that exceeds the greater of fifty thousand dollars ($50,000) or 20 percent of the city’s, county’s, or city and county’s quarterly local\n\t\t\t\t  charges", "", by rfl⟩
def clause2085 : Clause snapshot :=
  ⟨(182, 15), "RTC4216.198531653", 1, "(a) ",
   .meaning "Redemption amount" .means "the total amount which would be necessary to redeem tax-defaulted property at the time an election is made to pay delinquent taxes in installments under this article", "", by rfl⟩
def clause2086 : Clause snapshot :=
  ⟨(184, 2), "RTC43007.202449977", 0, "",
   .meaning "Board" .means "the California Department of Tax and Fee Administration", "", by rfl⟩
def clause2087 : Clause snapshot :=
  ⟨(184, 5), "RTC43009.19817563", 0, "",
   .meaning "In this state" .means "within the exterior limits of the State of California and includes all territory within those limits owned by or ceded to the United States of America", "", by rfl⟩
def clause2088 : Clause snapshot :=
  ⟨(184, 7), "RTC43010.199285218", 0, "",
   .meaning "Department" .means "the Department of Toxic Substances Control", "", by rfl⟩
def clause2089 : Clause snapshot :=
  ⟨(184, 9), "RTC43011.199285220", 0, "",
   .meaning "Director" .means "the Director of Toxic Substances Control", "", by rfl⟩
def clause2090 : Clause snapshot :=
  ⟨(184, 16), "RTC431.199897226", 1, "(a) ",
   .meaning "Timber" .means "trees of any species maintained for eventual harvest for forest products purposes, whether planted or of natural growth, standing or down, on privately or publicly owned lands, including Christmas trees, but does not mean nursery stock", "", by rfl⟩
def clause2091 : Clause snapshot :=
  ⟨(184, 16), "RTC431.199897226", 3, "(c) ",
   .meaning "Timber Advisory Committee" .means "a standing committee appointed by the board composed of one representative of the Board of Equalization, one representative of the State Board of Forestry and Fire Protection, five assessors from the rate adjustment counties defined in Section 38105, and one member representing small-scale timber owners, and one member representing large-scale timber owners", "", by rfl⟩
def clause2092 : Clause snapshot :=
  ⟨(185, 6), "RTC43155.5.2021432153", 6, "(d) ",
   .procedure .businessDay "For purposes of this section, “business day” means any day other than a Saturday, Sunday, or any day designated as a state holiday.", "", by rfl⟩
def clause2093 : Clause snapshot :=
  ⟨(185, 14), "RTC43170.20266211", 2, "(c) Any person remitting amounts due pursuant to subdivision (a) or (b) shall perform electronic funds transfer in compliance with the due dates set forth in Article 1 (commencing with Section 43151). Payment is deemed complete on the date the electronic funds transfer is initiated if settlement to the state’s demand account occurs on or before the banking day following the date the transfer is initiated. ",
   .procedure .lateSettlement "If settlement to the state’s demand account does not occur on or before the banking day following the date the transfer is initiated, payment is deemed to occur on the date settlement occurs.", "", by rfl⟩
def clause2094 : Clause snapshot :=
  ⟨(185, 16), "RTC43172.200092345", 1, "(b) ",
   .meaning "Automated clearinghouse" .means "any federal reserve bank, or an organization established in agreement with the National Automated Clearing House Association, that operates as a clearinghouse for transmitting or receiving entries between banks or bank accounts and which authorizes an electronic transfer of funds between these banks or bank accounts", "", by rfl⟩
def clause2095 : Clause snapshot :=
  ⟨(185, 19), "RTC43201.01.20266213", 1, "(b) ",
   .procedure .negligence "If any part of the deficiency for which a determination of an additional amount due is found to have been occasioned by negligence or intentional disregard of this part or authorized regulations, a penalty of 10 percent of the amount of the determination shall be added, plus interest as provided in subdivision (a).", "", by rfl⟩
def clause2096 : Clause snapshot :=
  ⟨(185, 20), "RTC43201.20266212", 1, "(b) ",
   .procedure .negligence "If any part of the deficiency for which a determination of an additional amount due is found to have been occasioned by negligence or intentional disregard of this part or authorized regulations, a penalty of 10 percent of the amount of the determination shall be added, plus interest as provided above.", "", by rfl⟩
def clause2097 : Clause snapshot :=
  ⟨(186, 2), "RTC43302.19817563", 0, "",
   .procedure .writing "Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded.", " The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision upon the petition for redetermination.", by rfl⟩
def clause2098 : Clause snapshot :=
  ⟨(186, 2), "RTC43302.19817563", 0, "Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded. ",
   .procedure .amendment "The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision upon the petition for redetermination.", "", by rfl⟩
def clause2099 : Clause snapshot :=
  ⟨(186, 3), "RTC43303.1984170713", 0, "",
   .procedure .hearing "If a petition for redetermination is filed within the 30-day period, the board shall reconsider the amount determined to be due, and, if the person has so requested in his or her petition, the board shall grant him or her an oral hearing and shall give him or her 10 days’ notice of the time and place of the hearing.", " The board may continue the hearing from time to time as may be necessary.", by rfl⟩
def clause2100 : Clause snapshot :=
  ⟨(186, 5), "RTC43305.19817563", 0, "",
   .procedure .finality "The order or decision of the board upon a petition for redetermination shall become final 30 days after service upon the petitioner of notice thereof.", "", by rfl⟩
def clause2101 : Clause snapshot :=
  ⟨(186, 16), "RTC434.5.19979409", 3, "(1) ",
   .meaning "Redwood Region" .means "all those timberlands located in Del Norte, Humboldt, Sonoma, Marin, Monterey, Santa Cruz, and San Mateo Counties and that portion of Mendocino County which lies west and south of the main Eel River", "", by rfl⟩
def clause2102 : Clause snapshot :=
  ⟨(186, 16), "RTC434.5.19979409", 4, "(2) ",
   .meaning "Whitewood Subzone of the Redwood Region" .means "that timberland located within the Redwood Region within which the assessor has determined that redwood did not exist as a species in the composition of the original timber stand, or which has not been replanted with redwood for commercial purposes", "", by rfl⟩
def clause2103 : Clause snapshot :=
  ⟨(186, 16), "RTC434.5.19979409", 5, "(3) ",
   .meaning "Pine-Mixed Conifer Region" .means "all other timberlands outside the Redwood Region", "", by rfl⟩
def clause2104 : Clause snapshot :=
  ⟨(187, 19), "RTC43452.1.2000105261", 2, "(2) ",
   .procedure .activeAgent "A person shall not be treated as financially disabled during any period that the person’s spouse or any other person is authorized to act on behalf of the person in financial matters.", "", by rfl⟩
def clause2105 : Clause snapshot :=
  ⟨(187, 21), "RTC43452.20266215", 2, "(c) ",
   .procedure .writing "Every claim for refund or credit shall be in writing and shall state the specific grounds upon which the claim is founded.", "", by rfl⟩
def clause2106 : Clause snapshot :=
  ⟨(187, 23), "RTC43453.19817563", 0, "",
   .procedure .waiver "Failure to file a claim within the time prescribed in this article constitutes a waiver of all demands against the state on account of the overpayment.", "", by rfl⟩
def clause2107 : Clause snapshot :=
  ⟨(188, 2), "RTC43456.199842010", 0, "(a) ",
   .procedure .overpayment "If the board determines that any overpayment has been made intentionally or by reason of carelessness, it shall not allow any interest thereon.", "", by rfl⟩
def clause2108 : Clause snapshot :=
  ⟨(188, 4), "RTC43472.19817563", 0, "",
   .procedure .claimRequired "No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally assessed or collected unless a claim for refund or credit has been duly filed.", "", by rfl⟩
def clause2109 : Clause snapshot :=
  ⟨(188, 6), "RTC43474.19817563", 0, "",
   .procedure .noAction "If the board fails to mail notice of action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the board, consider the claim disallowed and bring an action against the board on the grounds set forth in the claim for the recovery of the whole or any part of the amount claimed as an overpayment.", "", by rfl⟩
def clause2110 : Clause snapshot :=
  ⟨(188, 7), "RTC43475.19817563", 0, "",
   .procedure .waiver "Failure to bring suit or action within the time specified in this article constitutes a waiver of all demands against the state on account of any alleged overpayments.", "", by rfl⟩
def clause2111 : Clause snapshot :=
  ⟨(188, 15), "RTC43491.202247472", 0, "If any amount has been illegally determined, either by the person filing the return or by the California Department of Tax and Fee Administration, the California Department of Tax and Fee Administration shall certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made, and authorize the cancellation of the amount upon the records of the California Department of Tax and Fee Administration. ",
   .procedure .publicAfter "Any determination by the California Department of Tax and Fee Administration pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination.", "", by rfl⟩
def clause2112 : Clause snapshot :=
  ⟨(189, 3), "RTC43507.4.201410535", 0, "",
   .procedure .managedInterest "Upon completion of the managed audit and verification by the board, interest on any unpaid liability shall be computed at one-half the rate that would otherwise be imposed for liabilities covered by the audit period.", " Payment of the liabilities and interest shall be made within the time period specified by the board. If the requirements for the managed audit are not satisfied, the board may proceed to examine the records of the taxpayer in a manner to be determined by the board\n\t\t\t\t\t\tunder law.", by rfl⟩
def clause2113 : Clause snapshot :=
  ⟨(189, 14), "RTC43520.2000105263", 8, "(d) ",
   .procedure .awardBefore "Any proposed award by the board pursuant to subdivision (a) shall be available as a public record for at least 10 days prior to the effective date of the award.", "", by rfl⟩
def clause2114 : Clause snapshot :=
  ⟨(189, 15), "RTC43521.199243812", 5, "(1) ",
   .meaning "Investigation" .means "any oral or written inquiry directed to any person, organization, or governmental agency", "", by rfl⟩
def clause2115 : Clause snapshot :=
  ⟨(189, 15), "RTC43521.199243812", 6, "(2) ",
   .meaning "Surveillance" .means "the monitoring of persons, places, or events by means of electronic interception, overt or covert observations, or photography, and the use of\n\t\t\t\t\t\tinformants", "", by rfl⟩
def clause2116 : Clause snapshot :=
  ⟨(189, 21), "RTC43525.20132537", 3, "(b) Claims pursuant to this section shall be filed within 90 days from the date the bank and third-party charges were incurred by the taxpayer. ",
   .procedure .response "Within 30 days from the date the claim is received, the board shall respond to the claim.", " If the board denies the claim, the taxpayer shall be notified in writing of the reason or reasons for the denial of the claim.", by rfl⟩
def clause2117 : Clause snapshot :=
  ⟨(191, 0), "RTC43802.199412239", 0, "",
   .meaning "Department" .means "the Department of Toxic Substances Control", "", by rfl⟩
def clause2118 : Clause snapshot :=
  ⟨(191, 1), "RTC43803.199412239", 0, "",
   .meaning "Director" .means "the Director of Toxic Substances Control", "", by rfl⟩
def clause2119 : Clause snapshot :=
  ⟨(192, 9), "RTC45006.1994120075", 0, "",
   .meaning "Person" .includes "any individual, firm, cooperative organization, fraternal organization, corporation, limited liability company, estate, trust, business trust receiver, trustee, syndicate, this state, any county, city and county, municipality, district, public agency, or subdivision of this state or any other group or combination acting as a unit", "", by rfl⟩
def clause2120 : Clause snapshot :=
  ⟨(192, 11), "RTC45008.198713196", 0, "",
   .meaning "In this state" .means "within the exterior limits of the State of California and includes all territory within those limits owned by or ceded to the United States of America", "", by rfl⟩
def clause2121 : Clause snapshot :=
  ⟨(192, 12), "RTC45009.199365644", 0, "",
   .meaning "Fee payer" .means "any person who is liable for payment of the fee imposed pursuant to Section 48000 of the Public Resources Code", "", by rfl⟩
def clause2122 : Clause snapshot :=
  ⟨(192, 16), "RTC4504.19951897", 0, "",
   .meaning "Secured roll property" .means "property that remains on the secured roll after taxes thereon have been declared in default", "", by rfl⟩
def clause2123 : Clause snapshot :=
  ⟨(192, 17), "RTC4505.19966994", 0, "",
   .meaning "Tax certificate" .means "the intangible property right created upon a sale by the tax collector pursuant to Chapter 3 (commencing with Section 4521) of the right to receive all amounts in respect of a delinquency in connection with secured roll property or property on the supplemental roll", "", by rfl⟩
def clause2124 : Clause snapshot :=
  ⟨(193, 3), "RTC45152.5.202247474", 1, "(b) ",
   .procedure .exemptRequest "If the department makes an extension pursuant to subdivision (a), any person in an area identified in a state of emergency proclamation shall not be required to file a request for the extension.", "", by rfl⟩
def clause2125 : Clause snapshot :=
  ⟨(193, 5), "RTC45153.5.2021432162", 5, "(c) ",
   .procedure .businessDay "For purposes of this section, “business day” means any day other than a Saturday, Sunday, or any day designated as a state holiday.", "", by rfl⟩
def clause2126 : Clause snapshot :=
  ⟨(193, 6), "RTC45155.202247475", 3, "(2) ",
   .procedure .emergencyWindow "The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.", "", by rfl⟩
def clause2127 : Clause snapshot :=
  ⟨(193, 7), "RTC45156.202247476", 3, "(2) ",
   .procedure .emergencyWindow "The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.", "", by rfl⟩
def clause2128 : Clause snapshot :=
  ⟨(193, 11), "RTC45160.200551918", 2, "(c) Any person remitting amounts due pursuant to subdivision (a) or (b) shall perform electronic funds transfer in compliance with the due dates set forth in Article 1 (commencing with Section 45151). Payment is deemed complete on the date the electronic funds transfer is initiated if settlement to the state’s demand account occurs on or before the banking day following the date the transfer is initiated. ",
   .procedure .lateSettlement "If settlement to the state’s demand account does not occur on or before the banking day following the date the transfer is initiated, payment is deemed to occur on the date settlement occurs.", "", by rfl⟩
def clause2129 : Clause snapshot :=
  ⟨(193, 13), "RTC45162.200092352", 1, "(b) ",
   .meaning "Automated clearinghouse" .means "any federal reserve bank, or an organization established in agreement with the National Automated Clearing House Association, that operates as a clearinghouse for transmitting or receiving entries between banks or bank accounts and which authorizes an electronic transfer of funds between these banks or bank accounts", "", by rfl⟩
def clause2130 : Clause snapshot :=
  ⟨(193, 16), "RTC45201.202449989", 1, "(b) ",
   .procedure .negligence "If any part of the deficiency for which a determination of an additional amount due is made is found to have been occasioned by negligence or intentional disregard of this part or regulations adopted by the department pursuant to this part, a penalty of 10 percent of the amount of that determination shall be added, plus interest as provided in subdivision (a).", "", by rfl⟩
def clause2131 : Clause snapshot :=
  ⟨(193, 16), "RTC45201.202449989", 2, "(c) ",
   .procedure .fraud "If any part of the deficiency for which a determination of an additional amount due is made is found to be occasioned by fraud or an intent to evade this part or authorized regulations, a penalty of 25 percent of the amount of the determination shall be added, plus interest as provided in subdivision (a).", "", by rfl⟩
def clause2132 : Clause snapshot :=
  ⟨(194, 7), "RTC45302.198713196", 0, "",
   .procedure .writing "Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded.", " The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision on the petition for redetermination.", by rfl⟩
def clause2133 : Clause snapshot :=
  ⟨(194, 7), "RTC45302.198713196", 0, "Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded. ",
   .procedure .amendment "The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision on the petition for redetermination.", "", by rfl⟩
def clause2134 : Clause snapshot :=
  ⟨(194, 8), "RTC45303.198713196", 0, "",
   .procedure .hearing "If a petition for redetermination is filed within the 30-day period, the board shall reconsider the amount determined to be due, and, if the person has so requested in his or her petition, the board shall grant him or her an oral hearing and shall give him or her 10 days’ notice of the time and place of the hearing.", " The board may continue the hearing from time to time as may be necessary.", by rfl⟩
def clause2135 : Clause snapshot :=
  ⟨(194, 10), "RTC45305.198713196", 0, "",
   .procedure .finality "The order or decision of the board upon a petition for redetermination shall become final 30 days after service upon the petitioner of notice thereof.", "", by rfl⟩
def clause2136 : Clause snapshot :=
  ⟨(195, 22), "RTC45652.1.2000105269", 2, "(2) ",
   .procedure .activeAgent "A person shall not be treated as financially disabled during any period that the person’s spouse or any other person is authorized to act on behalf of the person in financial matters.", "", by rfl⟩
def clause2137 : Clause snapshot :=
  ⟨(196, 0), "RTC45652.200154346", 2, "(c) ",
   .procedure .writing "Every claim for refund or credit shall be in writing and shall state the specific grounds upon which the claim is founded.", "", by rfl⟩
def clause2138 : Clause snapshot :=
  ⟨(196, 2), "RTC45653.198713196", 0, "",
   .procedure .waiver "Failure to file a claim within the time prescribed in this article constitutes a waiver of all demands against the state on account of the overpayment.", "", by rfl⟩
def clause2139 : Clause snapshot :=
  ⟨(196, 5), "RTC45656.199842011", 0, "(a) ",
   .procedure .overpayment "If the board determines that any overpayment has been made intentionally or by reason of carelessness, it shall not allow any interest thereon.", "", by rfl⟩
def clause2140 : Clause snapshot :=
  ⟨(196, 8), "RTC45702.198713196", 0, "",
   .procedure .claimRequired "No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally assessed or collected unless a claim for refund or credit has been duly filed.", "", by rfl⟩
def clause2141 : Clause snapshot :=
  ⟨(196, 10), "RTC45704.198713196", 0, "",
   .procedure .noAction "If the board fails to mail notice of action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the board, consider the claim disallowed and bring an action against the board on the grounds set forth in the claim for the recovery of the whole or any part of the amount claimed as an overpayment.", "", by rfl⟩
def clause2142 : Clause snapshot :=
  ⟨(196, 11), "RTC45705.198713196", 0, "",
   .procedure .waiver "Failure to bring suit or action within the time specified in this article constitutes a waiver of all demands against the state on account of any alleged overpayments.", "", by rfl⟩
def clause2143 : Clause snapshot :=
  ⟨(196, 20), "RTC45801.202247479", 0, "If any amount has been illegally determined, either by the person filing the return or by the department, the department shall certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made, and authorize the cancellation of the amount upon the records of the department. ",
   .procedure .publicAfter "Any determination by the department pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination.", "", by rfl⟩
def clause2144 : Clause snapshot :=
  ⟨(197, 7), "RTC45855.6.4.201410540", 0, "",
   .procedure .managedInterest "Upon completion of the managed audit and verification by the board, interest on any unpaid liability shall be computed at one-half the rate that would otherwise be imposed for liabilities covered by the audit period.", " Payment of the liabilities and interest shall be made within the time period specified by the board. If the requirements for the managed audit are not satisfied, the board may proceed to examine the records of the feepayer in a manner to be determined by the board\n\t\t\t\t\t\tunder law.", by rfl⟩
def clause2145 : Clause snapshot :=
  ⟨(197, 17), "RTC45865.2000105271", 8, "(d) ",
   .procedure .awardBefore "Any proposed award by the board pursuant to subdivision (a) shall be available as a public record for at least 10 days prior to the effective date of the award.", "", by rfl⟩
def clause2146 : Clause snapshot :=
  ⟨(197, 18), "RTC45866.199365654", 5, "(1) ",
   .meaning "Investigation" .means "any oral or written inquiry directed to any person, organization, or governmental agency", "", by rfl⟩
def clause2147 : Clause snapshot :=
  ⟨(197, 18), "RTC45866.199365654", 6, "(2) ",
   .meaning "Surveillance" .means "the monitoring of persons, places, or events by means of electronic interception, overt or covert observations, or photography, and the use of\n\t\t\t\t\t\tinformants", "", by rfl⟩
def clause2148 : Clause snapshot :=
  ⟨(198, 0), "RTC45870.20132538", 3, "(b) Claims pursuant to this section shall be filed within 90 days from the date the bank and third-party charges were incurred by the feepayer. ",
   .procedure .response "Within 30 days from the date the claim is received, the board shall respond to the claim.", " If the board denies the claim, the feepayer shall be notified in writing of the reason or reasons for the denial of the claim.", by rfl⟩
def clause2149 : Clause snapshot :=
  ⟨(199, 0), "RTC46007.202111584", 0, "",
   .meaning "Barge" .means "a vessel carrying oil, petroleum products, or renewable fuel in commercial quantities as cargo but are not equipped with a means of self-propulsion", "", by rfl⟩
def clause2150 : Clause snapshot :=
  ⟨(199, 1), "RTC46008.202111585", 0, "",
   .meaning "Barrel" .means "42 gallons of crude oil, petroleum products, or renewable fuel", "", by rfl⟩
def clause2151 : Clause snapshot :=
  ⟨(199, 3), "RTC46010.201435162", 0, "",
   .meaning "Crude oil" .means "petroleum in an unrefined or natural state, including condensate and natural gasoline, and including substances that enhance, cut, thin, or reduce viscosity", "", by rfl⟩
def clause2152 : Clause snapshot :=
  ⟨(199, 9), "RTC46021.202111588", 0, "",
   .meaning "Petroleum products" .means "any liquid hydrocarbon at atmospheric temperature and pressure that is the product of the fractionation, distillation, or other refining or processing of crude oil and that is used as, useable as, or may be refined as, a fuel or fuel blendstock, including, but not limited to, gasoline, diesel fuel, aviation fuel, bunker fuel, and renewable fuels containing more than 5 percent of petroleum products", "", by rfl⟩
def clause2153 : Clause snapshot :=
  ⟨(199, 10), "RTC46022.19913006", 0, "",
   .meaning "Pipeline" .means "any pipeline used at any time to transport crude oil or petroleum products", "", by rfl⟩
def clause2154 : Clause snapshot :=
  ⟨(199, 11), "RTC46023.202111589", 0, "",
   .meaning "Refinery" .means "a facility that refines crude oil, including condensate and natural gasoline, into petroleum products, lubricating oils, coke, or asphalt, and that may blend nonpetroleum products with the refined products either in the refinery or as the petroleum products are shipped from the refinery or from adjacent storage facilities", "", by rfl⟩
def clause2155 : Clause snapshot :=
  ⟨(199, 12), "RTC46024.202111590", 1, "(b) ",
   .meaning "Renewable fuel production facility" .means "a facility that produces renewable fuel for blending or shipment", "", by rfl⟩
def clause2156 : Clause snapshot :=
  ⟨(199, 15), "RTC46028.202111592", 0, "",
   .meaning "Tanker" .means "a self-propelled waterborne vessel, constructed or adapted for the carriage of oil in bulk or in commercial quantities as cargo", "", by rfl⟩
def clause2157 : Clause snapshot :=
  ⟨(199, 16), "RTC46029.19913006", 0, "",
   .meaning "Vessel" .means "a tanker or barge as defined in this chapter", "", by rfl⟩
def clause2158 : Clause snapshot :=
  ⟨(200, 2), "RTC46153.5.202247481", 1, "(b) ",
   .procedure .exemptRequest "If the department makes an extension pursuant to subdivision (a), any person in an area identified in a state of emergency proclamation shall not be required to file a request for the extension.", "", by rfl⟩
def clause2159 : Clause snapshot :=
  ⟨(200, 5), "RTC46154.5.2021432164", 5, "(c) ",
   .procedure .businessDay "For purposes of this section, “business day” means any day other than a Saturday, Sunday, or any day designated as a state holiday.", "", by rfl⟩
def clause2160 : Clause snapshot :=
  ⟨(200, 6), "RTC46156.202247482", 3, "(2) ",
   .procedure .emergencyWindow "The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.", "", by rfl⟩
def clause2161 : Clause snapshot :=
  ⟨(200, 7), "RTC46157.202247483", 3, "(2) ",
   .procedure .emergencyWindow "The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.", "", by rfl⟩
def clause2162 : Clause snapshot :=
  ⟨(200, 11), "RTC46160.200551919", 2, "(c) Any person remitting amounts due pursuant to subdivision (a) or (b) shall perform electronic funds transfer in compliance with the due dates set forth in Article 1 (commencing with Section 46151). Payment is deemed complete on the date the electronic funds transfer is initiated if settlement to the state’s demand account occurs on or before the banking day following the date the transfer is initiated. ",
   .procedure .lateSettlement "If settlement to the state’s demand account does not occur on or before the banking day following the date the transfer is initiated, payment is deemed to occur on the date settlement occurs.", "", by rfl⟩
def clause2163 : Clause snapshot :=
  ⟨(200, 13), "RTC46162.200092358", 1, "(b) ",
   .meaning "Automated clearinghouse" .means "any federal reserve bank, or an organization established in agreement with the National Automated Clearing House Association, that operates as a clearinghouse for transmitting or receiving entries between banks or bank accounts and which authorizes an electronic transfer of funds between these banks or bank accounts", "", by rfl⟩
def clause2164 : Clause snapshot :=
  ⟨(200, 16), "RTC46201.19913006", 2, "(c) ",
   .procedure .negligence "If any part of the deficiency for which a determination of an additional amount due is made is found to have been occasioned by negligence or intentional disregard of this part or regulations adopted pursuant thereto, a penalty of 10 percent of the amount of the determination shall be added, plus interest as provided in subdivision (b).", "", by rfl⟩
def clause2165 : Clause snapshot :=
  ⟨(200, 16), "RTC46201.19913006", 3, "(d) ",
   .procedure .fraud "If any part of the deficiency for which a determination of an additional amount due is made is found to be occasioned by fraud or an intent to evade this part or regulations adopted pursuant thereto, a penalty of 25 percent of the amount of the determination shall be added, plus interest as provided in subdivision (b).", "", by rfl⟩
def clause2166 : Clause snapshot :=
  ⟨(201, 7), "RTC46352.19913006", 0, "",
   .procedure .writing "Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded.", " The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision upon the petition for redetermination.", by rfl⟩
def clause2167 : Clause snapshot :=
  ⟨(201, 7), "RTC46352.19913006", 0, "Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded. ",
   .procedure .amendment "The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision upon the petition for redetermination.", "", by rfl⟩
def clause2168 : Clause snapshot :=
  ⟨(201, 8), "RTC46353.19913006", 0, "",
   .procedure .hearing "If a petition for redetermination is filed within the 30-day period, the board shall reconsider the amount determined to be due, and, if the person has so requested in his or her petition, the board shall grant him or her an oral hearing and shall give him or her 10 days’ notice of the time and place of the hearing.", " The board may continue the hearing from time to time as may be necessary.", by rfl⟩
def clause2169 : Clause snapshot :=
  ⟨(201, 10), "RTC46355.19913006", 0, "",
   .procedure .finality "The order or decision of the board upon a petition for redetermination shall become final 30 days after service upon the petitioner of notice thereof.", "", by rfl⟩
def clause2170 : Clause snapshot :=
  ⟨(203, 2), "RTC46503.19913006", 0, "",
   .procedure .writing "Every claim for refund or credit shall be in writing and shall state the specific grounds upon which the claim is founded.", "", by rfl⟩
def clause2171 : Clause snapshot :=
  ⟨(203, 3), "RTC46504.19913006", 0, "",
   .procedure .waiver "Failure to file a claim within the time prescribed in this article constitutes a waiver of all demands against the state on account of the overpayment.", "", by rfl⟩
def clause2172 : Clause snapshot :=
  ⟨(203, 6), "RTC46507.199842012", 0, "(a) ",
   .procedure .overpayment "If the board determines that any overpayment has been made intentionally or by reasons of carelessness, it shall not allow any interest thereon.", "", by rfl⟩
def clause2173 : Clause snapshot :=
  ⟨(203, 11), "RTC46522.19913006", 0, "",
   .procedure .claimRequired "No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally assessed or collected unless a claim for refund or credit has been duly filed.", "", by rfl⟩
def clause2174 : Clause snapshot :=
  ⟨(203, 13), "RTC46524.19913006", 0, "",
   .procedure .noAction "If the board fails to mail notice of action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the board, consider the claim disallowed and bring an action against the board on the grounds set forth in the claim for the recovery of the whole or any part of the amount claimed as an overpayment.", "", by rfl⟩
def clause2175 : Clause snapshot :=
  ⟨(203, 14), "RTC46525.19913006", 0, "",
   .procedure .waiver "Failure to bring suit or action within the time specified in this article constitutes a waiver of all demands against the state on account of any alleged overpayments.", "", by rfl⟩
def clause2176 : Clause snapshot :=
  ⟨(204, 7), "RTC46551.202247486", 1, "(b) ",
   .procedure .publicAfter "Any determination by the department that is in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination.", "", by rfl⟩
def clause2177 : Clause snapshot :=
  ⟨(205, 5), "RTC46607.4.201410545", 0, "",
   .procedure .managedInterest "Upon completion of the managed audit and verification by the board, interest on any unpaid liability shall be computed at one-half the rate that would otherwise be imposed for liabilities covered by the audit period.", " Payment of the liabilities and interest shall be made within the time period specified by the board. If the requirements for the managed audit are not satisfied, the board may proceed to examine the records of the feepayer in a manner to be determined by the board\n\t\t\t\t\t\tunder law.", by rfl⟩
def clause2178 : Clause snapshot :=
  ⟨(205, 15), "RTC46620.2000105279", 8, "(d) ",
   .procedure .awardBefore "Any proposed award by the board pursuant to this section shall be available as a public record for at least 10 days prior to the effective date of the award.", "", by rfl⟩
def clause2179 : Clause snapshot :=
  ⟨(205, 16), "RTC46621.199549733", 5, "(1) ",
   .meaning "Investigation" .means "any oral or written inquiry directed to any person, organization, or governmental agency", "", by rfl⟩
def clause2180 : Clause snapshot :=
  ⟨(205, 16), "RTC46621.199549733", 6, "(2) ",
   .meaning "Surveillance" .means "the monitoring of persons, places, or events by means of electronic interception, overt or covert observations, or photography, and the use of\n\t\t\t\t\t\tinformants", "", by rfl⟩
def clause2181 : Clause snapshot :=
  ⟨(206, 1), "RTC46628.202247489", 29, "(n) ",
   .window "This section" .startsOn ⟨2028, 1, 1⟩, "", by rfl⟩
def clause2182 : Clause snapshot :=
  ⟨(207, 5), "RTC47002.20235062", 1, "(a) ",
   .meaning "Department" .means "the California Department of Tax and Fee Administration", "", by rfl⟩
def clause2183 : Clause snapshot :=
  ⟨(207, 5), "RTC47002.20235062", 2, "(b) ",
   .meaning "Extraction" .means "the process of removing lithium from geothermal fluid, spodumene ore, rock, minerals, clay, or any other naturally occurring substance by a physical or chemical process", "", by rfl⟩
def clause2184 : Clause snapshot :=
  ⟨(207, 5), "RTC47002.20235062", 3, "(c) ",
   .meaning "Geothermal fluid" .means "naturally occurring groundwater, brines, vapor, and steam associated with, or derived from, a geothermal resource", "", by rfl⟩
def clause2185 : Clause snapshot :=
  ⟨(207, 5), "RTC47002.20235062", 5, "(e) ",
   .meaning "In this state" .means "within the exterior limits of the State of California and includes all territory within these limits owned by, or ceded to, the United States", "", by rfl⟩
def clause2186 : Clause snapshot :=
  ⟨(207, 5), "RTC47002.20235062", 6, "(f) ",
   .meaning "Metric ton" .means "a unit of mass equal to 1,000 kilograms", "", by rfl⟩
def clause2187 : Clause snapshot :=
  ⟨(207, 5), "RTC47002.20235062", 8, "(h) ",
   .meaning "Producer" .means "any person who extracts lithium from geothermal fluid, spodumene ore, rock, minerals, clay, or any other naturally occurring substance in this state", "", by rfl⟩
def clause2188 : Clause snapshot :=
  ⟨(207, 5), "RTC47002.20235062", 9, "(i) ",
   .meaning "Committee" .means "the Lithium Extraction Tax Citizens Oversight\n\t\t\t\t\t\tCommittee", "", by rfl⟩
def clause2189 : Clause snapshot :=
  ⟨(212, 15), "RTC50111.5.202247490", 1, "(b) ",
   .procedure .exemptRequest "If the department makes an extension pursuant to subdivision (a), any person in an area identified in a state of emergency proclamation shall not be required to file a request for the extension.", "", by rfl⟩
def clause2190 : Clause snapshot :=
  ⟨(212, 16), "RTC50112.1.2021432166", 5, "(c) ",
   .procedure .businessDay "For purposes of this section, “business day” means any day other than a Saturday, Sunday, or any day designated as a state holiday.", "", by rfl⟩
def clause2191 : Clause snapshot :=
  ⟨(212, 18), "RTC50112.2.202247491", 3, "(2) ",
   .procedure .emergencyWindow "The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.", "", by rfl⟩
def clause2192 : Clause snapshot :=
  ⟨(212, 20), "RTC50112.3.202247492", 3, "(2) ",
   .procedure .emergencyWindow "The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.", "", by rfl⟩
def clause2193 : Clause snapshot :=
  ⟨(213, 0), "RTC50112.7.200551920", 2, "(c) Any person remitting amounts due pursuant to subdivision (a) or (b) shall perform electronic funds transfer in compliance with the due dates set forth in Article 1 (commencing with Section 50109). Payment is deemed complete on the date the electronic funds transfer is initiated, if settlement to the state’s demand account occurs on or before the banking day following the date the transfer is initiated. ",
   .procedure .lateSettlement "If settlement to the state’s demand account does not occur on or before the banking day following the date the transfer is initiated, payment is deemed to occur on the date settlement occurs.", "", by rfl⟩
def clause2194 : Clause snapshot :=
  ⟨(213, 2), "RTC50112.9.200092365", 1, "(b) ",
   .meaning "Automated clearinghouse" .means "any federal reserve bank, or an organization established in agreement with the National Automated Clearing House Association, that operates as a clearinghouse for transmitting or receiving entries between banks or bank accounts and which authorizes an electronic transfer of funds between these banks or bank accounts", "", by rfl⟩
def clause2195 : Clause snapshot :=
  ⟨(213, 5), "RTC50113.2024499105", 1, "(b) ",
   .procedure .negligence "If any part of the deficiency for which a determination of an additional amount due is made is found to have been occasioned by negligence or intentional disregard of this part or regulations adopted by the department pursuant to this part, a penalty of 10 percent of the amount of that determination shall be added, plus interest as provided in subdivision (a).", "", by rfl⟩
def clause2196 : Clause snapshot :=
  ⟨(213, 5), "RTC50113.2024499105", 2, "(c) ",
   .procedure .fraud "If any part of the deficiency for which a determination of an additional amount due is made is found to be occasioned by fraud or an intent to evade this part or regulations adopted pursuant to this part, a penalty of 25 percent of the amount of the determination shall be added, plus interest as provided in subdivision (a).", "", by rfl⟩
def clause2197 : Clause snapshot :=
  ⟨(213, 7), "RTC50115.198914426", 0, "",
   .procedure .writing "Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded.", " The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision on the petition for redetermination.", by rfl⟩
def clause2198 : Clause snapshot :=
  ⟨(213, 7), "RTC50115.198914426", 0, "Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded. ",
   .procedure .amendment "The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision on the petition for redetermination.", "", by rfl⟩
def clause2199 : Clause snapshot :=
  ⟨(213, 10), "RTC50118.198914426", 0, "",
   .procedure .finality "The order or decision of the board upon a petition for redetermination shall become final 30 days after service upon the petitioner of the notice of the order or decision.", "", by rfl⟩
def g2000 := [clause2000, clause2001, clause2002, clause2003, clause2004, clause2005, clause2006, clause2007, clause2008, clause2009, clause2010, clause2011, clause2012, clause2013, clause2014, clause2015, clause2016, clause2017, clause2018, clause2019, clause2020, clause2021, clause2022, clause2023, clause2024, clause2025, clause2026, clause2027, clause2028, clause2029, clause2030, clause2031, clause2032, clause2033, clause2034, clause2035, clause2036, clause2037, clause2038, clause2039, clause2040, clause2041, clause2042, clause2043, clause2044, clause2045, clause2046, clause2047, clause2048, clause2049, clause2050, clause2051, clause2052, clause2053, clause2054, clause2055, clause2056, clause2057, clause2058, clause2059, clause2060, clause2061, clause2062, clause2063, clause2064, clause2065, clause2066, clause2067, clause2068, clause2069, clause2070, clause2071, clause2072, clause2073, clause2074, clause2075, clause2076, clause2077, clause2078, clause2079, clause2080, clause2081, clause2082, clause2083, clause2084, clause2085, clause2086, clause2087, clause2088, clause2089, clause2090, clause2091, clause2092, clause2093, clause2094, clause2095, clause2096, clause2097, clause2098, clause2099, clause2100, clause2101, clause2102, clause2103, clause2104, clause2105, clause2106, clause2107, clause2108, clause2109, clause2110, clause2111, clause2112, clause2113, clause2114, clause2115, clause2116, clause2117, clause2118, clause2119, clause2120, clause2121, clause2122, clause2123, clause2124, clause2125, clause2126, clause2127, clause2128, clause2129, clause2130, clause2131, clause2132, clause2133, clause2134, clause2135, clause2136, clause2137, clause2138, clause2139, clause2140, clause2141, clause2142, clause2143, clause2144, clause2145, clause2146, clause2147, clause2148, clause2149, clause2150, clause2151, clause2152, clause2153, clause2154, clause2155, clause2156, clause2157, clause2158, clause2159, clause2160, clause2161, clause2162, clause2163, clause2164, clause2165, clause2166, clause2167, clause2168, clause2169, clause2170, clause2171, clause2172, clause2173, clause2174, clause2175, clause2176, clause2177, clause2178, clause2179, clause2180, clause2181, clause2182, clause2183, clause2184, clause2185, clause2186, clause2187, clause2188, clause2189, clause2190, clause2191, clause2192, clause2193, clause2194, clause2195, clause2196, clause2197, clause2198, clause2199]
end California.Statute
