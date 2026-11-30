import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.StateProcedureSanDiegoJusticeLaw
open Lean

inductive Code where
  | ca7286x30
  | ca7286x31
  | ca7286x32
  | ca7286x33
  | ca7286x34
  | ca7286x35
  | ca7286x36
  | ca7286x37
  | ca7286x38
  | ca7286x40
  | ca7286x65
  | ca7290x5
  | ca6010x5v19651960
  | ca6010x5v2026236
  | ca6010x5x1
  | ca6054
  | ca7202x1
  | ca7254
  | ca7051x3v1998151
  | ca7051x3v20262319
  | ca6009x5
  | ca6052
  | ca6201x55
  | ca7051x1
  | ca7051x2
  | ca7051x5
  | ca7205
  | ca7263
  | ca7261
  | ca7262
  | ca7200
  | ca7201
  | ca7207
  | ca7221
  | ca7222
  | ca7223
  | ca7224
  | ca7225
  | ca7226
  | ca7204
  | ca7209
  | ca7271
  | ca7269
  | ca7204x1
  | ca7212
  | ca7204x3
  | ca7271x1
  | ca7272
  | ca7273
  | ca7204x4
  | ca7273x2
  | ca7274
  | ca7203x5v19819515
  | ca7203x5v19969401
  | ca7210
  | ca7211
  | ca7282x3
  | ca7267
  | ca7275
  | ca7276
  | ca7277
  | ca7279
  | ca7279x5
  | ca7279x6
  | ca19057
  | ca19058
  | ca19061
  | ca19064
  | ca19066x5
  | ca19087
  | ca19041x5
  | ca19052
  | ca19054
  | ca19071
  | ca19072
  | ca19073
  | ca19074
  | ca19088
  | ca19089
  | ca19090
  | ca19091
  | ca19092
  | ca19093
  | ca19081
  | ca19082
  | ca19083
  | ca19086
  | ca19084
  | ca19085
  | ca19850
  | ca19851
  | ca19852
  | ca19853v20232771
  | ca19853v20232772
  | ca19854
  | ca19551x3
  | ca19001
  | ca19009
  | ca19008
  | ca19006
  | ca19101
  | ca19109
  | ca19116
  | ca19117
  | ca19107
  | ca19108
  | ca19113
  | ca19114
  | ca19255
  | ca19131
  | ca19132
  | ca19133
  | ca19135
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .ca7286x30 => "7286.30"
  | .ca7286x31 => "7286.31"
  | .ca7286x32 => "7286.32"
  | .ca7286x33 => "7286.33"
  | .ca7286x34 => "7286.34"
  | .ca7286x35 => "7286.35"
  | .ca7286x36 => "7286.36"
  | .ca7286x37 => "7286.37"
  | .ca7286x38 => "7286.38"
  | .ca7286x40 => "7286.40"
  | .ca7286x65 => "7286.65"
  | .ca7290x5 => "7290.5"
  | .ca6010x5v19651960 => "CA:6010.5@RTC6010.5.19651960"
  | .ca6010x5v2026236 => "CA:6010.5@RTC6010.5.2026236"
  | .ca6010x5x1 => "6010.5.1"
  | .ca6054 => "6054"
  | .ca7202x1 => "7202.1"
  | .ca7254 => "7254"
  | .ca7051x3v1998151 => "CA:7051.3@RTC7051.3.1998151"
  | .ca7051x3v20262319 => "CA:7051.3@RTC7051.3.20262319"
  | .ca6009x5 => "6009.5"
  | .ca6052 => "6052"
  | .ca6201x55 => "6201.55"
  | .ca7051x1 => "7051.1"
  | .ca7051x2 => "7051.2"
  | .ca7051x5 => "7051.5"
  | .ca7205 => "7205"
  | .ca7263 => "7263"
  | .ca7261 => "7261"
  | .ca7262 => "7262"
  | .ca7200 => "7200"
  | .ca7201 => "7201"
  | .ca7207 => "7207"
  | .ca7221 => "7221"
  | .ca7222 => "7222"
  | .ca7223 => "7223"
  | .ca7224 => "7224"
  | .ca7225 => "7225"
  | .ca7226 => "7226"
  | .ca7204 => "7204"
  | .ca7209 => "7209"
  | .ca7271 => "7271"
  | .ca7269 => "7269"
  | .ca7204x1 => "7204.1"
  | .ca7212 => "7212"
  | .ca7204x3 => "7204.3"
  | .ca7271x1 => "7271.1"
  | .ca7272 => "7272"
  | .ca7273 => "7273"
  | .ca7204x4 => "7204.4"
  | .ca7273x2 => "7273.2"
  | .ca7274 => "7274"
  | .ca7203x5v19819515 => "CA:7203.5@RTC7203.5.19819515"
  | .ca7203x5v19969401 => "CA:7203.5@RTC7203.5.19969401"
  | .ca7210 => "7210"
  | .ca7211 => "7211"
  | .ca7282x3 => "7282.3"
  | .ca7267 => "7267"
  | .ca7275 => "7275"
  | .ca7276 => "7276"
  | .ca7277 => "7277"
  | .ca7279 => "7279"
  | .ca7279x5 => "7279.5"
  | .ca7279x6 => "7279.6"
  | .ca19057 => "19057"
  | .ca19058 => "19058"
  | .ca19061 => "19061"
  | .ca19064 => "19064"
  | .ca19066x5 => "19066.5"
  | .ca19087 => "19087"
  | .ca19041x5 => "19041.5"
  | .ca19052 => "19052"
  | .ca19054 => "19054"
  | .ca19071 => "19071"
  | .ca19072 => "19072"
  | .ca19073 => "19073"
  | .ca19074 => "19074"
  | .ca19088 => "19088"
  | .ca19089 => "19089"
  | .ca19090 => "19090"
  | .ca19091 => "19091"
  | .ca19092 => "19092"
  | .ca19093 => "19093"
  | .ca19081 => "19081"
  | .ca19082 => "19082"
  | .ca19083 => "19083"
  | .ca19086 => "19086"
  | .ca19084 => "19084"
  | .ca19085 => "19085"
  | .ca19850 => "19850"
  | .ca19851 => "19851"
  | .ca19852 => "19852"
  | .ca19853v20232771 => "CA:19853@RTC19853.20232771"
  | .ca19853v20232772 => "CA:19853@RTC19853.20232772"
  | .ca19854 => "19854"
  | .ca19551x3 => "19551.3"
  | .ca19001 => "19001"
  | .ca19009 => "19009"
  | .ca19008 => "19008"
  | .ca19006 => "19006"
  | .ca19101 => "19101"
  | .ca19109 => "19109"
  | .ca19116 => "19116"
  | .ca19117 => "19117"
  | .ca19107 => "19107"
  | .ca19108 => "19108"
  | .ca19113 => "19113"
  | .ca19114 => "19114"
  | .ca19255 => "19255"
  | .ca19131 => "19131"
  | .ca19132 => "19132"
  | .ca19133 => "19133"
  | .ca19135 => "19135"

def Code.words : Code → List String
  -- CA:7286.30@RTC7286.30.19924151
  | .ca7286x30 =>
    ["The Legislature hereby finds and declares that in the County of San Diego justice-related facilities are so inadequate as to significantly impede the administration of justice, that jail and court facilities are so overcrowded as to create a situation wherein persons who are a danger to society are required to be released into that society for lack of adequate facilities to house and prosecute them, and that law enforcement and crime prevention are so inadequately funded as to endanger the safety of persons and property in San Diego County. The Legislature further finds and declares that it is in the public interest to allow the voters to approve a special tax so that justice-related facility needs and law enforcement and crime prevention needs may be addressed in an expeditious and appropriate fashion."]
  -- CA:7286.31@RTC7286.31.19922591
  | .ca7286x31 =>
    ["(a) The board of supervisors of the County of San Diego, subject to the approval of the voters, may impose a tax rate of one-half of 1 percent under this chapter and Part 1.6 (commencing with Section 7251) of Division 2. Neither this chapter nor any ordinance or resolution approved pursuant to this chapter shall affect any tax otherwise authorized.",
    "(b) The combined rate of tax imposed in the County of San Diego by any public entity pursuant to Part 1.5 (commencing with Section 7200) or Part 1.6 (commencing with Section 7251) of Division 2, this chapter, and any other provision of law authorizing the imposition of local sales or transactions and use taxes shall not exceed 2.25 percent."]
  -- CA:7286.32@RTC7286.32.19922591
  | .ca7286x32 =>
    ["(a) A retail transactions and use tax ordinance applicable in the incorporated and unincorporated territory of the County of San Diego shall be adopted by the board of supervisors in accordance with Section 7286.31 and Part 1.6 (commencing with Section 7251) of Division 2, if the tax is approved by a two-thirds vote of the qualified voters of the county voting on the measure at a special election called for that purpose by the board. The election called by the board shall be held within the incorporated and unincorporated areas of the county. The tax ordinance shall take effect 48 hours subsequent to the closing time of the polls on the day of the election at which the proposition is adopted. The initial collection of the transactions and use tax shall take place in accordance with Section 7286.35.",
    "(b) Notwithstanding Section 7286.38 and subdivision (a) of this section, in the event voters approve a constitutional amendment permitting the imposition of a local special tax with the approval of a majority of the voters voting on the measure, the vote requirement for approval of the tax authorized by this act shall be a majority of voters voting on the measure."]
  -- CA:7286.33@RTC7286.33.19924152
  | .ca7286x33 =>
    ["The ordinance shall state the tax rate and may state a term during which the tax will be imposed. The ordinance shall state the appropriate requirements for voter approval pursuant to Section 7286.32. The ordinance may authorize the board of supervisors to reduce the tax rate to one-quarter of 1 percent at its discretion, if the board determines that revenue from the reduced rate would be sufficient to fund the justice-related facility obligations incurred in connection with this act."]
  -- CA:7286.34@RTC7286.34.19924153
  | .ca7286x34 =>
    ["The board of supervisors shall have sole discretion to determine the specific activities and projects financed with revenues generated by the tax. However, those activities and projects shall be limited to the provision, construction, and operation of justice-related facilities, the funding of law enforcement and crime prevention projects and activities, the funding of the costs incurred by the county to conduct the election authorized by Section 7286.32, and the cost of any legal actions incurred by the county related to the tax."]
  -- CA:7286.35@RTC7286.35.19922591
  | .ca7286x35 =>
    ["(a) Any transactions and use tax ordinance adopted pursuant to this article shall become operative on the first day of the first calendar quarter commencing more than 110 days after the ordinance takes effect.",
    "(b) Any reduction in the transactions and use tax rate authorized by the board of supervisors pursuant to Section 7286.33 shall become operative on the first day of the first calendar quarter beginning 110 days or more after the board’s action authorizing the reduction.",
    "(c) Prior to the operative date of the ordinance, the board of supervisors shall contract with the State Board of Equalization to perform all functions incident to the administration and operation of the ordinance."]
  -- CA:7286.36@RTC7286.36.19922591
  | .ca7286x36 =>
    ["Any action or proceeding wherein the validity of the adoption of the retail transactions and use tax ordinance provided for in this chapter or the issuance of any bonds thereunder or any of the proceedings in relation thereto is contested, questioned, or denied, shall be commenced pursuant to Chapter 9 (commencing with Section 860) of Title 10 of Part 2 of the Code of Civil Procedure. Otherwise, the tax, the bonds, and all proceedings in relation thereto, including the adoption and approval of the ordinance, shall be held to be valid and in every respect legal and uncontestable."]
  -- CA:7286.37@RTC7286.37.19922591
  | .ca7286x37 =>
    ["If any provision of this chapter or the application thereof to any person or circumstance is held invalid, that invalidity shall not affect other provisions or applications of the chapter which can be given effect without the invalid provision or application, and to this end the provisions of this chapter are severable."]
  -- CA:7286.38@RTC7286.38.19922591
  | .ca7286x38 =>
    ["The transactions and use tax authorized under this chapter constitutes a special tax that requires approval of two-thirds of the qualified electors pursuant to Section 4 of Article XIIIA of the California Constitution."]
  -- CA:7286.40@RTC7286.40.20172892
  | .ca7286x40 =>
    ["(a) The Legislature finds and declares that the transactions and use tax proposed to, and approved by, the voters of the County of Los Angeles on the March 7, 2017, ballot as Measure H was valid and authorized under Section 7285.5 and conforms to Part 1.6 (commencing with Section 7251), and continues to be valid and authorized. This subdivision is declarative of, and clarifies, existing law.",
    "(b) Pursuant to subdivision (a), the board shall enter into a contract with the County of Los Angeles to perform all functions incident to the administration and operation of the transactions and use tax ordinance described in subdivision (a) and shall collect the tax in all districts within the county where the aggregate tax is 0.25 percent or more below the limitation specified in Section 7251.1. The contract with the county shall comply with Section 7270, and shall ensure the collection of the tax commences on October 1, 2017."]
  -- CA:7286.65@RTC7286.65.20176531
  | .ca7286x65 =>
    ["(a) Upon the affirmative vote of two-thirds of the directors of the Peninsula Corridor Joint Powers Board, a joint powers authority formed pursuant to the Joint Exercise of Powers Act (Chapter 5 (commencing with Section 6500) of Division 7 of Title 1 of the Government Code), the board may, by resolution and consistent with subdivision (b), submit to the voters of the Counties of San Francisco, San Mateo, and Santa Clara a regional measure proposing only a retail transactions and use tax, at a rate not to exceed 0.125 percent and in accordance with the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251) of this code) and Article XIII C of the California Constitution, with net revenues from the tax to be used by the board for the operating and capital purposes of the Caltrain rail service.",
    "(b) The measure shall only be submitted to the voters upon approval by the boards of supervisors of the Counties of San Francisco, San Mateo, and Santa Clara, consistent with each county’s applicable procedures, and approval by the San Francisco Municipal Transportation Agency, the San Mateo County Transit District, and the Santa Clara Valley Transportation Authority by a majority vote of each transportation entity’s governing board.",
    "(c) The measure shall be approved if two-thirds of all of the voters voting on the measure approve it.",
    "(d) The board may impose a retail transactions and use tax pursuant to subdivision (a) that, in combination with all taxes imposed in accordance with the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), exceeds the limit established in Section 7251.1."]
  -- CA:7290.5@RTC7290.5.201975813
  | .ca7290x5 =>
    ["(a) (1) Upon meeting the requirements of subdivision (b), the Solano Transportation Improvement Agency, a local transportation authority so designated by the board of supervisors for the County of Solano pursuant to the Local Transportation Authority and Improvement Act (Division 19 (commencing with Section 180000) of the Public Utilities Code) and consistent with that act, may impose a transactions and use tax at a rate not to exceed 1 percent applicable to any one of the following areas:",
    "(A) The Cities of Benicia and Vallejo.",
    "(B) The Cities of Benicia and Vallejo and the entire unincorporated area of the County of Solano.",
    "(C) The Cities of Fairfield and Suisun.",
    "(D) The Cities of Fairfield and Suisun and the entire unincorporated area of the County of Solano.",
    "(2) The Solano Transportation Improvement Agency shall not impose multiple transactions and use taxes pursuant to this section on any city or the unincorporated area of the County of Solano.",
    "(b) Before imposing a transactions and use tax pursuant to this section, the Solano Transportation Improvement Agency shall meet all of the following requirements:",
    "(1) The Solano Transportation Improvement Agency shall adopt an ordinance proposing the transactions and use tax subject to any applicable voting approval requirement.",
    "(2) The ordinance proposing the transactions and use tax shall be submitted to the electorate and approved by the voters voting on the ordinance pursuant to Article XIIIC of the California Constitution.",
    "(3) The transactions and use tax shall conform to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)).",
    "(4) The Solano Transportation Improvement Agency shall determine the area, as described in paragraph (1) of subdivision (a), to which the tax would apply before the electors vote on the measure.",
    "(c) The revenues derived from the tax shall be spent within, or for the benefit of, the area to which the tax applies, and shall be spent only on transportation and transit infrastructure and services.",
    "(d) Any revenues derived from the tax shall supplement, and not supplant, other transportation and transit infrastructure and service revenues available to the area to which the tax applies."]
  -- CA:6010.5@RTC6010.5.19651960
  | .ca6010x5v19651960 =>
    ["For the purposes of this part, the place of the sale or purchase of tangible personal property is the place where the property is physically located at the time the act constituting the sale or purchase, as defined in this part, takes place."]
  -- CA:6010.5@RTC6010.5.2026236
  | .ca6010x5v2026236 =>
    ["(a) Subject to subdivision (b), for the purposes of this part, the place of the sale or purchase of tangible personal property is the place where the property is physically located at the time the act constituting the sale or purchase, as defined in this part, takes place.",
    "(b) (1) For a digital product transferred on tangible storage media, the place of the sale or purchase of that digital product shall be the place where the tangible storage media is physically located at the time the act constituting the sale or purchase takes place.",
    "(2) If the sale or purchase of a digital product that is not transferred on tangible storage media is an in-person sale or purchase at a location of the seller for which the seller is required to hold a seller’s permit pursuant to Section 6066, the place of the sale or purchase of the digital product transferred electronically or accessed remotely shall be the seller’s place of business in this state where the in-person sale or purchase occurred.",
    "(3) (A) If the sale or purchase of a digital product that is not transferred on tangible storage media is not an in-person sale or purchase, the place of the sale or purchase of a digital product transferred electronically or accessed remotely shall be deemed to be the purchaser’s known address in this state shown in the seller’s records maintained in good faith in the ordinary course of business.",
    "(B) If the purchaser provided more than one address to the seller during the consummation of the sale or purchase, the purchaser’s known address shall be determined from those addresses in this state in the following order of priority:",
    "(i) The purchaser’s billing address.",
    "(ii) The purchaser’s shipping or delivery address.",
    "(iii) The mailing address associated with the purchaser’s payment instrument.",
    "(iv) The purchaser’s mailing address.",
    "(C) If a purchaser does not provide an address to the seller during the consummation of the sale or purchase, the purchaser’s known address in this state shall be determined from the addresses in this state the purchaser previously provided to the seller in the following order of priority:",
    "(i) The purchaser’s most recent billing address.",
    "(ii) The purchaser’s most recent shipping or delivery address.",
    "(iii) The purchaser’s most recent mailing address associated with the purchaser’s payment instrument.",
    "(iv) The purchaser’s most recent mailing address.",
    "(4) If neither paragraph (2) or (3) apply, the place of the sale or purchase of a digital product transferred electronically or accessed remotely shall be deemed to be outside of this state.",
    "(c) The amendments made to this section by the act adding this subdivision shall become operative on January 1, 2027."]
  -- CA:6010.5.1@RTC6010.5.1.2026237
  | .ca6010x5x1 =>
    ["(a) The place of use of a digital product shall be the place where any right or power is exercised over the digital product. The right or power to remotely access a digital product is exercised at the place where the person accessing the digital product is located.",
    "(b) It shall be presumed that a digital product that was purchased outside of this state, as determined pursuant to Section 6010.5, and used in this state within 90 days from the date of sale or purchase was purchased for storage, use, or other consumption in this state.",
    "(c) This section shall become operative on January 1, 2027."]
  -- CA:6054@RTC6054.20262313
  | .ca6054 =>
    ["(a) A retailer is relieved from liability to pay sales tax or collect use tax on the sale or purchase of a digital product transferred electronically or accessed remotely if the place of the sale or purchase of the digital product was deemed to be outside of this state pursuant to Section 6010.5, and the retailer demonstrates to the satisfaction of the department that the retailer made a reasonable effort to obtain accurate and complete address information from the purchaser.",
    "(b) This section shall become operative on January 1, 2027."]
  -- CA:7202.1@RTC7202.1.20262320
  | .ca7202x1 =>
    ["(a) For the purposes of a tax adopted under this part, any retail sale of a digital product transferred electronically or accessed remotely is subject to the sourcing rule established pursuant to subdivision (b) of Section 6010.5.",
    "(b) This section shall become operative on January 1, 2027."]
  -- CA:7254@RTC7254.20262321
  | .ca7254 =>
    ["(a) For the purposes of a tax adopted under this part, any retail sale of a digital product transferred electronically or accessed remotely is subject to the sourcing rule established pursuant to subdivision (b) of Section 6010.5.",
    "(b) The section shall become operative on January 1, 2027."]
  -- CA:7051.3@RTC7051.3.1998151
  | .ca7051x3v1998151 =>
    ["(a) “Use tax direct payment permit” means a permit issued by the board that allows a taxpayer to self-assess and pay state and local use tax under Part 1 (commencing with Section 6001), Part 1.5 (commencing with Section 7200), and if otherwise applicable, Part 1.6 (commencing with Section 7251), and Part 1.7 (commencing with Section 7280) directly to the board.",
    "(b) Every person seeking to pay use taxes directly to the board shall file an application for a use tax direct payment permit. An application for a use tax direct payment permit shall be made upon a form prescribed by the board and shall set forth the name under which the applicant transacts or intends to transact business, the location of the place or places of business where the applicant intends to make direct payment of use tax, and any other information that the board may require. An applicant for a use tax direct payment permit may register as a place to make direct payment of use tax, any of the places of business in this state that the applicant expects to be a place of first use for purchases subject to use tax, in accordance with the requirements of subdivision (d). The application shall be signed by the owner, if a natural person; in the case of an association or partnership, by a member or partner; and in the case of a corporation, by an executive officer or some person specifically authorized by the corporation to sign the application.",
    "(c) Pursuant to an application, a use tax direct payment permit shall be issued to any person who meets all of the following conditions:",
    "(1) The applicant agrees to self-assess and pay directly to the board any use tax liability incurred under this section.",
    "(2) The applicant certifies to the board either of the following:",
    "(A) The applicant is the purchaser for its own use or is the lessee of tangible personal property at a cost of five hundred thousand dollars ($500,000) or more in the aggregate, during the calendar year immediately preceding the application for the permit.",
    "(B) The applicant is a county, city, city and county, or redevelopment agency.",
    "(d) Any person who holds a valid use tax direct payment permit shall self-assess and pay directly to the board use taxes due under this part, Part 1.5 (commencing with Section 7200), and if otherwise applicable, Part 1.6 (commencing with Section 7251), and Part 1.7 (commencing with Section 7280) for all purchases subject to use tax for which a use tax direct payment exemption certificate was issued, and shall report on the tax return required to be filed by Section 6452, the amount of local use tax applicable to each county, city, city and county, or redevelopment agency in which the first “use,” as defined in Section 6009, occurs.",
    "(e) The board shall allow any holder of a use tax direct payment permit to issue a use tax direct payment certificate to any registered retailer or seller subject to all of the following:",
    "(1) The use tax direct payment certificate shall be in a form prescribed by the board, and shall be signed by, and bear the name, address, and permit number of, the holder of the use tax direct payment permit.",
    "(2) Once a use tax direct payment certificate has been issued by a holder of a use tax direct payment permit, it shall remain effective until revised or withdrawn by the holder of the permit or until the retailer or seller has received actual notice that the permit has been revoked by the board.",
    "(3) A use tax direct payment certificate relieves a person selling property from the duty of collecting use tax only if taken in good faith from a person who holds a use tax direct payment permit. A purchaser who issues a use tax direct payment certificate that is accepted in good faith by a seller or retailer of tangible personal property shall be the sole person liable for any sales tax and related interest and penalties with respect to any transaction that is subsequently determined by the board to be subject to sales tax and not use tax.",
    "(4) Any person who holds a use tax direct payment permit and gives a use tax direct payment certificate to a seller or retailer shall, in addition to any applicable use tax liabilities, be subject to the same penalty provisions that apply to a seller or retailer.",
    "(f) It is the intent of the Legislature that the board administer this part in a manner which assures that local use tax be received by the county, city, city and county, or redevelopment agency where the first use occurs."]
  -- CA:7051.3@RTC7051.3.20262319
  | .ca7051x3v20262319 =>
    ["(a) “Use tax direct payment permit” means a permit issued by the department that allows a taxpayer to self-assess and pay state and local use tax under Part 1 (commencing with Section 6001), Part 1.5 (commencing with Section 7200), and if otherwise applicable, Part 1.6 (commencing with Section 7251), and Part 1.7 (commencing with Section 7280) directly to the department.",
    "(b) (1) (A) Every person seeking to pay use taxes directly to the department shall file an application for a use tax direct payment permit. An application for a use tax direct payment permit shall be made upon a form prescribed by the department and shall set forth the name under which the applicant transacts or intends to transact business, the location of the place or places of business where the applicant intends to make direct payment of use tax, and any other information that the department may require.",
    "(B) (i) Except as provided in clause (ii), an applicant for a use tax direct payment permit may register as a place to make direct payment of use tax any of the places of business in this state that the applicant expects to be a place of first use for purchases subject to use tax in accordance with the requirements of subdivision (e).",
    "(ii) An applicant for a use tax direct payment permit who is required to pay use tax directly to the department pursuant to Section 6052 or Section 6201.55 shall register as a place to make direct payment of use tax any of the places of business in this state that the applicant expects to be a place of first use for purchases of digital products transferred electronically or accessed remotely that are subject to use tax in accordance with the requirements of subdivision (e).",
    "(2) The application described in paragraph (1) shall be signed pursuant to the following:",
    "(A) If the owner of the taxpayer is a natural person, the owner shall sign the application.",
    "(B) If the taxpayer is an association or partnership, a member or partner shall sign the application.",
    "(C) If the taxpayer is a corporation, an executive officer or a person specifically authorized by the corporation shall sign the application.",
    "(c) Pursuant to an application, a use tax direct payment permit shall be issued to any person who meets both of the following conditions:",
    "(1) The applicant agrees to self-assess and pay directly to the department any use tax liability incurred under this section.",
    "(2) The applicant certifies to the department either of the following:",
    "(A) The applicant is the purchaser for its own use or is the lessee of tangible personal property at a cost of five hundred thousand dollars ($500,000) or more in the aggregate, during the calendar year immediately preceding the application for the permit.",
    "(B) The applicant is a county, city, or city and county.",
    "(d) A use tax direct payment permit shall be issued to any person required to pay use tax directly to the department on purchases of digital products transferred electronically or accessed remotely pursuant to Section 6052 or 6201.55 for a period of 12 months.",
    "(e) (1) Any person who holds a valid use tax direct payment permit shall self-assess and pay directly to the department use taxes due under this part, Part 1.5 (commencing with Section 7200), and if otherwise applicable, Part 1.6 (commencing with Section 7251), and Part 1.7 (commencing with Section 7280) for all purchases subject to use tax for which a use tax direct payment exemption certificate was issued, and shall report on the tax return required to be filed by Section 6452, the amount of local use tax applicable to each county, city, or city and county in which the first “use,” as defined in Section 6009, occurs.",
    "(2) A person required to pay use tax directly to the department on purchases of digital products pursuant to Section 6052 or 6201.55 shall issue an exemption certificate to a retailer of digital products transferred electronically or accessed remotely.",
    "(f) The department shall allow any holder of a use tax direct payment permit to issue a use tax direct payment certificate to any registered retailer or seller subject to all of the following:",
    "(1) The use tax direct payment certificate shall be in a form prescribed by the department and shall be signed by, and bear the name, address, and permit number of, the holder of the use tax direct payment permit.",
    "(2) Once a use tax direct payment certificate has been issued by a holder of a use tax direct payment permit, it shall remain effective until revised or withdrawn by the holder of the permit or until the retailer or seller has received actual notice that the permit has been revoked by the department.",
    "(3) A use tax direct payment certificate relieves a person selling property from the duty of collecting use tax only if taken in good faith from a person who holds a use tax direct payment permit. A purchaser who issues a use tax direct payment certificate that is accepted in good faith by a seller or retailer of tangible personal property shall be the sole person liable for any sales tax and related interest and penalties with respect to any transaction that is subsequently determined by the department to be subject to sales tax and not use tax.",
    "(4) Any person who holds a use tax direct payment permit and gives a use tax direct payment certificate to a seller or retailer shall, in addition to any applicable use tax liabilities, be subject to the same penalty provisions that apply to a seller or retailer.",
    "(g) It is the intent of the Legislature that the department administer this part in a manner that assures that local use tax will be received by the county, city, or city and county where the first use occurs.",
    "(h) The amendments made to this section by the act adding this subdivision shall become operative on January 1, 2027."]
  -- CA:6009.5@RTC6009.5.2026234
  | .ca6009x5 =>
    ["(a) For purposes of the use tax liability imposed pursuant to Sections 6052 and 6201.55, “storage” and “use” do not include the keeping, retaining, or exercising of any right or power over a digital product for the purpose of installing or deploying the digital product for use thereafter solely outside the state.",
    "(b) This section shall become operative on January 1, 2027."]
  -- CA:6052@RTC6052.20262312
  | .ca6052 =>
    ["(a) Notwithstanding Section 6010.5, and except as provided in subdivision (c), a retailer is relieved from liability to pay sales tax on the sale or purchase of a digital product that is transferred electronically or accessed remotely if the following applies, unless the purchaser is an insurer, as defined in Section 28 of Article XIII of the California Constitution:",
    "(1) (A) The gross receipts from the sale of digital products by a retailer to a purchaser that are transferred electronically or accessed remotely exceed five million dollars ($5,000,000) in the aggregate in the current calendar year, or, beginning January 1, 2028, in the current or the preceding calendar year.",
    "(B) The purchaser shall become liable for the use tax pursuant to subdivision (b) on the transaction that caused the retailer to exceed the threshold specified in subparagraph (A) and any adjustments made pursuant to paragraph (2).",
    "(2) (A) On or before October 1, 2031, and every five years thereafter, the department shall multiply the amount specified in subparagraph (A) of paragraph (1) by the percentage increase in the California Consumer Price Index for All Urban Consumers between October 1, 2026, and the date of the calculation required by this subparagraph, and the result shall be rounded to the nearest one million dollars ($1,000,000) and shall be the applicable amount for the succeeding calendar year.",
    "(B) The applicable amount computed pursuant to subparagraph (A) shall be operative beginning January 1 of the succeeding calendar year, and four years thereafter, as an adjustment of the amount specified in subparagraph (A) of paragraph (1).",
    "(b) If a retailer is relieved from liability to pay sales tax pursuant to subdivision (a), the purchaser is liable for the use tax and shall self-assess and pay directly to the department taxes due under this part, Part 1.5 (commencing with Section 7200), and, if otherwise applicable, Part 1.6 (commencing with Section 7251) and Part 1.7 (commencing with Section 7280) on the transaction that caused the retailer to exceed the threshold specified in subparagraph (A) of paragraph (1) of subdivision (a) and any adjustments made pursuant to paragraph (2) of subdivision (a).",
    "(c) (1) If the department determines that it is necessary for the efficient administration of this part, the department may waive the requirement for the purchaser to self-assess and pay taxes due directly to the department under subdivision (b), and the retailer shall be liable to pay the sales tax if the purchaser submits to the department a request for waiver in a form and manner prescribed by the department that includes all the places of business where the applicant expects to be a place of first use for purchases of digital products subject to subdivision (a).",
    "(2) A purchaser that submits a request for waiver to the department under paragraph (1) shall also submit to the retailer all places of business where the purchaser expects to be a place of first use, which shall be considered the place of sale for purposes of the sales tax.",
    "(d) A purchaser that is required to pay use taxes to the department under subdivision (b) shall obtain a use tax direct payment permit pursuant to the procedures provided in Section 7051.3.",
    "(e) This section shall become operative on January 1, 2027."]
  -- CA:6201.55@RTC6201.55.20262314
  | .ca6201x55 =>
    ["(a) Notwithstanding Section 6010.5 and except as provided in subdivision (c), a retailer is relieved of the obligation to collect use tax on the sale or purchase of a digital product that is transferred electronically or accessed remotely if the following applies:",
    "(1) (A) The sales price of digital products purchased by a purchaser from a retailer that are transferred electronically or accessed remotely exceeds five million dollars ($5,000,000) in the aggregate in the current calendar year, or beginning January 1, 2028, in the current or the preceding calendar year.",
    "(B) The purchaser shall be responsible for reporting and paying the use tax to the department pursuant to subdivision (b) on the transaction that caused the purchaser to exceed the threshold specified in subparagraph (A) and any adjustments made pursuant to paragraph (2).",
    "(2) (A) On or before October 1, 2031, and every five years thereafter, the department shall multiply the amount specified in subparagraph (A) of paragraph (1) by the percentage increase in the California Consumer Price Index for All Urban Consumers between October 1, 2026, and the date of the calculation required by this subparagraph, and the result shall be rounded to the nearest one million dollars ($1,000,000) and shall be the applicable amount for the succeeding calendar year.",
    "(B) The applicable amount computed pursuant to subparagraph (A) shall be operative beginning January 1 of the succeeding calendar year, and four years thereafter, as an adjustment of the amount specified in subparagraph (A) of paragraph (1).",
    "(b) If a retailer is relieved from the obligation to collect use tax pursuant to subdivision (a), the purchaser shall self-assess and pay directly to the department taxes due under this part, Part 1.5 (commencing with Section 7200), and, if otherwise applicable, Part 1.6 (commencing with Section 7251) and Part 1.7 (commencing with Section 7280) on the transaction that caused the purchaser to exceed the threshold specified in subparagraph (A) of paragraph (1) of subdivision (a) and any adjustments made pursuant to paragraph (2) of subdivision (a).",
    "(c) (1) If the department determines that it is necessary for the efficient administration of this part, the department may waive the requirement for the purchaser to self-assess and pay taxes due directly to the department under subdivision (b), and the retailer shall have an obligation to collect the use tax if the purchaser submits to the department a request for waiver in a form and manner prescribed by the department that includes all the places of business where the applicant expects to be a place of first use for purchases of digital products subject to subdivision (a).",
    "(2) A purchaser that submits a request for waiver to the department under paragraph (1) shall also submit to the retailer all places of business where the purchaser expects to be a place of first use, which shall be considered the place of use for purposes of the use tax.",
    "(d) A purchaser that is required to pay taxes to the department under subdivision (b) shall obtain a use tax direct payment permit pursuant to the procedures provided in Section 7051.3.",
    "(e) This section shall become operative on January 1, 2027."]
  -- CA:7051.1@RTC7051.1.198513433
  | .ca7051x1 =>
    ["The board may adopt rules and regulations which provide for the issuance of a permit to a person who holds a valid seller’s permit which allows the purchase of tangible personal property without payment by the retailer of the tax imposed under this part and any reimbursement of the sales tax to the retailer by that person, if all of the following conditions are met:",
    "(a) That person agrees to report and pay the retailer’s tax liability directly to the board.",
    "(b) The board determines that such a direct payment permit will facilitate the collection of the tax imposed under this part.",
    "(c) The board determines that the issuance of a direct payment permit is to the mutual convenience of the board, the person to whom the direct payment permit is issued, and the retailers whose tax liability will be reported and paid by that person.",
    "(d) The board determines that the issuance of a direct payment permit will not result in a tax loss either in total or on a cash flow basis. To ensure against a potential cash flow loss, the board may accelerate by not more than 10 days the prepayment due dates of a person.",
    "(e) Any person who is issued a direct payment permit shall include with each tax return required to be filed under this part a schedule upon which all local sales and use tax, and any applicable district transactions and use tax, reported on the return as provided in subdivision (a) is allocated to the cities, counties, city and county, redevelopment agencies, and districts to which the tax would have been allocated if it had been reported and paid by the retailers."]
  -- CA:7051.2@RTC7051.2.198513434
  | .ca7051x2 =>
    ["(a) If a holder of a direct payment permit issued by the board pursuant to Section 7051.1 gives an exemption certificate to a retailer for the purpose of paying that retailer’s tax liability to the board, and fails or refuses to pay that retailer’s tax liability to the board on a timely basis, then in addition to that retailer’s tax liability, the direct payment permitholder shall be subject to the same penalty provisions that would apply if that permit holder was the retailer.",
    "(b) If a holder of a direct payment permit issued by the board pursuant to Section 7051.1 does not properly allocate a retailer’s local sales and use tax liability, or that retailer’s district transactions and use tax liability, if applicable, to the cities, counties, city and county, redevelopment agencies, and districts to which those taxes would have been allocated if properly reported by that retailer, then the direct payment permitholder shall be liable to the state for a penalty of 10 percent of the amount of that retailer’s tax liability not properly allocated by the direct payment permitholder for improper allocation due to negligence or intentional disregard of the law."]
  -- CA:7051.5@RTC7051.5.19721351
  | .ca7051x5 =>
    ["The board shall prescribe rules and regulations respecting retail grocers who sell both taxable items and exempt food items to provide one or more methods whereby they may report their sales tax liabilities in as simplified a manner as is consistent with law. Such rules and regulations shall be applied equally to all grocers who report their sales tax liabilities thereunder."]
  -- CA:7205@RTC7205.20053912
  | .ca7205 =>
    ["(a) For the purpose of a sales tax imposed by an ordinance adopted pursuant to this part, all retail sales are consummated at the place of business of the retailer unless the tangible personal property sold is delivered by the retailer or his or her agent to an out-of-state destination or to a common carrier for delivery to an out-of-state destination. The gross receipts from those sales shall include delivery charges, when those charges are subject to the state sales and use tax, regardless of the place to which delivery is made.",
    "(b) (1) In the event a retailer has no permanent place of business in the state or has more than one place of business, the place or places at which the retail sales are consummated for the purpose of a sales tax imposed by an ordinance adopted pursuant to this part shall, subject to paragraph (2), be determined under rules and regulations to be prescribed and adopted by the board.",
    "(2) In the case of a sale of jet fuel, the place at which the retail sale of that jet fuel is consummated for the purpose of a sales tax imposed by an ordinance adopted pursuant to this part is the point of the delivery of that jet fuel to the aircraft."]
  -- CA:7263@RTC7263.196924
  | .ca7263 =>
    ["For the purposes of a transactions tax imposed by an ordinance adopted pursuant to this part, all retail transactions are consummated at the place of business of the retailer unless the tangible personal property sold is delivered by the retailer or his agent to an out-of-state destination or to a common carrier for delivery to an out-of-state destination. The gross receipts from such sales shall include delivery charges, when such charges are subject to the state sales and use tax, regardless of the place to which delivery is made. In the event a retailer has no permanent place of business in the state or has more than one place of business, the place or places at which the retail sales are consummated for the purpose of a transactions tax imposed by an ordinance adopted pursuant to this part shall be determined under rules and regulations to be prescribed and adopted by the board."]
  -- CA:7261@RTC7261.20127391
  | .ca7261 =>
    ["The transactions tax portion of any transactions and use taxes ordinance adopted under this part shall be imposed for the privilege of selling tangible personal property at retail, and shall include provisions in substance as follows:",
    "(a) A provision imposing a tax for the privilege of selling tangible personal property at retail upon every retailer in the district at a rate of one-eighth of 1 percent, or a multiple thereof, of the gross receipts of the retailer from the sale of all tangible personal property sold by that person at retail in the district.",
    "(b) Provisions identical to those contained in Part 1 (commencing with Section 6001), insofar as they relate to sales taxes and are not inconsistent with this part, except that the name of the district as the taxing agency shall be substituted for that of the state and that an additional transactor’s permit shall not be required if a seller’s permit has been or is issued to the transactor under Section 6067.",
    "(c) A provision that all amendments subsequent to the effective date of this part to Part 1 (commencing with Section 6001) relating to sales tax and not inconsistent with this part shall automatically become a part of the transactions and use taxes ordinance. However, no amendment shall operate so as to affect the rate of tax imposed by the district’s board.",
    "(d) A provision that the amount subject to tax shall not include the amount of sales tax or use tax imposed by the State of California or by any city, city and county, or county pursuant to the Bradley-Burns Uniform Local Sales and Use Tax Law, or the amount of any state-administered transactions or use tax.",
    "(e) A provision that there are exempted from the tax the gross receipts from the sale of tangible personal property, other than fuel or petroleum products, to operators of aircraft to be used or consumed principally outside the county in which the sale is made and directly and exclusively in the use of the aircraft as common carriers of persons or property under the authority of the laws of this state, the United States, or any foreign government.",
    "(f) A provision that sales of property to be used outside the district which are shipped to a point outside the district, pursuant to the contract of sale, by delivery to that point by the retailer or his or her agent, or by delivery by the retailer to a carrier for shipment to a consignee at such point, are exempt from the tax.",
    "For purposes of this section, “delivery” of vehicles subject to registration pursuant to Chapter 1 (commencing with Section 4000) of Division 3 of the Vehicle Code, aircraft licensed in compliance with Section 21411 of the Public Utilities Code, and undocumented vessels registered under Division 3.5 (commencing with Section 9840) of the Vehicle Code shall be satisfied by registration to an out-of-district address and by a declaration under penalty of perjury, signed by the buyer, stating that the address is, in fact, his or her principal place of residence.",
    "“Delivery” of commercial vehicles shall be satisfied by registration to a place of business out of district and a declaration under penalty of perjury, signed by the buyer, that the vehicle will be operated from that address.",
    "(g) A provision that the sale of tangible personal property is exempt from tax if the seller is obligated to furnish the property for a fixed price pursuant to a contract entered into prior to the operative date of the ordinance. A lease of tangible personal property which is a continuing sale of that property is exempt from tax for any period of time for which the lessor is obligated to lease the property for an amount fixed by the lease prior to the operative date of the ordinance. For the purposes of this subdivision, the sale or lease of tangible personal property shall be deemed not to be obligated pursuant to a contract or lease for any period of time for which any party to the contract or lease has the unconditional right to terminate the contract or lease upon notice, whether or not that right is exercised."]
  -- CA:7262@RTC7262.20193410
  | .ca7262 =>
    ["The use tax portion of any transactions and use tax ordinance adopted under this part shall impose a complementary tax upon the storage, use, or other consumption in the district of tangible personal property purchased from any retailer for storage, use, or other consumption in the district. The tax shall be at a rate of one-eighth of 1 percent, or a multiple thereof, of the sales price of the property whose storage, use, or other consumption is subject to the tax, and the ordinance shall include provisions in substance as follows:",
    "(a) Provisions identical to those contained in Part 1 (commencing with Section 6001), insofar as they relate to use taxes and are not inconsistent with this part, except that the name of the district as the taxing agency shall be substituted for that of the state. The name of the district shall be substituted for the word “state” in the phrase “retailer engaged in business in this state” in Section 6203 and in the definition of that phrase.",
    "The following additional provisions shall be included:",
    "(1) “A retailer engaged in business in the district” shall also include any retailer that, in the preceding calendar year or the current calendar year, has total combined sales of tangible personal property in this state or for delivery in the state by the retailer and all persons related to the retailer that exceeds five hundred thousand dollars ($500,000). For purposes of this section, a person is related to another person if both persons are related to each other pursuant to Section 267(b) of the Internal Revenue Code and the regulations thereunder.",
    "(2) Except as provided in paragraph (3), a retailer engaged in business in the district shall not be required to collect use tax from the purchaser of tangible personal property, unless the retailer ships or delivers the property into the district or participates within the district in making the sale of the property, including, but not limited to, soliciting or receiving the order, either directly or indirectly, at a place of business of the retailer in the district or through any representative, agent, canvasser, solicitor, subsidiary, or person in the district under the authority of the retailer.",
    "(3) “A retailer engaged in business in the district” shall also include any retailer of any of the following: vehicles subject to registration pursuant to Chapter 1 (commencing with Section 4000) of Division 3 of the Vehicle Code, aircraft licensed in compliance with Section 21411 of the Public Utilities Code, or undocumented vessels registered under Division 3.5 (commencing with Section 9840) of the Vehicle Code. That retailer shall be required to collect use tax from any purchaser who registers or licenses the vehicle, vessel, or aircraft at an address in the district.",
    "(b) A provision that all amendments to the provisions of Part 1 (commencing with Section 6001) relating to the use tax and not inconsistent with this part shall automatically become a part of the ordinance. However, no amendment shall operate so as to affect the rate of tax imposed by the district’s board.",
    "(c) A provision that the amount subject to tax shall not include the amount of any sales tax or use tax imposed by the State of California or by any city, city and county, or county pursuant to the Bradley-Burns Uniform Local Sales and Use Tax Law (Part 1.5 (commencing with Section 7200)) or the amount of any state-administered transactions or use tax.",
    "(d) A provision that any person subject to a use tax under an ordinance adopted pursuant to this part shall be entitled to credit against that tax or any transactions tax, or to reimbursement for a transactions tax, paid to a district or retailer in a district imposing a transactions and use tax pursuant to this part.",
    "(e) A provision that, in addition to the exemptions provided in Sections 6366 and 6366.1, the storage, use, or other consumption of tangible personal property, other than fuel or petroleum products, purchased by operators of aircraft, and used or consumed by the operators directly and exclusively in the use of the aircraft as common carriers of persons or property for hire or compensation under a certificate of public convenience and necessity issued pursuant to the laws of this state, the United States, or any foreign government, is exempt from the use tax.",
    "(f) A provision that the storage, use, or other consumption in the district of tangible personal property is exempt from the tax if the purchaser is obligated to purchase the property for a fixed price pursuant to a contract entered into prior to the operative date of the ordinance. The possession of, or the exercise of any right or power over, tangible personal property under a lease which is a continuing purchase of the property is exempt from tax for any period of time for which the lessee is obligated to lease the property for an amount fixed by a lease entered into prior to the operative date of the ordinance. For purposes of this subdivision, the storage, use, or other consumption of, or possession of, or exercise of any right or power over, tangible personal property shall be deemed not to be obligated pursuant to a contract or lease for any period of time for which any party to the contract or lease has the unconditional right to terminate the contract or lease upon notice, whether or not the right is exercised.",
    "(g) Any provision in an ordinance that is required to be included pursuant to paragraph (1) of subdivision (a) shall become operative on April 25, 2019."]
  -- CA:7200@RTC7200.19551311
  | .ca7200 =>
    ["This part is known and may be cited as the “Bradley-Burns Uniform Local Sales and Use Tax Law.”"]
  -- CA:7201@RTC7201.19551311
  | .ca7201 =>
    ["Any county may by action of its board of supervisors adopt a sales and use tax in accordance with the provisions of this part."]
  -- CA:7207@RTC7207.19551311
  | .ca7207 =>
    ["Nothing in this part shall require or be construed to require any city, county, or city and county, to impose any sales or use taxes or to increase any sales or use taxes."]
  -- CA:7221@RTC7221.19977024
  | .ca7221 =>
    ["This chapter shall be known and may be cited as the Bradley-Burns Bill of Rights."]
  -- CA:7222@RTC7222.19977024
  | .ca7222 =>
    ["For purposes of this chapter:",
    "(a) “Contract” means any agreement for state administration of local sales and use taxes.",
    "(b) “Local jurisdiction” means any local agency authorized to impose a tax under this part or in conformity with this part.",
    "(c) “Local tax” means any tax imposed by a local jurisdiction under this part or any tax imposed in conformity with this part."]
  -- CA:7223@RTC7223.19977024
  | .ca7223 =>
    ["The Legislature finds and declares all of the following:",
    "(a) Each local jurisdiction that has a contract with the board has the right to depend on the board’s staff to provide informative and responsive services to help local jurisdictions understand the local sales and use tax laws administered by the board.",
    "(b) Local jurisdictions have the right to receive and the board has an obligation to provide open, uniform, and consistent administration of the local taxes in order that local jurisdictions may perform competent audit oversight and accountability of those revenues on their own behalf."]
  -- CA:7224@RTC7224.19977024
  | .ca7224 =>
    ["Each local jurisdiction has the right to have the law administered in a uniform manner."]
  -- CA:7225@RTC7225.19977024
  | .ca7225 =>
    ["Each local jurisdiction has the right to rely on the board’s written information and answers to questions. Each local jurisdiction has the right to prompt and accurate responses from the board or its staff. Each local jurisdiction has the right to a written response to questions, and resolution of, any inquiry submitted in writing to the board."]
  -- CA:7226@RTC7226.19977024
  | .ca7226 =>
    ["In addition to any charges imposed by the board pursuant to Section 7204.3, the board shall charge local jurisdictions for the costs of the board’s services as required by this act. Any amount charged by the board pursuant to this section shall be deducted from those revenues collected by the board on behalf of local jurisdictions."]
  -- CA:7204@RTC7204.19819516
  | .ca7204 =>
    ["All sales and use taxes collected by the State Board of Equalization pursuant to contract with any city, city and county, redevelopment agency, or county shall be transmitted by the board to such city, city and county, redevelopment agency, or county periodically as promptly as feasible. The transmittals required under this section shall be made at least twice in each calendar quarter."]
  -- CA:7209@RTC7209.19591785
  | .ca7209 =>
    ["The board may redistribute tax, penalty and interest distributed to a county or city other than the county or city entitled thereto but such redistribution shall not be made as to amounts originally distributed earlier than two quarterly periods prior to the quarterly period in which the board obtains knowledge of the improper distribution."]
  -- CA:7271@RTC7271.196924
  | .ca7271 =>
    ["All transactions and use taxes collected by the board pursuant to contract with the district shall be transmitted by the board to the district periodically as promptly as feasible. The transmittals shall be made at least twice in each calendar quarter."]
  -- CA:7269@RTC7269.200734225
  | .ca7269 =>
    ["The board may redistribute tax, penalty, or interest distributed to a district other than the district entitled thereto, but such redistribution shall not be made as to amounts originally distributed earlier than two quarterly periods prior to the quarterly period in which the board obtains knowledge of the improper distribution."]
  -- CA:7204.1@RTC7204.1.19928024
  | .ca7204x1 =>
    ["(a) For purposes of this section:",
    "(1) “Local agency” means a city, county, city and county, or redevelopment agency.",
    "(2) “Quarterly taxes” means the total amount of sales and use taxes transmitted by the board to a local agency for a calendar quarter.",
    "(3) “Refund” means the amount of sales and use taxes deducted by the board from a local agency’s quarterly taxes in order to pay the local agency’s share of a sales and use tax refund due to one taxpayer.",
    "(4) “Offset portion” means, except as provided in subdivision (d), that portion of the refund which exceeds the greater of fifty thousand dollars ($50,000) or 20 percent of the local agency’s quarterly taxes.",
    "(b) Except as provided in subdivision (c), if the board has deducted a refund from a local agency’s quarterly taxes which includes an offset portion, then the following provisions apply:",
    "(1) Within three months after the board has deducted an offset portion, the local agency may request the board to transmit the offset portion to the local agency.",
    "(2) As promptly as feasible after the board receives the local agency’s request, the board shall transmit to the local agency the offset portion as part of the board’s periodic transmittal of sales and use taxes.",
    "(3) The board shall thereafter deduct a pro rata share of the offset portion from future transmittals of sales and use taxes to the local agency over a period to be determined by the board, but not less than two calendar quarters and not more than eight calendar quarters, until the entire amount of the offset portion has been deducted.",
    "(c) The board shall not transmit the offset portion of the refund to the local agency if that transmittal would reduce or delay either the board’s payment of the refund to the taxpayer or the board’s periodic transmittals of sales and use taxes to other local agencies.",
    "(d) Notwithstanding any other provision, past, present, or future refunds required to be made by a local agency as a result of the California Court of Appeal decision in Aerospace Corporation v. State Board of Equalization, 218 Cal. App. 3d 1300, may, at the discretion of the local agency, be made pursuant to the following provisions:",
    "(1) “Local agency” means a city, county, city and county, redevelopment agency, or a local agency that has imposed a transactions and use tax pursuant to or in accordance with Part 1.6 (commencing with Section 7251) and that has contracted with the board to administer the taxes imposed under this part.",
    "(2) “Offset portion” means, for purposes of this subdivision, that portion of the refund which is required as a result of the court’s decision in Aerospace Corporation v. State Board of Equalization.",
    "(3) All refunds associated with the Aerospace Corporation case shall be aggregated so that any local agency required to make those refunds will do so on the basis of aggregate claims rather than individual claims.",
    "(4) The State Board of Equalization shall make the refund payments required pursuant to this court case from the Local Sales Tax Offset Fund, which is hereby created, as follows:",
    "(A) Present and future refunds shall be made from the Local Sales Tax Offset Fund.",
    "(B) Amounts equivalent to past refund payments that have been deducted from a local jurisdiction’s sales and use tax and transactions and use tax transmittals prior to the effective date of this act shall be paid to the affected local jurisdiction from the Local Sales Tax Offset Fund.",
    "(5) Notwithstanding Section 13340 of the Government Code, the Local Sales Tax Offset Fund is continuously appropriated without regard to fiscal years for the payment of refunds required by this paragraph. The fund may borrow moneys utilizing any financing vehicle deemed appropriate by the Treasurer, at the pooled money investment rate, in order to pay the refunds required by this paragraph. These refund payments shall be repaid to the Local Sales Tax Offset Fund by local agencies, with interest at the pooled money investment rate, not to exceed the rate paid by the state on funds borrowed by the Local Sales Tax Offset Fund for purposes of making the required refunds. Repayment of each local agency’s share of the refund amount shall be made by local agencies through equal quarterly deductions from each local agency’s sales and use taxes and transactions and use taxes prior to the transmittal of those taxes to those local agencies over the succeeding 10 years.",
    "(6) A local agency may fulfill its refund obligation resulting from the Aerospace Corporation case in any of the following manners:",
    "(A) Pursuant to the offset provisions provided by this section.",
    "(B) Pursuant to the funding or refunding of outstanding indebtedness as set forth in Section 53550 of the Government Code.",
    "(C) In any manner deemed appropriate by the local agency in accordance with existing law.",
    "A local agency shall notify the State Board of Equalization of the manner in which the local agency intends to fulfill its refund obligation."]
  -- CA:7212@RTC7212.19819518
  | .ca7212 =>
    ["Any redevelopment agency adopting a sales and use tax ordinance pursuant to Section 7202.6 shall pay to the board its costs of preparation to administer and operate the sales and use tax ordinance. The agency shall pay such costs monthly as incurred and billed by the board. The costs include all preparatory costs, including costs of developing procedures, programming for data processing, developing and adopting appropriate regulations, designing and printing of forms, developing instructions for the board’s staff and for taxpayers, and other necessary preparatory costs which shall include the board’s direct and indirect costs as specified by Section 11256 of the Government Code. Any disputes as to the amount of preparatory costs incurred shall be resolved by the Director of Finance, and his decision shall be final. The maximum amount of all preparatory costs to be paid by the district shall not, in any event, exceed five hundred seventy thousand dollars ($570,000). If for any reason the ordinance adopted pursuant to Section 7202.6 is declared to be invalid, the board shall not be required to refund any or all revenues collected pursuant to that ordinance, but rather those revenues shall be distributed to the city within which the redevelopment agency operates."]
  -- CA:7204.3@RTC7204.3.20091230
  | .ca7204x3 =>
    ["The board shall charge a city, city and county, redevelopment agency, or county an amount for the board’s services in administering the sales and use tax ordinance of the local entity, as determined by the board with the concurrence of the Department of Finance, as follows:",
    "(a) Beginning with the 2006–07 fiscal year, the amount charged each local entity shall be based on the methodology described in Alternative 4C of the November 2004 report by the State Board of Equalization entitled “Response to the Supplemental Report of the 2004 Budget Act.”",
    "(1) The amount charged may be adjusted in the current fiscal year to reflect the difference between the board’s budgeted costs and any significant revised estimate of costs. Any adjustment shall be subject to budgetary controls included in the Budget Act. Prior to any adjustment, the Department of Finance shall notify the Chairperson of the Joint Legislative Budget Committee not later than 30 days prior to the effective date of the adjustment.",
    "(2) The amount charged each local entity shall be adjusted to reflect the difference between the board’s recovered costs and the actual costs incurred by the board during the fiscal year two years prior.",
    "(b) The amounts determined by subdivision (a) shall be deducted in equal amounts from the quarterly allocation of taxes collected by the board for the city, city and county, redevelopment agency, or county.",
    "(c) Notwithstanding any other provision of this section, for the 2008–09 fiscal year to the 2014–15 fiscal year, inclusive, the amounts determined by subdivision (a) shall not include any revenues collected pursuant to Sections 6051.7 and 6201.7."]
  -- CA:7271.1@RTC7271.1.19892743
  | .ca7271x1 =>
    ["(a) For purposes of this section:",
    "(1) “Quarterly taxes” means the total amount of transactions and use taxes transmitted by the board to a district for a calendar quarter.",
    "(2) “Refund” means the amount of transactions and use taxes deducted by the board from a district’s quarterly taxes in order to pay the district’s share of a transactions and use tax refund due to one taxpayer.",
    "(3) “Offset portion” means that portion of the refund which exceeds the greater of fifty thousand dollars ($50,000) or 20 percent of the district’s quarterly taxes.",
    "(b) Except as provided in subdivision (c), if the board has deducted a refund from a district’s quarterly taxes which includes an offset portion, then the following provisions apply:",
    "(1) Within three months after the board has deducted an offset portion, the district may request the board to transmit the offset portion to the district.",
    "(2) As promptly as feasible after the board receives the district’s request, the board shall transmit to the district the offset portion as part of the board’s periodic transmittal of transactions and use taxes.",
    "(3) The board shall thereafter deduct a pro rata share of the offset portion from future transmittals of transactions and use taxes to the district over a period to be determined by the board, but not less than two calendar quarters and not more than eight calendar quarters, until the entire amount of the offset portion has been deducted.",
    "(c) The board shall not transmit the offset portion of the refund to the district if that transmittal would reduce or delay either the board’s payment of the refund to the taxpayer or the board’s periodic transmittals of transactions and use taxes to other districts."]
  -- CA:7272@RTC7272.19833378
  | .ca7272 =>
    ["The district shall pay to the board its costs of preparation to administer and operate the transactions and use taxes ordinance. The district shall pay such costs monthly as incurred and billed by the board. Such costs include all preparatory costs, including costs of developing procedures, programming for data processing, developing and adopting appropriate regulations, designing and printing of forms, developing instructions for the board’s staff and for taxpayers, and other necessary preparatory costs which shall include the board’s direct and indirect costs as specified by Section 11256 of the Government Code. Any disputes as to the amount of preparatory costs incurred shall be resolved by the Director of Finance, and his or her decision shall be final. The maximum amount of all preparatory costs to be paid by the district shall not, in any event, exceed one hundred seventy-five thousand dollars ($175,000)."]
  -- CA:7273@RTC7273.20091231
  | .ca7273 =>
    ["In addition to the amounts otherwise provided for preparatory costs, the board shall charge each district an amount for the board’s services in administering the transactions and use tax determined by the board, with the concurrence of the Department of Finance, as follows:",
    "(a) Beginning with the 2006–07 fiscal year, the amount charged all districts shall be based on the methodology described in Alternative 4C of the November 2004 report by the State Board of Equalization entitled “Response to the Supplemental Report of the 2004 Budget Act.” The amount charged each district shall be based upon the district’s proportional share of the revenue after weighting the revenue to equalize the differences in district tax rates.",
    "(1) The amount charged each district may be adjusted in the current fiscal year to reflect the difference between the board’s budgeted costs and any significant revised estimate of costs. Any adjustment shall be subject to budgetary controls included in the Budget Act. Prior to any adjustment, the Department of Finance shall notify the Chairperson of the Joint Legislative Budget Committee not later than 30 days prior to the effective date of the adjustment.",
    "(2) The amount charged each district shall be adjusted to reflect the difference between the board’s recovered costs and the actual costs incurred by the board during the fiscal year two years prior.",
    "(b) The board shall, by June 1 of each year, notify districts of the amount that it anticipates will be assessed for the next fiscal year. The districts shall be notified of the actual amounts that will be assessed within 30 days after enactment of the Budget Act for that fiscal year.",
    "(c) The amount charged a district that becomes operative during the fiscal year shall be estimated for that fiscal year based on weighted revenue.",
    "(d) The amounts determined by subdivision (a) shall be deducted in equal amounts from the quarterly allocation of taxes collected by the board for a given district.",
    "(e) Notwithstanding any other provision of this section, for the 2008–09 fiscal year to the 2014–15 fiscal year, inclusive, the amounts determined by subdivision (a) shall not include any revenues collected pursuant to Sections 6051.7 and 6201.7."]
  -- CA:7204.4@RTC7204.4.198457933
  | .ca7204x4 =>
    ["The Director of Transportation and the Controller shall charge for the cost of their services in administering the responsibilities assigned to them in Chapter 4 (commencing with Section 99200) of Part 11 of Division 10 of the Public Utilities Code. Amounts to be charged shall be specified in the Budget Act. Those amounts shall be deducted from the taxes collected by the board for the counties and the cities and counties."]
  -- CA:7273.2@RTC7273.2.19877864
  | .ca7273x2 =>
    ["The board shall annually prepare a report showing the amount of both reimbursed and unreimbursed costs incurred by it in administering transactions and use taxes imposed by districts pursuant to this part."]
  -- CA:7274@RTC7274.19873082
  | .ca7274 =>
    ["The board shall make available to all licensed vehicle, vessel, and aircraft dealers who hold seller’s permits in this state information concerning the cities and counties located within districts which impose transactions and use tax ordinances and the applicable tax rates in those cities and counties."]
  -- CA:7203.5@RTC7203.5.19819515
  | .ca7203x5v19819515 =>
    ["The State Board of Equalization shall not administer and shall terminate its contract to administer any sales or use tax ordinance of a city, county, redevelopment agency, or city and county, if such city, county, redevelopment agency, or city and county imposes a sales or use tax in addition to the sales and use taxes imposed under an ordinance conforming to the provisions of Sections 7202 and 7203.",
    "The board shall give such city, county, redevelopment agency, or city and county written notice of termination, stating the reasons therefor and the effective date of the termination, which shall be not earlier than the first day of the first calendar quarter commencing at least 30 days after the mailing of the notice to the city, county, redevelopment agency, or city and county. If the cause for termination is not cured within the time specified in the notice, the board shall not administer the ordinance until the cause for termination is removed and a new contract for the administration of the ordinance executed. Such contract shall be operative not earlier than the first day of the first calendar quarter commencing after its execution. During the period of time that the board is not administering the sales and use tax ordinance of a city, county, redevelopment agency, or city and county, no ordinance of such city, county, redevelopment agency, or city and county shall be considered to be an ordinance enacted in accordance with this part.",
    "Nothing in this section shall be construed as prohibiting the levy or collection by a city, county, redevelopment agency, or city and county of any other substantially different tax authorized by the Constitution of California or by statute or by the charter of any chartered city."]
  -- CA:7203.5@RTC7203.5.19969401
  | .ca7203x5v19969401 =>
    ["(a) The State Board of Equalization shall not administer and shall terminate its contract to administer any sales or use tax ordinance of a city, county, or city and county, if that city, county, or city and county imposes a sales or use tax in addition to the sales and use taxes imposed under an ordinance conforming to the provisions of Sections 7202 and 7203.",
    "(b) For purposes of this section, and notwithstanding subdivision (f), a city, county, or city and county shall be deemed to have imposed a sales or use tax in addition to the sales and use taxes imposed under an ordinance conforming to the provisions of Sections 7202 and 7203 to the extent that the city, county, or city and county levies a tax on the privilege of occupying a room or rooms in a hotel, motel, bed and breakfast inn, or similar transient lodging establishment when all of the following conditions are met:",
    "(1) The hotel, motel, bed and breakfast inn, or similar transient lodging establishment provides food products for human consumption and all or some of the food products are provided solely for consumption by its transient guests and the invitees of those guests.",
    "(2) The uniform cost of the food products provided solely for consumption by the establishment’s transient guests and the invitees of those guests is included in the price of the transient occupancy accommodation, however denominated, and whether or not separately stated.",
    "(3) The portion of the price of the transient occupancy accommodation allocable to these food products is subject to tax under Part 1 (commencing with Section 6001), and is also subject to tax imposed by the city, county, or city and county on the privilege of occupying a room or rooms in the establishment.",
    "(4) The operator of the establishment provides the city, county, or city and county with a reasonable allocation of the value of the food products subject to tax under Part 1 (commencing with Section 6001) that is separately identified either on the guest’s receipt or on the operator’s accounting records.",
    "(c) The provisions of subdivision (a) shall apply to any tax described in subdivision (b), whether characterized as a “transient occupancy tax,” “bed tax,” or otherwise, regardless of whether it is levied pursuant to Section 7280, pursuant to charter or other similar authority of the city, county, or city and county, or otherwise pursuant to law.",
    "(d) (1) For purposes of this section, “hotel,” “motel,” “bed and breakfast inn,” or “similar transient lodging establishment” means an establishment containing guest room accommodations with respect to which the predominant relationship existing between the occupants thereof and the owner or operator of the establishment is that of innkeeper and guest. The existence of other relationships as between some occupants and the owner or operator thereof shall be immaterial.",
    "(2) For purposes of this section, “food products” means food and beverage products of every kind, regardless of how or where served, and shall specifically include, but not be limited to, alcoholic beverages and carbonated beverages of every kind.",
    "(e) In the case of a termination, the board shall give the city, county, or city and county written notice of termination, stating the reasons therefor and the effective date of the termination, which shall be not earlier than the first day of the first calendar quarter commencing at least 30 days after the mailing of the notice to the city, county, or city and county. If the cause for termination is not cured within the time specified in the notice, the board shall not administer the ordinance until the cause for termination is removed and a new contract for the administration of the ordinance executed. The contract shall be operative not earlier than the first day of the first calendar quarter commencing after its execution. During the period of time that the board is not administering the sales and use tax ordinance of a city, county, or city and county, no ordinance of that city, county, or city and county shall be considered to be an ordinance enacted in accordance with this part.",
    "(f) Except as provided in subdivision (b), nothing in this section shall be construed as prohibiting the levy or collection by a city, county, or city and county of any other substantially different tax authorized by the California Constitution or by statute or by the charter of any chartered city."]
  -- CA:7210@RTC7210.19815417
  | .ca7210 =>
    ["Notwithstanding Section 7203.5, the State Board of Equalization shall continue to administer the sales and use tax ordinance of any city, county, or city and county which adopts an ordinance imposing a tax on the sale, storage, use, or consumption of motor vehicle fuel pursuant to Chapter 5 (commencing with Section 99500), Part 11, Division 10 of the Public Utilities Code or Part 4 (commencing with Section 9501) of this division."]
  -- CA:7211@RTC7211.20073427
  | .ca7211 =>
    ["Notwithstanding Section 7203.5, the State Board of Equalization shall continue to administer the sales and use tax ordinance of any city, county, or city and county that adopts a transactions and use tax ordinance administered by the board in accordance with Part 1.6 (commencing with Section 7251)."]
  -- CA:7282.3@RTC7282.3.19969402
  | .ca7282x3 =>
    ["(a) Notwithstanding any other provision of law, no city, county, or city and county may levy a tax under Section 7280 on any amount subject to tax under the Sales and Use Tax Law (Part 1 (commencing with Section 6001)) with respect to the sale of food products.",
    "(b) This section shall also apply to charter cities.",
    "(c) For purposes of this section, “food products” means food and beverage products of every kind, regardless of how or where served, and shall specifically include, but not be limited to, alcoholic beverages and carbonated beverages of every kind."]
  -- CA:7267@RTC7267.19954951
  | .ca7267 =>
    ["(a) Except as provided in Chapter 4 (commencing with Section 7275), there shall be no recovery from the state for the imposition of any unconstitutional or otherwise invalid tax that is levied in conformity with this part.",
    "(b) If a final and nonappealable decision of a court of competent jurisdiction determines that a district transactions and use tax is unconstitutional or otherwise invalid, the district, the county, or the city, as the case may be, shall transfer to the board the revenues derived from the unconstitutional or invalid transactions and use taxes necessary to reimburse claimants for the unconstitutional or invalid transactions and use taxes paid, including interest allowed under Section 6907. The board shall deposit these revenues in a segregated impound account in the Retail Sales Tax Fund, as described in Section 7275, and shall administer any refunds necessitated by the court’s decision in accordance with the guidelines set forth in Chapter 4 (commencing with Section 7275) to the extent feasible and practical.",
    "(c) After the refund process described in subdivision (b) is completed, any revenue from an unconstitutional or otherwise invalid tax described in subdivision (a) that is paid to the board shall be transmitted by the board to the district or its successor in accordance with Section 7271. However, unless the ordinance specifies otherwise, if at the time the board is making those transmittals the district that imposed the tax has no successor, or has disbanded, dissolved, or is otherwise no longer functioning, the board shall transmit those revenues in the following manner:",
    "(1) If the tax levied by the district was imposed on a countywide basis, the revenues shall be transmitted to the county’s general fund.",
    "(2) If the tax levied by the district was imposed on a citywide basis, the revenues shall be transmitted to the city’s general fund.",
    "(3) If the tax levied by the district was imposed on a basis other than in paragraph (1) or (2), the revenues shall be transmitted to the general fund of each taxing jurisdiction located wholly within the district, based on each taxing jurisdiction’s proportionate share of revenue from taxes imposed pursuant to the Bradley-Burns Uniform Local Sales and Use Tax Law allocated during the prior calendar year.",
    "(d) The district, or any entity that participated in the formation of the district, shall reimburse the board for and hold the board harmless from any and all costs, losses, or refunds of any kind whatsoever, including preparatory costs incurred prior to implementation of the tax.",
    "(e) In the case of any claim for refund of the transactions and use tax imposed by the San Francisco Educational Financing Authority, which was determined to be unconstitutional by the court in Hoogasian Flowers, Inc. v. State Bd. of Equalization, 23 Cal. App. 4th 1264, payment of any of those claims for refund shall be made from the revenues derived from the unconstitutional transactions and use tax collected by and in the possession of the board. When those funds and any other revenues derived from the unconstitutional tax still in the possession of the San Francisco Educational Financing Authority, the City and County of San Francisco, the San Francisco Unified School District, or the San Francisco Community College District are exhausted, any remaining payments of those claims for refund shall be paid from funds of the San Francisco Unified School District and the San Francisco Community College District which benefited from the illegal tax. The remaining payments shall be based on the method by which the San Francisco Educational Financing Authority distributed the proceeds of the tax to the San Francisco Unified School District and the San Francisco Community College District."]
  -- CA:7275@RTC7275.199310602
  | .ca7275 =>
    ["(a) Where a tax levied in a county in conformity with Part 1.6 (commencing with Section 7251) has been determined to be unconstitutional in a final and nonappealable decision of a court of competent jurisdiction and the revenues derived from that unconstitutional tax are paid to the board and held in an impound account, the board shall administer refunds and reimbursements of those illegally collected taxes in accordance with the provisions of this chapter.",
    "(b) (1) Notwithstanding any other provision of law, on and after the effective date of the act adding this chapter, the procedures for refund or reimbursement of unconstitutional taxes contained in this chapter constitute the sole remedies for refund or reimbursement of illegal taxes as described in subdivision (a).",
    "(2) Claims for refund of illegally collected taxes as described in subdivision (a) that were filed prior to the effective date of the act adding this chapter that have not been paid before that date shall be processed and paid to purchasers in accordance with the provisions of this chapter, regardless of whether the purchaser or the retailer filed the claim. Nothing in the act adding this chapter shall be construed to require refiling of those previously filed claims for refund.",
    "(c) Notwithstanding the provisions of Section 6902, the period of limitations specified in subparagraph (B) of paragraph (3) of subdivision (b) of Section 7277 shall apply to any claims for refund that are payable from any revenues paid to the board and held in an impound account which are derived from the unconstitutional tax.",
    "(d) No later than 10 days from the date the decision determining the contested tax to be unconstitutional is final and nonappealable, the court shall order the entity that levied the unconstitutional tax to pay the impounded revenues to the board which shall immediately deposit them in a segregated impound account in the Retail Sales Tax Fund. The moneys so deposited, together with any interest thereon, shall be used as follows:",
    "(1) To satisfy in full all valid claims for refund filed prior to the effective date of the act adding this chapter, in amounts as verified by audit of the records of the board.",
    "(2) To fund a reserve account, in an amount to be determined by the board, with the approval of the Department of Finance, to fund refund and reimbursement of moneys from illegally collected taxes as described in subdivision (a), liability for which arises out of audit assessments occurring after the date of the act adding this chapter.",
    "(A) Moneys derived from the unconstitutional tax described in subdivision (a) received by the board after the date the board receives the impounded revenues as provided in subdivision (d) shall be deposited in the reserve account provided by this subdivision.",
    "(B) This reserve account shall be maintained for 10 years from the date the board deposits the revenues in the segregated account in the Retail Sales Tax Fund provided by this subdivision.",
    "(i) Any amount deposited in the reserve account shall be used to pay other refunds or reimbursements to taxpayers within 12 months of deposit. Amounts not used for refunds or reimbursements within 12 months of deposit shall be transferred to the county in which the unconstitutional tax was levied for deposit in that county’s general fund.",
    "(ii) Upon termination of the 10-year period, any moneys remaining in this segregated account shall be transferred to the county in which the unconstitutional tax was levied for deposit in that county’s general fund.",
    "(3) To satisfy valid claims for refund filed after the effective date of the act adding this chapter as described in Section 7277.",
    "(4) To reimburse the board’s actual and reasonable costs of administering the refunds and reimbursements provided in this chapter, as approved by the Department of Finance.",
    "(5) To reimburse losses resulting from the tax credit provided by Section 7276. In reimbursing those losses, the board may use its best estimates, based on historical allocation information, as to the amount of those losses. Any entity receiving the impounded moneys rather than the taxes being credited shall suffer no impairment of revenues and the timing and receipt as well as the amount of revenues shall not be adversely affected by the credit. Any security arrangement that the board has with any entity receiving impounded moneys, including, but not limited to, provisions requiring the transfer of revenues to a bond trustee, shall remain in full force and effect during the period of the credit, and any pledge of tax revenues shall apply with equal force and effect to the impounded moneys distributed to those entities by the board in lieu of the credited tax revenues, without any further action required by the entity of the board.",
    "(e) Any impounded moneys subject to refund or reimbursement pursuant to this chapter that are not used for that purpose or not deposited in the reserve account described in subdivision (d) shall be transmitted to the county in which the unconstitutional tax was levied for deposit in that county’s general fund.",
    "(f) For the purposes of bringing an action against the board for recovery of the whole or any part of the amount claimed as an overpayment of unconstitutional taxes as described in subdivision (a), the six-month period provided in Section 6934 shall not commence until the one-year claim period provided by Section 7277 has expired pursuant to the terms of this chapter. Suits for refund shall be brought in accordance with the provisions of Article 2 (commencing with Section 6931) of Chapter 7 of Part 1."]
  -- CA:7276@RTC7276.199310602
  | .ca7276 =>
    ["Any taxpayers located in the jurisdiction in which an unconstitutional tax as described in subdivision (a) of Section 7275 was levied may claim a credit against their total amount of state and county sales or use tax as follows:",
    "(a) An eligible taxpayer shall report sales and use taxes at the rates lawfully in effect in the county but may claim a credit against the total amount of state and local taxes, under rules to be promulgated by the board, in the amount of 0.75 percent. For the purpose of this section, “eligible taxpayer” means any person who resides in, or whose place of business is located in, the county in which the unconstitutional tax as described in subdivision (a) of Section 7275 was imposed, and who is required to report and pay sales tax under Chapter 2 (commencing with Section 6051) of Part 1 and any person required to report and pay or report and collect use tax under Chapter 3 (commencing with Section 6201) of Part 1.",
    "(b) An eligible taxpayer who claims the credit provided in subdivision (a) shall remit to the board all reported tax moneys except those which represent the amount of the credit. Amounts reported, but not remitted under subdivision (a), shall be deemed to have been paid in full. Amounts not reported shall remain subject to assessment under Chapter 5 (commencing with Section 6451) of Part 1. The portion of those assessments representing this tax credit shall be paid from the reserve account provided by paragraph (2) of subdivision (d) of Section 7275.",
    "(c) A taxpayer may not collect sales tax reimbursement pursuant to Section 1656.1 of the Civil Code nor use tax in an amount in excess of the amount required to be reported under subdivision (b) less amounts subject to credit under subdivision (a) during the period for which a credit is allowed. A receipt for use tax issued pursuant to Section 6202 in the amount of tax actually remitted to the board under subdivision (b) shall be sufficient to relieve the purchaser for further liability for the tax computed at the reporting rate.",
    "(d) The tax credit provided by subdivision (a) may be claimed upon notice to eligible taxpayers by the board. That notice shall provide that the credit may be claimed commencing with those taxes due on the first day of the first calendar quarter commencing more than 120 days after the effective date of the act adding this section or after the court decision described in paragraph (a) of Section 7275 becomes final and unappealable, whichever occurs later.",
    "(e) The tax credit shall continue until the board determines that the amount of impounded revenues held by the board and available to fund the revenue losses that result from the tax credit is insufficient to fund the tax credit for another full calendar quarter. Eligible taxpayers shall continue to take the credit on their returns until notified by the board that the credit is terminated."]
  -- CA:7277@RTC7277.199310602
  | .ca7277 =>
    ["(a) In the event that any tax collected under this part is determined on the basis of Section 4 of Article XIIIA of the California Constitution to be unconstitutional in a final and nonappealable decision of a court of competent jurisdiction, and the revenues derived from the unconstitutional tax are held by the board in an impound account, a person who has reimbursed a retailer for that payment of that tax or a person, other than in a capacity as a retailer, who has paid that tax may file with the board a claim for refund of the unconstitutional tax in accordance with the requirements and procedures set forth in subdivision (b).",
    "(b) (1) The claim for refund shall be in writing, shall state the specific ground upon which the claim is founded, and shall be accompanied by proof of payment of the tax to a retailer or wholesaler, including, but not limited to, a copy of an invoice, bill of sale, or purchase contract, that indicates the following:",
    "(A) The date upon which, and place at which, the purchase occurred.",
    "(B) A description of the property purchased.",
    "(C) The price paid for the property.",
    "(D) The amount of the transactions and use tax collected with respect to the purchase, or if that amount is not separately stated, the amount of the purchase and the rate of tax from which the amount of transactions and use tax may be calculated.",
    "(2) In the case of a purchaser that has self-reported use tax to the state, the claim for refund shall also indicate the amount of use tax paid and the period for which those taxes were remitted.",
    "(3) (A) Only a claim for refund made with respect to a single purchase or aggregate purchases of five thousand dollars ($5,000) or more shall be eligible for refund pursuant to this section.",
    "(B) A claim for refund shall be filed within one year of the first day of the first calendar quarter commencing after the effective date of this section or after the date upon which the court decision described in subdivision (a) becomes final and nonappealable, whichever occurs later. If that one-year period does not end on the last day of a calendar quarter, it shall end on the last day of the preceding calendar quarter or on the last day of the calendar quarter which is nearest to the date the one-year period ends.",
    "(c) For purposes of this section, “purchaser” means any person or entity, other than in a capacity as a retailer, who purchased tangible personal property the sale or use of which was subject to the unconstitutional tax described in subdivision (a).",
    "(d) Interest shall be paid on the refunds provided by this chapter pursuant to Section 6907."]
  -- CA:7279@RTC7279.199310602
  | .ca7279 =>
    ["(a) The total amount of refunds paid under this chapter shall be the amount of the impounded revenues derived from the unconstitutional tax plus any interest earned on that amount that remains after valid claims for refund filed prior to the effective date of the act adding this chapter are paid and the reserve amount described in paragraph (2) of subdivision (d) of Section 7275 is established.",
    "(b) The board’s actual and reasonable costs of administering refunds in accordance with this section and Section 7277, as approved by the Department of Finance, may be paid from the amount that is set aside for refunds under this chapter and may be paid prior to the payment of any claim for refund."]
  -- CA:7279.5@RTC7279.5.199310602
  | .ca7279x5 =>
    ["A copy of the provisions of this chapter may be filed by the board with the court to demonstrate that implementation of the proposed plan of reimbursement, refund, or credit in accordance with the provisions of this chapter complies with any orders of the court requiring implementation of a refund plan by the board. Judicial notice of this chapter shall be taken by the court. In rendering a decision that the provisions of this chapter comply with any order of the court, the court shall order that any attorney’s fees and costs incurred by the parties for the benefit of the persons seeking a refund be paid from the revenues collected pursuant to that tax plus any interest earned thereon."]
  -- CA:7279.6@RTC7279.6.199310602
  | .ca7279x6 =>
    ["An arbitrary and capricious action of the board in implementing the provisions of this chapter shall be reviewable by writ."]
  -- CA:19057@RTC19057.199983175
  | .ca19057 =>
    ["(a) Except in the case of a false or fraudulent return and except as otherwise expressly provided in this part, every notice of a proposed deficiency assessment shall be mailed to the taxpayer within four years after the return was filed. No deficiency shall be assessed or collected with respect to the year for which the return was filed unless the notice is mailed within the four-year period or the period otherwise provided. For purposes of this chapter, the term “return” means the return required to be filed by the taxpayer and does not include a return of any person from whom the taxpayer has received an item of income, gain, loss, deduction, or credit.",
    "(b) The running of the period of limitations provided in subdivision (a) on mailing a notice of proposed deficiency assessment shall, in a case under Title 11 of the United States Code, be suspended for any period during which the Franchise Tax Board is prohibited by reason of that case from mailing the notice of proposed deficiency assessment and for 60 days thereafter.",
    "(c) Where, within the 60-day period ending on the day on which the time prescribed in this section for the assessment of any tax imposed under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) for any taxable year would otherwise expire, the Franchise Tax Board receives a written document, other than an amended return or a report required by Section 18622, signed by the taxpayer showing that the taxpayer owes an additional amount of that tax for that taxable year, the period for the assessment of an additional amount in excess of the amount shown on either an original or amended return shall not expire before the day 60 days after the day on which the Franchise Tax Board receives that document.",
    "(d) If a taxpayer determines in good faith that it is an exempt organization and files a return as an exempt organization under Section 23772, and if the taxpayer is thereafter held to be a taxable organization for the taxable year for which the return is filed, that return shall be deemed the return of the organization for the purposes of this section."]
  -- CA:19058@RTC19058.202523167
  | .ca19058 =>
    ["(a) If the taxpayer omits from gross income an amount properly includable therein which is in excess of 25 percent of the amount of gross income stated in the return, a notice of a proposed deficiency assessment may be mailed to the taxpayer within six years after the return was filed. Additionally, in the case of a corporation, a proceeding in court for the collection of the tax may be commenced without assessment at any time within six years after the return was filed.",
    "(b) For purposes of this section, all of the following shall apply:",
    "(1) In the case of a trade or business, the term “gross income” means the total of the amounts received or accrued from the sale of goods or services (if the amounts are required to be shown on the return) prior to diminution by the cost of the sales or service.",
    "(2) An understatement of gross income by reason of an overstatement of unrecovered cost or other basis is an omission from gross income.",
    "(3) In determining the amount omitted from gross income, other than in the case of an overstatement of unrecovered cost or other basis, there shall not be taken into account any amount which is omitted from gross income stated in the return if the amount is disclosed in the return, or in a statement attached to the return, in a manner adequate to apprise the Franchise Tax Board of the nature and amount of the item."]
  -- CA:19061@RTC19061.19933126
  | .ca19061 =>
    ["In case of a deficiency described in Sections 24945 and 24946, and in Sections 1033(a)(2)(C) and 1033(a)(2)(D) of the Internal Revenue Code, the deficiency may be assessed at any time prior to the expiration of the time therein provided."]
  -- CA:19064@RTC19064.199993114
  | .ca19064 =>
    ["(a) If any person initiates a motion to quash a subpoena, as provided by Sections 7465 to 7476, inclusive, of the Government Code, and that person is the person with respect to whose liability the subpoena is issued (or is the agent, nominee, or other person acting under the direction or control of that person), then the running of any period of limitations under Section 19057 (relating to deficiency assessments), Section 19087 (relating to false or fraudulent returns), or Section 19704 (relating to criminal prosecutions) with respect to that person shall be suspended for the period during which a proceeding, and appeals therein, with respect to the enforcement of the subpoena is pending.",
    "(b) In the absence of the resolution of the subpoenaed person’s response to a subpoena issued under Section 19504 (power of examination), the running of any period of limitations under Section 19057 (relating to deficiency assessments), Section 19087 (relating to false or fraudulent returns), or Section 19704 (relating to criminal prosecutions) with respect to any person whose liability the subpoena was issued (other than a person taking action as provided by subdivision (a)) shall be suspended for the period beginning on the date which is six months after the service of the subpoena and ending with the final resolution of that response.",
    "(c) The amendments made by the act adding this subdivision are operative for any subpoena served after the effective date of the act adding this subdivision."]
  -- CA:19066.5@RTC19066.5.199832249
  | .ca19066x5 =>
    ["In the case of any information that is required to be reported to the Franchise Tax Board under Section 19141.2 or 19141.5, the time for assessment of any tax imposed by Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part with respect to any event or period to which that information relates shall not expire before the date that is four years after the date on which the Franchise Tax Board is furnished the information required to be reported under Section 19141.2 or 19141.5, or within the periods provided in Section 19057, 19058, 19059, 19060, 19065, 24945, 24946, Section 1033(a)(2)(C) of the Internal Revenue Code, or Section 1033(a)(2)(D) of the Internal Revenue Code, whichever period expires later."]
  -- CA:19087@RTC19087.19933126
  | .ca19087 =>
    ["(a) If any taxpayer fails to file a return, or files a false or fraudulent return with intent to evade the tax, for any taxable year, the Franchise Tax Board, at any time, may require a return or an amended return under penalties of perjury or may make an estimate of the net income, from any available information, and may propose to assess the amount of tax, interest, and penalties due. All the provisions of this part relative to delinquent taxes shall be applicable to the tax, interest, and penalties computed hereunder.",
    "(b) When any assessment is proposed under subdivision (a), the taxpayer shall have the right to protest the same and to have an oral hearing thereon if requested, and also to appeal to the board from the Franchise Tax Board’s action on the protest; the taxpayer must proceed in the manner and within the time prescribed by Sections 19041 to 19048, inclusive."]
  -- CA:19041.5@RTC19041.5.200569145
  | .ca19041x5 =>
    ["(a) Notwithstanding any other provision of this part, Part 10 (commencing with Section 17001), or Part 11 (commencing with Section 23001), the provisions of Section 6603 of the Internal Revenue Code, relating to deposits made to suspend the running of interest on potential underpayments, shall apply, except as otherwise provided. A deposit shall not be considered a payment of tax for purposes of filing a claim for refund pursuant to Section 19306, converting an administrative action to an action on a claim pursuant to Section 19335, or filing an action pursuant to Section 19384, until either of the following occurs:",
    "(1) The taxpayer provides a written statement to the Franchise Tax Board specifying that the deposit shall be a payment of tax for purposes of Section 19306, 19335, or 19384.",
    "(2) The deposit is used to pay a final tax liability.",
    "(b) Section 6603(d) of the Internal Revenue Code is modified to substitute the phrase “notice of proposed deficiency assessment under Article 3 of Chapter 4 of this part” for “30-day letter” in each place that the phrase “30-day letter” appears.",
    "(c) In the case of any amount held by the Franchise Tax Board as a deposit in the nature of a cash bond pursuant to the provisions of this section prior to the amendments made by the act adding this subdivision, the date that the taxpayer identifies that amount as a deposit made pursuant to this section, as amended by the act adding this subdivision, shall be treated as the date that the amount is deposited for purposes of this section, as amended by the act adding this subdivision."]
  -- CA:19052@RTC19052.20023745
  | .ca19052 =>
    ["Notwithstanding any other provision of this part to the contrary, adjustments to refundable credits (including credits claimed on or after January 1, 2001, in accordance with Section 17052.6) may be made pursuant to Section 19054, and claimants shall have the right to claim a refund of adjusted amounts within the period provided in Section 19306, 19307, 19308, or 19311, whichever period expires later."]
  -- CA:19054@RTC19054.19933126
  | .ca19054 =>
    ["(a) If on any return or claim for refund of taxes imposed under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001), there is an overstatement of the credit for income tax withheld, or of the amount paid as estimated income tax, the amount so overstated which is allowed against the tax shown on the return or which is allowed as a credit or refund may be assessed by the Franchise Tax Board in the same manner as is provided by Section 19051 in the case of a mathematical error appearing on the return.",
    "(b) No unpaid amount of estimated tax under Section 19025 or 19136 shall be assessed."]
  -- CA:19071@RTC19071.19933126
  | .ca19071 =>
    ["The taxes imposed by Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) upon any taxpayer other than a transferee for which any person other than the taxpayer is liable may be assessed against that person in the manner provided for the assessment of deficiencies. The taxes may be assessed at any time within which deficiency assessments may be made against the taxpayer; provided, however, the running of the period of limitations upon the assessment of the liability imposed upon any person other than the taxpayer shall, after the mailing of the notice provided for in Section 19033 to the taxpayer, be suspended for the period during which the taxpayer exercises an administrative remedy as provided in Section 19041, 19045, or 19048."]
  -- CA:19072@RTC19072.19933126
  | .ca19072 =>
    ["The provisions of this part respecting the collection of taxes apply to the collection of the taxes from the person secondarily liable to the same extent and with the same force and effect as though that person were the taxpayer."]
  -- CA:19073@RTC19073.19933126
  | .ca19073 =>
    ["The amounts of the following liabilities, except as hereinafter provided in this section and Section 19074, shall be assessed, collected, and paid in the same manner and subject to the same provisions and limitations as in the case of a deficiency (including the provisions in the case of a delinquency in payment after notice and demand, the provisions authorizing proceedings in court for collection, and the provisions prohibiting claims and suits for refunds):",
    "(a) The liability, at law or in equity, of a transferee of property of a taxpayer, in respect of the tax (including interest, additional amounts, and additions to the tax provided by law) imposed upon the taxpayer.",
    "(b) The liability of a fiduciary under Part 10 (commencing with Section 17001) in respect of the payment of any such tax from the estate of the taxpayer.",
    "Any such liability may be either as to the amount of tax shown on the return or as to any deficiency in tax."]
  -- CA:19074@RTC19074.19933126
  | .ca19074 =>
    ["The period of limitation for assessment of the liability of any person other than the taxpayer who is a transferee or fiduciary of the taxpayer shall be as follows:",
    "(a) In the case of the liability of an initial transferee of the property of the taxpayer, within one year after the expiration of the period of limitation for assessment against the taxpayer.",
    "(b) In the case of the liability of a transferee of a transferee of the property of the taxpayer, within one year after the expiration of the period of limitation for assessment against the preceding transferee, but only if within three years after the expiration of the period of limitation for assessment against the taxpayer; except that if before the expiration of the period of limitation for the assessment of the liability of the transferee of a transferee, a court proceeding for the collection of the tax or liability in respect thereof has been begun against the taxpayer or last preceding transferee, respectively, then the period of limitation for assessment of the liability of the transferee of a transferee shall expire one year after the return of execution in the court proceeding.",
    "(c) In the case of the liability of a fiduciary, not later than one year after the liability arises or not later than the expiration of the period for collection of the tax in respect of which the liability arises, whichever is the later;",
    "(d) Where before the expiration of the time prescribed in subdivision (a), (b) or (c) for the assessment of the liability, both the Franchise Tax Board and the transferee or fiduciary have consented in writing to its assessment after that time, the liability may be assessed at any time prior to the expiration of the period agreed upon. The period so agreed upon may be extended by subsequent agreements in writing made before the expiration of the period previously agreed upon.",
    "(e) Notwithstanding any of the above subdivisions, the running of the period of limitations upon the assessment of liability against any transferee shall be suspended for the period during which the taxpayer exercises an administrative remedy as provided in Section 19041, 19045, or 19048."]
  -- CA:19088@RTC19088.19933126
  | .ca19088 =>
    ["(a) On the appointment of a receiver for any taxpayer in any receivership proceeding before any court of the United States or of any state or territory or of the District of Columbia, any deficiency (together with all interest, additional amounts, or additions to the tax provided for by law) determined by the Franchise Tax Board in respect of a tax upon the taxpayer may be immediately assessed.",
    "(b) Any deficiency (together with all interest, additional amounts, and additions to the tax provided by law) determined by the Franchise Tax Board in respect of a tax on either of the following:",
    "(1) The debtor’s estate in a case under Title 11 of the United States Code.",
    "(2) The debtor, but only if liability for the tax has become res judicata pursuant to a determination in a case under Title 11 of the United States Code,",
    "may be immediately assessed if that deficiency has not previously been assessed in accordance with law."]
  -- CA:19089@RTC19089.199998773
  | .ca19089 =>
    ["(a) Every trustee in a case under Title 11 of the United States Code, receiver, assignee for the benefit of creditors or like fiduciary shall give notice of qualification as such to the Franchise Tax Board in the manner and at the time that may be required by regulations of the Franchise Tax Board. The Franchise Tax Board may by regulation provide for any exemptions from the requirements of this section that the Franchise Tax Board deems proper.",
    "(b) If the regulations issued pursuant to this section require the giving of any notice by any fiduciary in any case under Title 11 of the United States Code, or by a receiver in any other court proceeding to the Franchise Tax Board of qualification as such, the running of the period of limitations for mailing a notice of proposed deficiency assessment shall be suspended for the period from the date of the institution of the proceeding to a date 30 days after the date upon which the notice from the receiver or other fiduciary is received by the Franchise Tax Board; but the suspension under this section shall in no case be for a period in excess of two years."]
  -- CA:19090@RTC19090.19933126
  | .ca19090 =>
    ["(a) Claims for the deficiency and such interest, additional amounts and additions to the tax may be presented, for adjudication in accordance with law, to the court before which the receivership proceeding (or case under Title 11 of the United States Code) is pending, despite the pendency of an appeal to the board.",
    "(b) In the case of a receivership proceeding, no appeal shall be filed with the board after the appointment of the receiver."]
  -- CA:19091@RTC19091.19933126
  | .ca19091 =>
    ["Upon notice and demand from the Franchise Tax Board after termination of the receivership proceeding, the taxpayer shall pay any portion of the claim allowed in the proceeding which is unpaid. The unpaid amount may be collected in the manner provided in this part for the collection of delinquent taxes at any time within six years after termination of the proceeding."]
  -- CA:19092@RTC19092.19933126
  | .ca19092 =>
    ["The Franchise Tax Board may prescribe rules and regulations necessary to properly carry out this article."]
  -- CA:19093@RTC19093.19933126
  | .ca19093 =>
    ["(a) If the individual who is in physical possession of cash in excess of ten thousand dollars ($10,000) does not claim that cash in any of the capacities specified in paragraphs (1) and (2), then for purposes of Sections 19081 and 19082, it shall be presumed that the cash represents gross income of a single individual for the taxable year in which the possession occurs, and that the collection of tax will be jeopardized by delay:",
    "(1) The cash is not claimed as his or hers.",
    "(2) The cash is not claimed as belonging to another person whose identity the Franchise Tax Board can readily ascertain and who acknowledges ownership of that cash.",
    "(b) In the case of any assessment resulting from the application of subdivision (a), all of the following apply:",
    "(1) The entire amount of the cash shall be treated as taxable income for the taxable year in which the possession occurs.",
    "(2) That income shall be treated as taxable at the maximum rate under Section 17041.",
    "(3) Except as provided in subdivision (c), the possessor of the cash shall be treated (solely with respect to that cash) as the taxpayer for purposes of Chapter 4 (commencing with Section 19001) and Chapter 5 (commencing with Section 19201).",
    "(c) If, after an assessment resulting from the application of subdivision (a), that assessment is abated and replaced by an assessment against the owner of the cash, that later assessment shall be treated for purposes of all laws relating to lien, levy, and collection as relating back to the date of the original assessment.",
    "(d) For purposes of this section, the following definitions apply:",
    "(1) “Cash” includes any cash equivalent.",
    "(2) “Cash equivalent” means any of the following:",
    "(A) Foreign currency.",
    "(B) Any bearer obligation.",
    "(C) Any medium of exchange to which both of the following apply:",
    "(i) It is of a type which has been frequently used in illegal activities.",
    "(ii) It is specified as a cash equivalent for purposes of this part in regulations prescribed by the Franchise Tax Board.",
    "(3) Any cash equivalent shall be taken into account in the following manner:",
    "(A) In the case of a bearer obligation, at its face amount.",
    "(B) In the case of any other cash equivalent, at its fair market value."]
  -- CA:19081@RTC19081.200086213
  | .ca19081 =>
    ["If the Franchise Tax Board finds that the assessment or the collection of a tax or a deficiency for any year, current or past, will be jeopardized in whole or in part by delay, it may mail or issue notice of its findings to the taxpayer, or its transferee or transferees, together with a demand for immediate payment of the tax or the deficiency declared to be in jeopardy, including interest and penalties and additions thereto. Any assessment issued under this article shall also be an assessment issued pursuant to Section 19033, if an assessment has not already been issued pursuant to Section 19033 with respect to that taxable year for that amount."]
  -- CA:19082@RTC19082.200086214
  | .ca19082 =>
    ["In the case of a tax for a current period, if the Franchise Tax Board finds that the assessment or collection of the tax will be jeopardized in whole or in part by delay, the Franchise Tax Board may declare the taxable period of the taxpayer immediately terminated. The Franchise Tax Board shall mail or issue notice of its finding and declaration to the taxpayer, together with a demand for a return and immediate payment of the tax based on the period declared terminated, including therein income accrued and deductions incurred up to the date of termination if not otherwise properly includible or deductible in respect of the period, and the tax shall be immediately due and payable whether or not the time otherwise allowed by law for filing the return and paying the tax has expired."]
  -- CA:19083@RTC19083.19933126
  | .ca19083 =>
    ["(a) A jeopardy assessment is immediately due and payable, and proceedings for collection may be commenced at once.",
    "(b) The collection of the whole or any amount of a jeopardy assessment may be stayed, at any time before the assessment becomes final, by filing with the Franchise Tax Board: (1) a bond in an amount equal to the amount (together with interest thereon to the date of payment) as to which the stay is desired, conditioned upon the payment of the amount, the collection of which is stayed by the bond, upon notice and demand by the Franchise Tax Board after the assessment becomes final; or (2) other security in the amount as the Franchise Tax Board may deem necessary, not exceeding double the amount (together with interest thereon to the date of payment) as to which the stay is desired.",
    "(c) Upon the filing of the bond or other security the collection of so much of the amount assessed as is covered by the bond or other security shall be stayed. The taxpayer shall have the right to waive the stay at any time in respect of the whole or any part of the amount covered by the bond or other security, and if as a result of the waiver any part of the amount covered by the bond or other security is paid, then the bond or other security shall, at the request of the taxpayer, be proportionately reduced. If any portion of the jeopardy assessment is abated, the bond or other security shall, at the request of the taxpayer, be proportionately reduced.",
    "(d) The Franchise Tax Board, prior to the time the assessment becomes final, may stay collection of the whole or any amount of a jeopardy assessment if it finds that jeopardy does not exist.",
    "(e) Where collection of the whole or any amount of a jeopardy assessment has been stayed under this section, the period of limitation on any action to collect shall be tolled during the time of the stay."]
  -- CA:19086@RTC19086.19933126
  | .ca19086 =>
    ["In any proceeding brought to enforce payment of taxes made due and payable by this article, the finding of the Franchise Tax Board under Section 19081, whether made after notice to the taxpayer or not, is for all purposes presumptive evidence that the assessment or collection of the tax or the deficiency was in jeopardy. A certificate of the Franchise Tax Board of the mailing or issuing of the notices specified in this article is presumptive evidence that the notices were mailed or issued."]
  -- CA:19084@RTC19084.199993116
  | .ca19084 =>
    ["(a) (1) (A) Unless the Chief Counsel of the Franchise Tax Board (or the chief counsel’s delegate) personally approves (in writing) the assessment or levy, no assessment shall be made under this article and no levy shall be issued less than 30 days after either of the following:",
    "(i) A notice and demand is mailed or issued for payment pursuant to Section 19081.",
    "(ii) Notice and demand for a return and payment is mailed or issued pursuant to Section 19082.",
    "(B) Within five days after the day on which either a notice and demand for payment is mailed or issued pursuant to Section 19081, or notice and demand for a return and payment is mailed or issued pursuant to Section 19082, the Franchise Tax Board shall mail or issue the taxpayer a written statement of the information upon which the Franchise Tax Board relies in issuing that notice and demand.",
    "(2) Within 30 days after the day on which the taxpayer is furnished the written statement described in paragraph (1), or within 30 days after the last day of the period within which the statement is required to be furnished, the taxpayer may petition the Franchise Tax Board to review whether its finding pursuant to Section 19081 or 19082 is reasonable under the circumstances, specifying the grounds on which the petition is based. The filing of a petition for review shall not operate to stay collection. Collection may be stayed only as provided in Section 19083. A petition filed pursuant to this paragraph shall also be considered a protest filed pursuant to Section 19041 against the proposed additional tax.",
    "(3) If a petition for review under paragraph (2) is not made within the 30-day period set forth in that paragraph, the finding of the Franchise Tax Board pursuant to Section 19081 or 19082 is final.",
    "(4) After a petition for review is filed under paragraph (2), the Franchise Tax Board shall determine whether or not the issuance of notice and demand under Section 19081 or 19082 is reasonable under the circumstances. In making this determination, the Franchise Tax Board shall grant the taxpayer or authorized representative an oral hearing if the taxpayer has so requested in the petition. Chapter 4.5 (commencing with Section 11400) of Part 1 of Division 3 of Title 2 of the Government Code does not apply to a hearing under this paragraph. The burden of proof with respect to whether a jeopardy exists as to collection or an assessment is upon the Franchise Tax Board.",
    "(5) The Franchise Tax Board shall make the determination under paragraph (4) within 90 days of the filing of the petition for review unless the taxpayer requests, in writing, additional time.",
    "(6) In making the determination required by paragraph (4), the Franchise Tax Board shall consider all relevant factors, including, but not limited to, the likelihood that collection will be jeopardized, the assets of the taxpayer, and the amount of the assessment as it relates to whether jeopardy status exists. The burden of proof as to the amount of the assessment for purposes of determining jeopardy status is upon the taxpayer.",
    "(b) (1) Within 60 days after the earlier of the following days, the taxpayer may appeal the determination to the State Board of Equalization in the manner provided in Section 19085:",
    "(A) The day the Franchise Tax Board notifies the taxpayer of the determination described in paragraph (4) of subdivision (a).",
    "(B) One day after the time period prescribed by paragraph (5) of subdivision (a) for the Franchise Tax Board to make its determination.",
    "(2) If an appeal is not filed before the expiration of the time periods, the Franchise Tax Board’s determination is final. Filing of an appeal shall not operate to stay collection. Collection may be stayed only as provided in Section 19083.",
    "(3) Within 60 days after an appeal is filed under paragraph (1), the board shall determine whether the issuance of notice and demand under Section 19081 or 19082 is reasonable under the circumstances. The burden of proof with respect to whether a jeopardy exists as to collection or an assessment is upon the Franchise Tax Board.",
    "(4) If the board determines that a jeopardy status does not apply to all or part of the assessment, the board may modify the amount of the assessment to which the jeopardy attaches. If the board does not act within the time period provided in paragraph (3) as modified by paragraph (6), the board will be deemed to have denied the taxpayer’s appeal.",
    "(5) In making the determination required by paragraph (3), the board shall consider all relevant factors, including, but not limited to, the likelihood that collection will be jeopardized, the assets of the taxpayer, and the amount of the assessment as it relates to whether jeopardy status exists. The burden of proof as to the amount of the assessment for purposes of determining jeopardy status is upon the taxpayer.",
    "(6) If either party requests an extension of the 60-day period set forth in paragraph (3) and establishes reasonable grounds why the extension should be granted, the board may grant an extension of not more than 30 additional days.",
    "(c) (1) Within 60 days after the earlier of the following days, either party may bring a civil action against the other in superior court for a judicial determination as to whether or not the issuance of the notice and demand under Section 19081 or 19082 is reasonable under the circumstances:",
    "(A) The day the board notifies the taxpayer of its determination described in paragraph (3), as modified by paragraph (6), of subdivision (b).",
    "(B) If the board fails to make a timely determination, then one day after the time prescribed for the board to make its determination.",
    "(2) If a civil action under this subdivision is not commenced within the 60-day period set forth in paragraph (1), the board’s determination is final. The filing of the civil action shall not operate to stay collection. Collection shall be stayed only as provided by Section 19083.",
    "(3) Within 60 days after proper service is made, the superior court shall determine whether the issuance of notice and demand under Section 19081 or 19082 is reasonable under the circumstances. The burden of proof with respect to whether a jeopardy exists as to collection or an assessment is upon the Franchise Tax Board.",
    "(4) If the court determines that a jeopardy status does not apply to all or part of the assessment, the court may modify the amount of the assessment to which the jeopardy attaches.",
    "(5) In making the determination required by paragraph (3), the superior court shall consider all relevant factors, including, but not limited to, the likelihood that collection will be jeopardized, the assets of the taxpayer, and the amount of the assessment as it relates to whether jeopardy status exists. The burden of proof as to the amount of the assessment for purposes of determining jeopardy status is upon the taxpayer.",
    "(6) If either party in the action requests an extension of the 60-day period set forth in paragraph (3) of subdivision (c) and establishes reasonable grounds why the extension should be granted, the superior court may grant an extension of not more than 30 additional days.",
    "(7) Actions filed pursuant to this section shall be filed in the Superior Court of the County of Los Angeles, the City and County of San Francisco, the County of San Diego, or the County of Sacramento. Sections 19387 and 19389 shall apply to those actions.",
    "(8) The determination made by a superior court under this section shall be final and conclusive and shall not be reviewed by any other court.",
    "(d) The amendments made by the act adding this subdivision are operative for taxes assessed and levies made after the effective date of the act adding this subdivision."]
  -- CA:19085@RTC19085.19933126
  | .ca19085 =>
    ["The taxpayer may appeal to the board from the Franchise Tax Board’s action on the petition for review. The appeal shall be made in the manner prescribed by Section 19046. Article 3 (commencing with Section 19031) of Chapter 4 relating to an appeal from the action of the Franchise Tax Board on a protest against an additional tax proposed to be assessed applies to the appeal."]
  -- CA:19850@RTC19850.20076061
  | .ca19850 =>
    ["This act shall be known and may be cited as the Earned Income Tax Credit Information Act."]
  -- CA:19851@RTC19851.2023558
  | .ca19851 =>
    ["The Legislature finds and declares as follows:",
    "(a) Congress created the federal earned income tax credit (EITC) in 1975 to offset the adverse effects of the Medicare and social security payroll taxes on working poor families and to encourage low-income workers to seek employment rather than welfare.",
    "(b) Due to a relatively low percentage of federal earned income tax credit eligible persons who participate in the federal Earned Income Tax Credit program, hundreds of millions of federal dollars go unclaimed by the working poor in California.",
    "(c) In 2015, the State of California authorized a California EITC to amplify the poverty-reducing effects of the federal EITC for the poorest working Californians.",
    "(d) In order to alleviate the tax burden on working poor persons and families, to enhance the wages and income of working poor persons and families, to ensure that California taxpayers receive their share of the federal money available in the federal EITC program and other state and federal antipoverty tax credits, to ensure that the poorest working Californians access the additional California EITC, and to inject additional federal money into the California economy, the state shall facilitate the furnishing of information, as permitted by Section 19551.3, to working poor persons and families regarding the availability of the federal and California EITC so that they may claim those credits on their federal and state income tax returns.",
    "(e) It is the intent of this act to offer the most cost-effective assistance to eligible taxpayers by taking steps to ensure that eligible Californians claim both the federal and California EITC and other state and federal antipoverty tax credits and are aware of free tax preparation services through the following:",
    "(1) Notices provided by their employers.",
    "(2) Notices provided by state departments and agencies that serve those who may qualify for the EITC."]
  -- CA:19852@RTC19852.202523172
  | .ca19852 =>
    ["For purposes of this part, the following terms have the following meanings:",
    "(a) “Employer” means any California employer who is subject to, and is required to provide, unemployment insurance to their employees, under the Unemployment Insurance Code.",
    "(b) “Employee” means any person who is covered by unemployment insurance by their employer, pursuant to the Unemployment Insurance Code.",
    "(c) “Federal EITC” means the federal earned income tax credit, as defined in Section 32 of the Internal Revenue Code.",
    "(d) “California EITC” means the California earned income tax credit, as defined in Section 17052.",
    "(e) “State departments and agencies that serve those who may qualify for Voluntary Income Tax Assistance or state and federal antipoverty tax credits, including the federal and the California EITC” means the following departments and agencies:",
    "(1) The State Department of Education with respect to information from the free or reduced-price meal program and National School Lunch Program.",
    "(2) The Employment Development Department with respect to information from the California Unemployment Insurance program.",
    "(3) The State Department of Health Care Services with respect to information from the Medi-Cal program.",
    "(4) The State Department of Social Services with respect to information from the CalFresh and CalWORKs programs.",
    "(f) “State and federal antipoverty tax credits” means state and federal tax credits that are designed to alleviate poverty and tax burdens for low-income households.",
    "(g) “Voluntary Income Tax Assistance” or “(VITA)” means the free basic income tax return preparation program, for federal and state personal income tax returns, managed by the Internal Revenue Service and operated by Internal Revenue Service partners and trained volunteers.",
    "(h) “CalFile” means the Franchise Tax Board’s free, direct, online program for taxpayers to complete and e-file their state personal income tax returns.",
    "(i) Unless otherwise specifically provided, the terms “Internal Revenue Code,” “Internal Revenue Code of 1954,” or “Internal Revenue Code of 1986,” for purposes of this part, mean Title 26 of the United States Code, including all amendments thereto, as enacted on the specified date for the applicable taxable year as defined in paragraph (1) of subdivision (a) of Section 17024.5.",
    "(j) The amendments made to this section by Section 2 of Chapter 294 of the Statutes of 2016 shall apply to notices required pursuant to Section 19853 furnished on or after January 1, 2017.",
    "(k) The amendments made to this section by Section 9 of Chapter 55 of the Statutes of 2023 shall apply to notices required pursuant to Section 19853 furnished on or after January 1, 2024."]
  -- CA:19853@RTC19853.20232771
  | .ca19853v20232771 =>
    ["(a) (1) An employer shall notify all employees that they may be eligible for VITA, CalFile, and state and federal antipoverty tax credits, including the federal and the California EITC, within one week before or after, or at the same time, that the employer provides an annual wage summary, including, but not limited to, a Form W-2 or a Form 1099, to any employee.",
    "(2) An employer shall send a second notification to all employees during the month of March of the same year in which the employer notified employees pursuant to paragraph (1).",
    "(b) (1) The state departments and agencies that serve those who may qualify for VITA or state and federal antipoverty tax credits, including the federal and the California EITC, as defined in subdivision (e) of Section 19852, shall notify their program recipients that they may be eligible for VITA, CalFile, and state and federal antipoverty tax credits, including the federal and the California EITC, at least once per year during the months of January through March, or, alternatively, shall provide both notifications during a regularly scheduled contact with a recipient by telephone, mail, or electronic communication, or by an in-person communication.",
    "(2) State departments or agencies that serve those who may qualify for VITA or state and federal antipoverty tax credits, including the federal and the California EITC, as defined in subdivision (e) of Section 19852, and that do not directly communicate with persons or households with persons who may qualify for VITA, CalFile, and state and federal antipoverty tax credits, including the federal and the California EITC, may communicate indirectly through agencies, districts, or regulated entities that serve eligible persons or households with eligible persons.",
    "(3) State departments or agencies that serve those who may qualify for VITA or state and federal antipoverty tax credits, including the federal EITC and the California EITC, as defined in subdivision (e) of Section 19852, are encouraged to develop the most effective method to provide notice to recipients of eligibility for VITA, CalFile, and state and federal antipoverty tax credits, including the federal and the California EITC, as long as the notice contains substantially the same language as the notice described in Section 19854.",
    "(c) (1) The employer shall provide the notifications required by subdivision (a) by handing them directly to the employee or mailing them to the employee’s last known address.",
    "(2) Any notice created by the employer shall include substantially the same language as the notice described in Section 19854.",
    "(3) The notification required by paragraph (2) of subdivision (a) may be sent electronically.",
    "(d) The employer shall not satisfy the notification required by subdivision (a) by posting a notice on an employee bulletin board or sending it through office mail. However, these methods of notification are encouraged to help inform all employees of VITA, CalFile, and state and federal antipoverty tax credit eligibility, including the federal and the California EITC.",
    "(e) (1) Notwithstanding subdivisions (c) and (d), the employer may provide the notification required by paragraph (1) of subdivision (a) via email to an email account of the employee’s choosing in PDF, JPEG, or other digital image file type format, if an employee affirmatively, and in writing or by electronic acknowledgment, opts into receipt of electronic statements or materials.",
    "(2) An employer may not discharge an employee or in any manner discriminate, retaliate, or take any adverse action against an employee who does not affirmatively, in writing or by electronic acknowledgment, opt into receipt of electronic statements or materials.",
    "(f) The amendments made to this section by Section 3 of Chapter 294 of the Statutes of 2016 shall apply to notices furnished on or after January 1, 2017.",
    "(g) The amendments made to this section by Section 10 of Chapter 55 of the Statutes of 2023 shall apply to notices furnished on or after January 1, 2024.",
    "(h) The amendments made to this section by the act adding this subdivision shall apply to notices furnished on or after January 1, 2024.",
    "(i) This section shall remain in effect only until January 1, 2029, and as of that date is repealed."]
  -- CA:19853@RTC19853.20232772
  | .ca19853v20232772 =>
    ["(a) (1) An employer shall notify all employees that they may be eligible for VITA, CalFile, and state and federal antipoverty tax credits, including the federal and the California EITC, within one week before or after, or at the same time, that the employer provides an annual wage summary, including, but not limited to, a Form W-2 or a Form 1099, to any employee.",
    "(2) An employer shall send a second notification to all employees during the month of March of the same year in which the employer notified employees pursuant to paragraph (1).",
    "(b) (1) The state departments and agencies that serve those who may qualify for VITA or state and federal antipoverty tax credits, including the federal and the California EITC, as defined in subdivision (e) of Section 19852, shall notify their program recipients that they may be eligible for VITA, CalFile, and state and federal antipoverty tax credits, including the federal and the California EITC, at least once per year during the months of January through March, or, alternatively, shall provide both notifications during a regularly scheduled contact with a recipient by telephone, mail, or electronic communication, or by an in-person communication.",
    "(2) State departments or agencies that serve those who may qualify for VITA or state and federal antipoverty tax credits, including the federal and the California EITC, as defined in subdivision (e) of Section 19852, and that do not directly communicate with persons or households with persons who may qualify for VITA, CalFile, and state and federal antipoverty tax credits, including the federal and the California EITC, may communicate indirectly through agencies, districts, or regulated entities that serve eligible persons or households with eligible persons.",
    "(3) State departments or agencies that serve those who may qualify for VITA or state and federal antipoverty tax credits, including the federal EITC and the California EITC, as defined in subdivision (e) of Section 19852, are encouraged to develop the most effective method to provide notice to recipients of eligibility for VITA, CalFile, and state and federal antipoverty tax credits, including the federal and the California EITC, as long as the notice contains substantially the same language as the notice described in Section 19854.",
    "(c) (1) The employer shall provide the notifications required by subdivision (a) by handing them directly to the employee or mailing them to the employee’s last known address.",
    "(2) Any notice created by the employer shall include substantially the same language as the notice described in Section 19854.",
    "(3) The notification required by paragraph (2) of subdivision (a) may be sent electronically.",
    "(d) The employer shall not satisfy the notification required by subdivision (a) by posting a notice on an employee bulletin board or sending it through office mail. However, these methods of notification are encouraged to help inform all employees of VITA, CalFile, and state and federal antipoverty tax credit eligibility, including the federal and the California EITC.",
    "(e) The amendments made to this section by Section 3 of Chapter 294 of the Statutes of 2016 shall apply to notices furnished on or after January 1, 2017.",
    "(f) The amendments made to this section by Section 10 of Chapter 55 of the Statutes of 2023 shall apply to notices furnished on or after January 1, 2024.",
    "(g) This section shall become operative on January 1, 2029."]
  -- CA:19854@RTC19854.20235511
  | .ca19854 =>
    ["(a) The notice required under Section 19853 to be furnished to employees and public assistance program recipients regarding the availability of the federal and the California EITC shall state substantially as follows:",
    "",
    "Based on your annual earning, you may be eligible for the following assistance:",
    "Voluntary Income Tax Assistance (VITA) Program – VITA is a free basic income tax return preparation program, for federal and state personal income tax returns, managed by the Internal Revenue Service and operated by Internal Revenue Service partners and trained volunteers.",
    "Federal Earned Income Tax Credit (federal EITC) – The federal EITC is a refundable credit for low-income working individuals and families. The federal EITC will not impact certain public assistance benefits. In addition, federal EITC payments are typically NOT used to determine eligibility for the following:",
    "(A) Medicaid.",
    "(B) Supplemental Security Income.",
    "(C) Supplemental Nutrition Assistance Program.",
    "(D) Low-income housing.",
    "(E) Temporary Assistance for Needy Families payments.",
    "To receive the federal EITC, you must file a federal tax return and fill out the EITC form, which can be found in the Federal Income Tax Return Booklet. For additional information on your eligibility to receive the federal EITC and other federal antipoverty tax credits, visit www.irs.gov.",
    "California Earned Income Tax Credit (California EITC) and Young Child Tax Credit (YCTC) – The California EITC and YCTC are refundable credits for low-income working individuals and families. The California EITC and YCTC are similar to the federal EITC and will not impact certain public assistance benefits.",
    "Foster Youth Tax Credit (FYTC) – The FYTC is a refundable credit for former and current foster youth between 18 and 25 years of age who were in foster care while 13 years of age or older. The FYTC will not impact certain public assistance benefits.",
    "To claim the California EITC, you must file a California Income Tax Return and fill out the California EITC form (Form FTB 3514) and attach it to your tax return. For additional information on the availability of the credit, including eligibility requirements, or form questions, visit www.ftb.ca.gov and enter “CalEITC” in the search box.",
    "You may also be eligible to have both your federal and state tax returns prepared and filed for free using VITA services. For additional information on the free tax filing service, and location and hours of operation, visit www.ftb.ca.gov and enter “VITA” in the search box.",
    "Additionally, you may be eligible to e-file your California return directly with the Franchise Tax Board for free using CalFile. For additional information on CalFile, visit www.ftb.ca.gov and enter “CalFile” in the search box.",
    "",
    "(b) The amendments made to this section by Chapter 294 of the Statutes of 2016 apply to notices furnished on or after January 1, 2017.",
    "(c) The amendments made to this section by the act adding this subdivision shall apply to notices furnished on or after January 1, 2024."]
  -- CA:19551.3@RTC19551.3.2023557
  | .ca19551x3 =>
    ["(a) The State Department of Social Services and the State Department of Health Care Services shall exchange data with the Franchise Tax Board upon request, including the name, date of birth, address, household or case identification number, and the individual taxpayer identification number or social security number of a program participant. The data provided shall remain confidential and shall be used only for purposes of informing individuals of the availability of the Volunteer Income Tax Assistance (VITA), CalFile, the federal Earned Income Tax Credit, the California Earned Income Tax Credit, and other federal and state antipoverty tax credits that are designed to alleviate poverty and tax burdens of low-income households, and for providing an estimate of potential state antipoverty tax credits to individuals.",
    "(b) Notwithstanding Section 19542 or any other law, for taxable years beginning on or after January 1, 2020, and before January 1, 2026, the Franchise Tax Board may, upon request, disclose the return information described in paragraph (1) to the State Department of Social Services and the State Department of Health Care Services.",
    "(1) Upon receipt of the information described in subdivision (a), the Franchise Tax Board may disclose the following:",
    "(A) Whether the program participant did not file a tax return.",
    "(B) Whether the program participant was claimed as a dependent on a tax return.",
    "(2) The information provided shall remain confidential and shall be used only for purposes of informing individuals of the availability of the Volunteer Income Tax Assistance (VITA), CalFile, the federal Earned Income Tax Credit, the California Earned Income Tax Credit, and other federal and state antipoverty tax credits that are designed to alleviate poverty and tax burdens of low-income households.",
    "(3) The Franchise Tax Board shall not disclose or provide any federal tax information.",
    "(c) (1) The State Department of Social Services and the State Department of Health Care Services that receive data from the Franchise Tax Board shall annually provide to the Franchise Tax Board, no later than January 1 of each calendar year, the results and findings of outreach conducted to measure whether the outreach achieves its intended purpose of increasing the number of claims for the federal Earned Income Tax Credit, the California Earned Income Tax Credit, and other state and federal antipoverty tax credits.",
    "(2) The results and findings of outreach conducted by the State Department of Social Services and the State Department of Health Care Services required under paragraph (1) shall include, but are not limited to, the following information:",
    "(A) The number of outreach contacts.",
    "(B) A description of each outreach program and the parameters of that program.",
    "(C) The number of individuals responding to outreach contacts referenced in subparagraph (A), if known.",
    "(d) For purposes of this section, the following shall apply:",
    "(1) “Voluntary Income Tax Assistance (VITA)” means the free basic income tax return preparation program, for federal and state personal income tax returns, managed by the Internal Revenue Service and operated by Internal Revenue Service partners and trained volunteers.",
    "(2) “CalFile” means the Franchise Tax Board’s free, direct, online program for taxpayers to complete and e-file their state personal income tax returns.",
    "(3) “Program participant” means any individual who receives benefits from a social services program administered by the State Department of Social Services or the State Department of Health Care Services.",
    "(e) An unauthorized disclosure or use of the information disclosed pursuant to this section is a misdemeanor pursuant to Section 19552."]
  -- CA:19001@RTC19001.19933126
  | .ca19001 =>
    ["Except as provided by Article 2 (commencing with Section 19021), the tax imposed under Part 10 (commencing with Section 17001) and Part 11 (commencing with Section 23001) shall be paid at the time and place fixed for filing the return (determined without regard to any extension of time for filing the return)."]
  -- CA:19009@RTC19009.199760517
  | .ca19009 =>
    ["(a) Whenever any person or employer who is required to collect, account for, and pay over any tax—",
    "(1) At the time and in the manner prescribed by law or regulations (A) fails to collect, truthfully account for, or pay over the tax, or (B) fails to make deposits, payments, or returns of the tax, and",
    "(2) Is notified, by notice delivered in hand or by registered mail of the failure,",
    "then all the requirements of subdivision (b) shall be complied with. In the case of a corporation, partnership, limited liability company, or trust, notice to an officer, partner, manager, member, or trustee, shall, for purposes of this section, be deemed to be sufficient notice to the corporation, partnership, limited liability company, or trust and to all officers, partners, managers, members, trustees, and employees thereof.",
    "(b) Any person or employer who is required to collect, account for, and pay over any tax imposed by Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001), if notice has been delivered to that person or employer in accordance with subdivision (a), shall collect the taxes, which become collectible after delivery of the notice, shall (not later than the end of the second banking day after any amount of the taxes is collected) deposit that amount in a separate account in a bank located within the limits of this state, and shall keep the amount of those taxes in that account until payment over to the Franchise Tax Board. The account shall be designated as a special fund in trust for the Franchise Tax Board, payable to the Franchise Tax Board by that person or employer as trustee.",
    "(c) Whenever the Franchise Tax Board is satisfied, with respect to any notification made under subdivision (a), that all requirements of law and regulations with respect to the taxes, will henceforth be complied with, it may cancel the notification. The cancellation shall take effect at the time as is specified in the notice of the cancellation."]
  -- CA:19008@RTC19008.20232091
  | .ca19008 =>
    ["(a) The Franchise Tax Board may, in cases of financial hardship, enter into installment payment agreements with any taxpayer under which that taxpayer is allowed to make payment of any liability imposed or collected under Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part, including any additions to tax, interest, penalties, fees, and any other amounts relating to the imposed liability, in installment payments, pursuant to the agreement, if the Franchise Tax Board determines that the agreement will facilitate full or partial collection of the liability.",
    "(b) In the case of a liability of an individual under Part 10 (commencing with Section 17001) or this part, the Franchise Tax Board shall enter into an agreement to accept the full payment of the liability in installments if, as of the date the individual offers to enter into the agreement, all of the following apply:",
    "(1) The aggregate amount of the liability (determined without regard to interest, penalties, additions to the tax, and additional amounts) does not exceed twenty-five thousand dollars ($25,000).",
    "(2) The taxpayer (and, if the liability relates to a joint return, the taxpayer’s spouse) has not during any of the preceding five taxable years done any of the following:",
    "(A) Failed to file any return of liability imposed under Part 10 (commencing with Section 17001) or this part.",
    "(B) Failed to satisfy any term of an installment agreement under this section for payment of any liability imposed by Part 10 (commencing with Section 17001) or this part.",
    "(3) The Franchise Tax Board determines that the taxpayer is financially unable to pay the liability in full when due, and the taxpayer submits any information as the Franchise Tax Board may require to make this determination.",
    "(4) The agreement requires full payment of the liability within five years.",
    "(5) The taxpayer agrees to comply with the provisions of this part and Part 10 (commencing with Section 17001) for the period the agreement is in effect.",
    "(c) (1) (A) Failure by a taxpayer to comply fully with the terms of the installment payment agreement shall render the agreement null and void, unless the Franchise Tax Board determines that the failure was due to a reasonable cause, and the total amount of tax, interest, and all penalties shall be immediately due and payable. Except in any case where the Franchise Tax Board finds collection of the tax to which an installment payment agreement relates to be in jeopardy, or there is a mutual consent to terminate, alter, or modify the agreement, the agreement shall not be considered null and void, or otherwise terminated, unless both of the following occur:",
    "(i) A notice of termination is provided to the taxpayer not later than 30 days before the date of termination.",
    "(ii) The notice includes an explanation of why the Franchise Tax Board intends to terminate the agreement.",
    "(B) This paragraph shall apply only to agreements entered into before January 1, 2024.",
    "(2) (A) (i) The Franchise Tax Board may alter, modify, or terminate an agreement entered into under this section if any of the following apply:",
    "(I) Information that the taxpayer provided to the Franchise Tax Board before the date the agreement was entered into was inaccurate or incomplete.",
    "(II) The Franchise Tax Board determines that the collection of any liability to which an agreement under this section relates is in jeopardy.",
    "(III) The Franchise Tax Board determines that the financial condition of a taxpayer with whom the Franchise Tax Board has entered into an agreement has significantly changed.",
    "(IV) The taxpayer fails to make an installment payment at the time the installment payment is due under the agreement.",
    "(V) The taxpayer fails to file a required tax return under this part or pay any other liability at the time that the liability is due.",
    "(VI) The taxpayer fails to provide a financial condition update upon the Franchise Tax Board’s request.",
    "(ii) The Franchise Tax Board may modify or alter an agreement under this section to add a liability that the taxpayer fails to pay at the time that the liability is due.",
    "(iii) If a taxpayer is currently in an installment agreement under subdivision (a) or (b), the Franchise Tax Board may require financial hardship to alter or modify the installment agreement.",
    "(iv) (I) Except as provided in subclause (II), the Franchise Tax Board shall not alter, modify, or terminate any agreement under this paragraph unless both of the following occur:",
    "(ia) A notice of the alteration, modification, or termination is provided to the taxpayer not later than 30 days before the date of that action.",
    "(ib) The notice includes an explanation of the rationale of the Franchise Tax Board for altering, modifying, or terminating the agreement.",
    "(II) In any case where the Franchise Tax Board finds collection of the liability to which an installment payment agreement relates to be in jeopardy, the Franchise Tax Board may terminate the installment agreement and issue demand for immediate payment of the liability or the deficiency declared to be in jeopardy.",
    "(B) This paragraph shall apply only to agreements entered into on or after January 1, 2024.",
    "(d) No levy may be issued on the property or rights to property of any person with respect to any unpaid liability:",
    "(1) During the period that an offer by the taxpayer for an installment agreement under this section for payment of the unpaid liability is pending with the Franchise Tax Board.",
    "(2) If the offer is rejected by the Franchise Tax Board, during the 30 days thereafter and, if a request for review of the rejection is filed within the 30 days, during the period that the review is pending.",
    "(3) During the period that the installment agreement for payment of the unpaid liability is in effect.",
    "(4) If the agreement is terminated by the Franchise Tax Board, during the 30 days thereafter (and, if a request for review of the termination is filed within the 30 days, during the period that the review is pending).",
    "(5) This subdivision shall not apply with respect to any of the following:",
    "(A) Any unpaid liability if either of the following occurs:",
    "(i) The taxpayer files a written notice with the Franchise Tax Board that waives the restriction imposed by this subdivision on levy with respect to the liability.",
    "(ii) The Franchise Tax Board finds that the collection of that liability is in jeopardy.",
    "(B) Any levy that was first issued before the date that the applicable proceeding under this subdivision commenced.",
    "(C) At the discretion of the Franchise Tax Board, any unpaid liability for which the taxpayer makes an offer of an installment agreement subsequent to a rejection of an offer of an installment agreement with respect to that unpaid liability (or to any review thereof).",
    "(D) The period of limitation under Section 19371 shall be suspended for the period during which the Franchise Tax Board is prohibited under this subdivision from making a levy.",
    "(e) The Taxpayers’ Rights Advocate shall establish procedures for an independent departmental administrative review for the rejection of the offer of an installment payment and for installment payment agreements that are rendered null and void, or otherwise terminated under this section, for taxpayers that request that review. This administrative review shall not be subject to Chapter 4.5 (commencing with Section 11400) of Part 1 of Division 3 of the Government Code. Unless review is requested by the taxpayer within 30 days of the date of rejection of the offer of an installment agreement or termination of the installment agreement, this administrative review shall not stay collection of the liability to which the installment payment agreement relates.",
    "(f) The Franchise Tax Board shall review a representative sample of existing installment agreements entered into under this section at least once every two years to ensure taxpayers are in compliance with the terms of the agreement.",
    "(g) (1) The Franchise Tax Board may prescribe regulations as necessary or appropriate to carry out the purposes of this section.",
    "(2) The Administrative Procedure Act (Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code) shall not apply to any standard, criterion, procedure, determination, rule, notice, guideline, or any other guidance established or issued by the Franchise Tax Board pursuant to this section."]
  -- CA:19006@RTC19006.201650107
  | .ca19006 =>
    ["(a) The spouse who controls the disposition of or who receives or spends community income as well as the spouse who is taxable on the income is liable for the payment of the taxes imposed by Part 10 (commencing with Section 17001) on that income.",
    "(b) Whenever a joint return is filed by spouses, the liability for the tax on the aggregate income is joint and several. The liability may be revised by a court in a proceeding for dissolution of the marriage or for termination of the registered domestic partnership of the spouses, provided:",
    "(1) The order revising tax liability may not relieve a spouse of tax liability on income earned by or subject to the exclusive management and control of the spouse. The liability of the spouse for the tax, penalties, and interest due for the taxable year shall be in the same ratio to total tax, penalties, and interest due for the taxable year as the income earned by or subject to the management and control of the spouse is to total gross income reportable on the return.",
    "(2) The order revising tax liability:",
    "(A) Must separately state the income tax liabilities for the taxable years for which revision of tax liability is granted.",
    "(B) Shall not revise a tax liability that has been fully paid prior to the effective date of the order; however, any unpaid amount may be revised.",
    "(C) Shall become effective when the Franchise Tax Board is served with or acknowledges receipt of the order.",
    "(D) Shall not be effective if the gross income reportable on the return exceeds one hundred fifty thousand dollars ($150,000) or the amount of tax liability the spouse is relieved of exceeds seven thousand five hundred dollars ($7,500), unless a tax revision clearance certificate is obtained from the Franchise Tax Board and filed with the court.",
    "(c) Notwithstanding subdivisions (a) and (b), whenever a joint return is filed by spouses and the tax liability is not fully paid, that liability, including interest and penalties, may be revised by the Franchise Tax Board as to one spouse.",
    "(1) However, the liability shall not be revised:",
    "(A) To relieve a spouse of tax liability on income earned by or subject to the exclusive management and control of the spouse. The liability of the spouse for the tax, penalties, and interest due for the taxable year shall be in the same ratio to total tax, penalties, and interest due for the taxable year as the income earned by or subject to the management and control of the spouse is to total gross income reportable on the return.",
    "(B) To relieve a spouse of liability below the amount actually paid on the liability prior to the granting of relief, including credit from any other taxable year available for application to the liability.",
    "(2) The liability may be revised only if the spouse whose liability is to be revised establishes that he or she did not know of, and had no reason to know of, the nonpayment at the time the return was filed. For purposes of this paragraph, “reason to know” means whether or not a reasonably prudent person would have had reason to know of the nonpayment.",
    "(3) For purposes of this section, the determination of the spouse to whom items of gross income are attributable shall be made without regard to community property laws.",
    "(4) The determination of the Franchise Tax Board as to whether the liability is to be revised as to one spouse shall be made not less than 30 days after notification of the other spouse and shall be based upon whether, under all of the facts and circumstances surrounding the nonpayment, it would be inequitable to hold the spouse requesting revision liable for the nonpayment. Any action taken under this section shall be treated as though it were action on a protest taken under Section 19044 and shall become final upon the expiration of 30 days from the date that notice of the action is mailed to both spouses, unless, within that 30-day period, one or both spouses appeal the determination to the board as provided in Section 19045.",
    "(5) This subdivision shall apply to all taxable years subject to the provisions of this part, but shall not apply to any taxable year which has been closed by a statute of limitations, res judicata, or otherwise."]
  -- CA:19101@RTC19101.200086324
  | .ca19101 =>
    ["(a) If any amount of tax imposed by Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001), is not paid on or before the last date prescribed for payment, interest on that amount at the adjusted annual rate established under Section 19521 shall be paid for the period from that last date to the date paid.",
    "(b) For purposes of this article, the last date prescribed for payment of the tax shall be determined under Chapter 4 (commencing with Section 19001), with the application of the following rules:",
    "(1) The last date prescribed for payment shall be determined without regard to any extension of time for payment or any installment agreement entered into under Section 19008.",
    "(2) The last date prescribed for payment shall be determined without regard to any notice and demand for payment issued, by reason of jeopardy as provided in Article 5 (commencing with Section 19081), prior to the last date otherwise prescribed for that payment.",
    "(3) In all other cases in which the last date for payment is not otherwise prescribed, the last date for payment shall be deemed to be the date the liability for tax arises (and in no event shall be later than the date notice and demand for the tax is made by the Franchise Tax Board).",
    "(c) Except as provided in this article:",
    "(1) Interest prescribed under this article on any tax shall be paid upon notice and demand, and shall be assessed, collected, and paid in the same manner as taxes. Any reference in Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part (except Article 3 (commencing with Section 19031), relating to deficiency assessments) to any tax imposed by Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) shall be deemed also to refer to interest imposed by this article on that tax.",
    "(2) (A) Interest shall be imposed under subdivision (a) in respect to any assessable penalty, additional amount, or addition to the tax (other than an addition to tax imposed under Section 19131, 19132, or 19164) only if that assessable penalty, additional amount, or addition to the tax is not paid within 15 calendar days from the date of notice and demand therefor, and in that case interest shall be imposed only for the period from the date of the notice and demand to the date of payment.",
    "(B) Interest shall be imposed under this article with respect to any addition to tax imposed by Section 19131 (relating to failure to file a return on or before the due date), Section 19132 (relating to underpayment of tax), or Section 19164 (relating to imposition of the accuracy-related penalty), for the period that:",
    "(i) Begins on the date on which the return of the tax with respect to which that addition to tax is imposed is required to be filed (including any extensions), and",
    "(ii) Ends on the date of payment of that addition to tax.",
    "(3) If notice and demand is made for payment of any amount and if that amount is paid within 15 calendar days after the date of the notice and demand, interest under this article on the amount so paid shall not be imposed for the period after the date of the notice and demand.",
    "(d) This article shall not apply to any failure to pay estimated tax required by Section 19025 or 19136."]
  -- CA:19109@RTC19109.20123822
  | .ca19109 =>
    ["(a) If the Franchise Tax Board extends for any period the time for filing a return under Section 18572 or subdivision (a) of Section 18567 and the time for paying the tax under Section 18572 or subdivision (c) of Section 18567 (and waives any penalties relating to the failure to so file or so pay) for any taxpayer located in a presidentially declared disaster area or any county or city in this state which is proclaimed by the Governor to be in a state of emergency that incurred a loss, the Franchise Tax Board shall abate for that period the assessment of any interest prescribed under this article on that tax.",
    "(b) (1) The Franchise Tax Board may, after written request by a taxpayer, abate the interest on any deficiency or related to a proposed deficiency described in Section 19033 or on a payment of tax to the extent that interest is attributable in whole or in part to the Franchise Tax Board’s delay in the mailing of a notice or other correspondence that requires a response from a taxpayer, in connection with a presidentially declared disaster area, or any county or city in this state that is proclaimed by the Governor to be in a state of emergency.",
    "(2) (A) Except as provided in paragraph (4), after the Franchise Tax Board mails its notice of determination not to abate interest, a taxpayer may appeal the Franchise Tax Board’s determination to the board within the following period, as applicable:",
    "(i) Thirty days in the case of any unpaid interest described under paragraph (1).",
    "(ii) Ninety days in the case of any paid interest described under paragraph (1).",
    "(B) The board shall have jurisdiction over the appeal to determine whether the Franchise Tax Board’s failure to abate interest under this subdivision was an abuse of discretion, and may order an abatement.",
    "(3) If the Franchise Tax Board fails to mail its notice of determination on a request to abate interest within six months after the request is filed, it shall be considered that the Franchise Tax Board has determined not to abate interest and the taxpayer may appeal that determination to the board. This paragraph shall not apply to requests for abatement of interest made under paragraph (4).",
    "(4) A request for abatement of interest related to a proposed deficiency may be made with the written protest of the underlying proposed deficiency filed under Section 19041 or with an appeal to the board under Section 19045 in the form and manner required by the Franchise Tax Board. The action of the Franchise Tax Board denying any portion of the request for abatement of interest related to the proposed deficiency shall be considered as part of the appeal of the action of the Franchise Tax Board on the protest of the proposed deficiency. If the taxpayer filed an appeal from the Franchise Tax Board’s action on the protest of a proposed deficiency and the deficiency is final pursuant to Section 19048, the taxpayer may not thereafter request an abatement of interest accruing prior to the time the deficiency is final. The taxpayer, however, may thereafter request an abatement pursuant to this subdivision limited to the interest accruing after the deficiency is final.",
    "(5) This subdivision shall apply to requests for abatement of interest made on or after the effective date of the act adding this paragraph.",
    "(c) For purposes of this section, the term “presidentially declared disaster area” means, with respect to any taxpayer, any area which the President has determined warrants assistance by the federal government under the Disaster Relief and Emergency Assistance Act."]
  -- CA:19116@RTC19116.2011144
  | .ca19116 =>
    ["(a) In the case of an individual who files a return of tax imposed under Part 10 (commencing with Section 17001) for a taxable year on or before the due date for the return, including extensions, if the Franchise Tax Board does not provide a notice to the taxpayer specifically stating the taxpayer’s liability and the basis of the liability before the close of the notification period, the Franchise Tax Board shall suspend the imposition of any interest, penalty, addition to tax, or additional amount with respect to any failure relating to the return which is computed by reference to the period of time the failure continues to exist and which is properly allocable to the suspension period.",
    "(b) For purposes of this section:",
    "(1) Except as provided in subdivision (e), “notification period” means the 36-month period beginning on the later of either of the following:",
    "(A) The date on which the return is filed.",
    "(B) The due date of the return without regard to extensions.",
    "(2) “Suspension period” means the period beginning on the day after the close of the notification period and ending on the date which is 15 days after the date on which notice described in subdivision (a) is provided by the Franchise Tax Board.",
    "(3) If, after the return for a taxable year is filed, the taxpayer provides to the Franchise Tax Board one or more signed written documents showing that the taxpayer owes an additional amount of tax for the taxable year, paragraph (1) shall be applied by substituting the date the last of the documents was provided for the date on which the return was filed.",
    "(c) This section shall be applied separately with respect to each item or adjustment.",
    "(d) This section shall not apply to any of the following:",
    "(1) Any penalty imposed by Section 19131.",
    "(2) Any penalty imposed by Section 19132.",
    "(3) Any interest, penalty, addition to tax, or additional amount involving fraud.",
    "(4) Any interest, penalty, addition to tax, or additional amount with respect to any tax liability shown on the return.",
    "(5) Any criminal penalty.",
    "(6) Any interest, penalty, addition to tax, or additional amount with respect to any gross misstatement.",
    "(7) Any interest, penalty, addition to tax, or additional amount relating to any reportable transaction with respect to which the requirements of Section 6664(d)(2)(A) of the Internal Revenue Code are not met, and any listed transaction, as defined in Section 6707A(c) of the Internal Revenue Code.",
    "(8) Any interest, penalty, addition to tax, or additional amount relating to any abusive tax avoidance transaction, as defined in Section 19777, as amended by the act adding this paragraph.",
    "(e) For taxpayers required by subdivision (a) of Section 18622 to report a change or correction by the Commissioner of Internal Revenue or other officer of the United States or other competent authority the following rules shall apply:",
    "(1) The notification period under subdivision (a) shall be either of the following:",
    "(A) One year from the date the notice required by Section 18622 is filed with the Franchise Tax Board by the taxpayer or the Internal Revenue Service, if the taxpayer or the Internal Revenue Service reports that change or correction within six months after the final federal determination.",
    "(B) Two years from the date when the notice required by Section 18622 is filed with the Franchise Tax Board by the taxpayer or the Internal Revenue Service, if after the six-month period required in Section 18622, a taxpayer or the Internal Revenue Service reports a change or correction.",
    "(2) The suspension period under subdivision (a) shall mean the period beginning on the day after the close of the notification period under paragraph (1) and ending on the date which is 15 days after the date on which notice described in subdivision (a) is provided by the Franchise Tax Board.",
    "(f) For notices sent after January 1, 2004, this section does not apply to taxpayers with taxable income greater than two hundred thousand dollars ($200,000) that have been contacted by the Franchise Tax Board regarding the use of a potentially abusive tax shelter as defined by Section 19777, as added by Chapter 656 of the Statutes of 2003 and amended by Section 331 of Chapter 183 of the Statutes of 2004.",
    "(g) This section shall apply to taxable years ending after October 10, 1999.",
    "(h) The amendments made to this section by Chapter 691 of the Statutes of 2005 shall apply to notices sent after January 1, 2005.",
    "(i) (1) The amendments made to paragraph (1) of subdivision (b) by Chapter 14 of the Statutes of 2010 shall apply to notices provided after January 1, 2011.",
    "(2) Paragraph (3) of subdivision (b), as added by Chapter 14 of the Statutes of 2010, shall apply to documents provided on or after January 1, 2011.",
    "(3) Paragraph (8) of subdivision (d), as added by the act adding this paragraph, shall apply to notices provided, or amended returns filed, on or after January 1, 2012."]
  -- CA:19117@RTC19117.199993119
  | .ca19117 =>
    ["(a) The Franchise Tax Board shall include with each notice to an individual taxpayer which includes an amount of interest required to be paid by the taxpayer under this part information with respect to the section under which interest is imposed and a description of how the interest is computed. Upon the request of the taxpayer, the Franchise Tax Board shall also provide a computation of the interest.",
    "(b) This section shall apply to any notice issued after December 31, 2001."]
  -- CA:19107@RTC19107.201650109
  | .ca19107 =>
    ["Where an overpayment is made by any individual for any year, and a deficiency is owing from the spouse of the taxpayer for the same year, and both spouses notify the Franchise Tax Board in writing prior to the expiration of the time within which credit for the overpayment may be allowed that the overpayment may be credited against the deficiency, no interest shall be assessed on that portion of the deficiency as is extinguished by the credit for the period of time subsequent to the date the overpayment was made."]
  -- CA:19108@RTC19108.19933126
  | .ca19108 =>
    ["(a) Where an overpayment is made by any taxpayer for any year, and a deficiency is owing from the same taxpayer for any other year, the overpayment, if the period within which credit for the overpayment may be allowed has not expired, shall be credited on the deficiency, if the period within which assessment of the deficiency may be proposed has not expired, and the balance, if any, shall be credited or refunded to the taxpayer. No interest shall be assessed on the portion of the deficiency as is extinguished by the credit for the period of time subsequent to the date the overpayment was made.",
    "(b) For the purposes of this section the returns of a decedent and his or her estate shall be considered returns of the same taxpayer and the returns for the decedent and his or her estate filed for the year of death shall be considered returns for different taxable years.",
    "(c) This section is not intended, nor shall it be construed, as a limitation on the Franchise Tax Board’s right to offset or recoup barred assessments against overpayments."]
  -- CA:19113@RTC19113.19933126
  | .ca19113 =>
    ["If any portion of a tax is satisfied by credit of an overpayment, then no interest shall be imposed under this article on the portion of the tax so satisfied for any period during which, if the credit had not been made, interest would have been allowable with respect to the overpayment."]
  -- CA:19114@RTC19114.19933126
  | .ca19114 =>
    ["Interest prescribed under this article on any tax may be assessed and collected at any time during the period within which the tax to which the interest relates may be collected."]
  -- CA:19255@RTC19255.201686286
  | .ca19255 =>
    ["(a) Except as otherwise provided in subdivisions (b) and (e), after 20 years have lapsed from the date the latest tax liability for a taxable year or the date any other liability that is not associated with a taxable year becomes “due and payable” within the meaning of Section 19221, the Franchise Tax Board may not collect that amount and the taxpayer’s liability to the state for that liability is abated by reason of lapse of time. Any actions taken by the Franchise Tax Board to collect an uncollectible liability shall be released, withdrawn, or otherwise terminated by the Franchise Tax Board, and no subsequent administrative or civil action shall be taken or brought to collect all or part of that uncollectible amount. Any amounts received in contravention of this section shall be considered an overpayment that may be credited and refunded in accordance with Article 1 (commencing with Section 19301) of Chapter 6.",
    "(b) If a timely civil action filed pursuant to Article 2 of Chapter 6 of this part is commenced, or a claim is filed in a probate action, the period for which the liability is collectable shall be extended and shall not expire until that liability, probate claim, or judgment against the taxpayer arising from that liability is satisfied or becomes unenforceable under the laws applicable to the enforcement of civil judgments.",
    "(c) For purposes of this section, both of the following apply:",
    "(1) “Tax liability” means a liability imposed under Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part, and includes any additions to tax, interest, penalties, fees and any other amounts relating to the imposed liability.",
    "(2) If more than one liability is “due and payable” for a particular taxable year, with the exception of a liability resulting from a penalty imposed under Section 19777.5, the “due and payable” date that is later in time shall be the date upon which the 20-year limitation of subdivision (a) commences.",
    "(d) This section does not apply to amounts subject to collection by the Franchise Tax Board pursuant to Article 5.5 or 7 of this chapter, or any other amount that is not a tax imposed under Part 10 or Part 11, but which the Franchise Tax Board is collecting as though it were a final personal income tax delinquency.",
    "(e) (1) The expiration of the period of limitation on collection under this section shall be suspended for the following periods:",
    "(A) The period during which the Franchise Tax Board is prohibited by reason of a bankruptcy case from collecting, plus six months thereafter.",
    "(B) The period described under subdivision (d) of Section 19008 relating to installment payment agreements.",
    "(C) The period during which collection is postponed by operation of law under Section 18571, related to postponement by reason of service in a combat zone, or under Section 18572, related to postponement by reason of presidentially declared disaster or terroristic or military action.",
    "(D) During any other period during which collection of a tax is suspended, postponed, or extended by operation of law.",
    "(2) A suspension of the period of limitation under this subdivision applies with respect to both parties of any liability that is joint and several.",
    "(f) This section shall be applied on and after July 1, 2006, to any liability “due and payable” before, on, or after that date."]
  -- CA:19131@RTC19131.20101444
  | .ca19131 =>
    ["(a) If any taxpayer fails to make and file a return required by this part on or before the due date of the return or the due date as extended by the Franchise Tax Board, then, unless it is shown that the failure is due to reasonable cause and not due to willful neglect, 5 percent of the tax shall be added to the tax for each month or fraction thereof elapsing between the due date of the return (determined without regard to any extension of time for filing) and the date on which filed, but the total penalty may not exceed 25 percent of the tax. In the case of a commencing corporation, the penalty shall apply to all tax accruable on the due date of the return. The penalty so added to the tax shall be due and payable upon notice and demand from the Franchise Tax Board.",
    "(b) In the case of an individual or fiduciary who fails to file a return of tax required by this part within 60 days of the date prescribed for filing of that return (determined with regard to any extension of time for filing), unless it is shown that the failure is due to reasonable cause and not due to willful neglect, this penalty may not be less than the lesser of one hundred thirty-five dollars ($135) or 100 percent of the amount of tax required to be shown on the return.",
    "(c) For purposes of this section, the amount of tax required to be shown on the return shall be reduced by the amount of any part of the tax which is paid on or before the date prescribed for payment of the tax and by the amount of any credit against the tax which may be claimed upon the return.",
    "(d) If any failure to file any return is fraudulent, subdivision (a) shall be applied by:",
    "(1) Substituting “15 percent” for “5 percent,” and",
    "(2) Substituting “75 percent” for “25 percent.”",
    "(e) This section does not apply to any failure to pay any estimated tax required by Section 19025 or 19136.",
    "(f) (1) The penalty described in this section is presumed not to apply if, with respect to the same taxable year, all of the following conditions are met:",
    "(A) A taxpayer fails to make and file a return required by this part on or before the due date of the return, determined with regard to any extension of time for filing, and fails to make and file a return required by Section 6012 of the Internal Revenue Code on or before the due date of the return, determined with regard to any extension of time for filing.",
    "(B) The Franchise Tax Board proposes a deficiency assessment that is based upon a final federal determination.",
    "(C) The Commissioner of Internal Revenue or other officer of the United States determines that the penalty described in Section 6651(a)(1) of the Internal Revenue Code does not apply because the failure to file the federal return on or before the date prescribed for its filing was due to reasonable cause and not due to willful neglect.",
    "(2) The Franchise Tax Board may rebut the presumption described in paragraph (1) by establishing, by a preponderance of the evidence, that the taxpayer’s failure to make and file a return required by this part was not due to reasonable cause or was due to willful neglect."]
  -- CA:19132@RTC19132.199832250
  | .ca19132 =>
    ["(a) (1) Unless it is shown that the failure is due to reasonable cause and not due to willful neglect, a penalty computed in accordance with paragraph (2) is hereby imposed in the case of failure to pay any of the following:",
    "(A) The amount shown as tax on any return on or before the date prescribed for payment of that tax determined with regard to any extension of time for payment.",
    "(B) Any amount in respect of any tax required to be shown on a return which is not so shown including an assessment made pursuant to Section 19051 within 15 days of the date of the notice and demand therefor.",
    "(C) The amount required to be paid by Section 19021, if applicable, that is not paid.",
    "(D) The amount required to be paid by Section 17941 or 23091, if applicable, that is not paid.",
    "(E) The amount required to be paid by Section 17948 or 23097, if applicable, that is not paid.",
    "(2) The penalty imposed under paragraph (1) shall consist of both of the following:",
    "(A) Five percent of the total tax unpaid as defined in subdivision (c).",
    "(B) An amount computed at the rate of 0.5 percent per month of the “remaining tax” as defined in subdivision (d) for each additional month or fraction thereof not to exceed 40 months during which the “remaining tax” is greater than zero.",
    "(3) The aggregate amount of penalty imposed by this subdivision shall not exceed 25 percent of the total unpaid tax and shall be due and payable upon notice and demand by the Franchise Tax Board. The tender of a check or money order does not constitute payment of the tax for purposes of this section unless the check or money order is paid on presentment.",
    "(b) The penalty prescribed by subdivision (a) shall not be assessed if, for the same taxable year, the sum of any penalties imposed under Section 19131 relating to failure to file return and Section 19133 relating to failure to file return after demand is equal to or greater than the subdivision (a) penalty. In the event the penalty imposed under subdivision (a) is greater than the sum of any penalties imposed under Sections 19131 and 19133, the penalty imposed under subdivision (a) shall be the amount which exceeds the sum of any penalties imposed under Sections 19131 and 19133.",
    "(c) For purposes of this section, total tax unpaid means the amount of tax shown on the return reduced by both of the following:",
    "(1) The amount of any part of the tax which is paid on or before the date prescribed for payment of the tax.",
    "(2) The amount of any credit against the tax which may be claimed upon the return.",
    "(d) For purposes of this section, “remaining tax” means total tax unpaid reduced by the amount of any payment of the tax.",
    "(e) If the amount required to be shown as a tax on a return is less than the amount shown as tax on that return, subdivisions (a), (c), and (d) shall be applied by substituting that lower amount.",
    "(f) No interest shall accrue on the portion of the penalty prescribed in subparagraph (B) of paragraph (2) of subdivision (a).",
    "(g) The amendments made by the act adding this subdivision are operative for notices issued on or after January 1, 1998."]
  -- CA:19133@RTC19133.19933126
  | .ca19133 =>
    ["If any taxpayer fails or refuses to furnish any information requested in writing by the Franchise Tax Board or fails or refuses to make and file a return required by this part upon notice and demand by the Franchise Tax Board, then, unless the failure is due to reasonable cause and not willful neglect, the Franchise Tax Board may add a penalty of 25 percent of the amount of tax determined pursuant to Section 19087 or of any deficiency tax assessed by the Franchise Tax Board concerning the assessment of which the information or return was required."]
  -- CA:19135@RTC19135.20123133
  | .ca19135 =>
    ["(a) (1) The Franchise Tax Board shall impose a penalty of two thousand dollars ($2,000) per taxable year whenever an entity described in paragraph (2) is doing business in this state, within the meaning of Section 23101, and fails to make and file a return as required by this part, within 60 days after the Franchise Tax Board sends the taxpayer a notice and demand to file the required tax return, unless the failure is due to reasonable cause and not willful neglect.",
    "(2) (A) A foreign corporation or a foreign limited liability company that fails to qualify to do business in this state or whose powers, rights, and privileges have been forfeited.",
    "(B) A domestic corporation or a domestic limited liability company that has been suspended.",
    "(b) The penalty shall be in addition to any other penalty that may be due under this part."]
end TaxLaw.StateProcedureSanDiegoJusticeLaw
