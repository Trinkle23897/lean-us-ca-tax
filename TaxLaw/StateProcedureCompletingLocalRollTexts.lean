import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.StateProcedureCompletingLocalRollLaw
open Lean

inductive Code where
  | ca405
  | ca610
  | ca613
  | ca602
  | ca606
  | ca616
  | ca619
  | ca620
  | ca621
  | ca619x2
  | ca647
  | ca401x4
  | ca401x6
  | ca401x8
  | ca401x16
  | ca401x20
  | ca402x1
  | ca421
  | ca422
  | ca421x5
  | ca422x7
  | ca423
  | ca439x2
  | ca426
  | ca439x3
  | ca423x3
  | ca423x7
  | ca423x8
  | ca423x5
  | ca431
  | ca434x1
  | ca434x5
  | ca435
  | ca437
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .ca405 => "405"
  | .ca610 => "610"
  | .ca613 => "613"
  | .ca602 => "602"
  | .ca606 => "606"
  | .ca616 => "616"
  | .ca619 => "619"
  | .ca620 => "620"
  | .ca621 => "621"
  | .ca619x2 => "619.2"
  | .ca647 => "647"
  | .ca401x4 => "401.4"
  | .ca401x6 => "401.6"
  | .ca401x8 => "401.8"
  | .ca401x16 => "401.16"
  | .ca401x20 => "401.20"
  | .ca402x1 => "402.1"
  | .ca421 => "421"
  | .ca422 => "422"
  | .ca421x5 => "421.5"
  | .ca422x7 => "422.7"
  | .ca423 => "423"
  | .ca439x2 => "439.2"
  | .ca426 => "426"
  | .ca439x3 => "439.3"
  | .ca423x3 => "423.3"
  | .ca423x7 => "423.7"
  | .ca423x8 => "423.8"
  | .ca423x5 => "423.5"
  | .ca431 => "431"
  | .ca434x1 => "434.1"
  | .ca434x5 => "434.5"
  | .ca435 => "435"
  | .ca437 => "437"

def Code.words : Code → List String
  -- CA:405@RTC405.198126111.5
  | .ca405 =>
    ["(a) Annually, the assessor shall assess all the taxable property in his county, except state-assessed property, to the persons owning, claiming, possessing, or controlling it on the lien date.",
    "The assessor may assess the property on the secured roll to the person owning, claiming, possessing or controlling it for the ensuing fiscal year.",
    "(b) The assessor may assess all taxable property in his county on the unsecured roll jointly to both the lessee and lessor of such property.",
    "(c) Notices of assessment and tax bills relating to jointly assessed property on the unsecured roll shall be mailed to both the lessee and the lessor at their latest addresses known to the assessor."]
  -- CA:610@RTC610.19923951
  | .ca610 =>
    ["(a) Land once described on the roll need not be described a second time, but any person, claiming and desiring to be assessed for it, may have his or her name inserted with that of the assessee.",
    "(b) A person is “claiming” property for purposes of subdivision (a) only if he or she provides the assessor with one of the following supporting documents:",
    "(1) A certified copy of a deed, judgment, or other instrument that creates or legally verifies that person’s ownership interest in the property.",
    "(2) A certified copy of a document creating that person’s security interest in the property.",
    "(3) His or her declaration, under penalty of perjury, that he or she currently has possession of the property and intends to be assessed for the property in order to perfect a claim in adverse possession."]
  -- CA:613@RTC613.19853169
  | .ca613 =>
    ["A mistake in the name of the owner or supposed owner of real estate does not render invalid an assessment or any deed to a purchaser at a tax sale.",
    "A mistake in the name of an owner or supposed owner of property on the unsecured roll which does not prevent the person from reasonably ascertaining that he or she is the assessee does not render invalid an assessment or any tax sale."]
  -- CA:602@RTC602.199994113
  | .ca602 =>
    ["This local roll shall show:",
    "(a) The name and address, if known, of the assessee. The assessor is not required to maintain electronic mail addresses.",
    "(b) Land, by legal description.",
    "(c) A description of possessory interests sufficient to identify them.",
    "(d) Personal property. A failure to enumerate personal property in detail does not invalidate the assessment.",
    "(e) The assessed value of real estate, except improvements.",
    "(f) The assessed value of improvements on the real estate.",
    "(g) The assessed value of improvements assessed to any person other than the owner of the land.",
    "(h) The assessed value of possessory interests.",
    "(i) The assessed value of personal property, other than intangibles.",
    "(j) The revenue district in which each piece of property assessed is situated.",
    "(k) The total taxable value of all property assessed, exclusive of intangibles.",
    "(l) Any other things required by the board."]
  -- CA:606@RTC606.20136074
  | .ca606 =>
    ["(a) Except as provided in subdivisions (b) and (c), when any tract of land is situated in two or more revenue districts, the part in each district shall be separately assessed.",
    "(b) Where the owner of two or more contiguous parcels comprising the tract is identical, and the full value of any parcel is less than fifty thousand dollars ($50,000), that parcel may be combined with the contiguous parcel with the greatest assessed valuation.",
    "(c) Where the owner of two or more contiguous parcels comprising the tract is identical, and the tract of land is being used for a single-family residence and constitutes 45,000 square feet or less, the smallest parcel may be combined with the largest contiguous parcel."]
  -- CA:616@RTC616.1966147
  | .ca616 =>
    ["On or before July 1, annually, the assessor shall complete the local roll. He shall make and subscribe an affidavit on the roll substantially as follows:",
    "“I, ____, Assessor of ____ County, swear that between the lien date and July 1, 19____, I have made diligent inquiry and examination to ascertain all the property within the county subject to assessment by me, and that it has been assessed on the roll, according to the best of my judgment, information, and belief, at its value as required by law; and that I have faithfully complied with all the duties imposed on the assessor under the revenue laws; and that I have not imposed any unjust or double assessment through malice, ill will, or otherwise; nor allowed anyone to escape a just and equal assessment through favor, reward, or otherwise.”",
    "The failure to make or subscribe this affidavit, or any affidavit, does not affect the validity of the assessment.",
    "The assessor may require from any of his deputies an affidavit on the roll similar to his own."]
  -- CA:619@RTC619.20101854
  | .ca619 =>
    ["(a) Except as provided in subdivision (f), the assessor shall, upon or prior to completion of the local roll, do either of the following:",
    "(1) Inform each assessee of real property on the local secured roll whose property’s full value has increased over its full value for the prior year of the assessed value of that property as it shall appear on the completed local roll.",
    "(2) Inform each assessee of real property on the local secured roll, or each assessee on the local secured roll and each assessee on the unsecured roll, of the assessed value of his or her real property or of both his or her real and his or her personal property as it shall appear on the completed local roll.",
    "(b) The information given by the assessor to the assessee pursuant to paragraph (1) or (2) of subdivision (a) shall include a notification of hearings by the county board of equalization, which shall include the period during which assessment protests will be accepted and the place where they may be filed. The information shall also include an explanation of the stipulation procedure set forth in Section 1607 and the manner in which the assessee may request use of this procedure.",
    "(c) In the case of an increase in a property’s full value that is determined pursuant to paragraph (1) of subdivision (a) over the property’s full value determined for the prior year in accordance with paragraph (2) of subdivision (a) of Section 51, the information shall also include the base year value of the property, compounded annually from the base year to the current year by the appropriate inflation factors.",
    "(d) The information shall be furnished by the assessor to the assessee by regular United States mail directed to him or her at his or her latest address known to the assessor. The assessor may choose to accept a written request from the assessee to provide the information by electronic mail in lieu of by regular United States mail.",
    "(e) Neither the failure of the assessee to receive the information nor the failure of the assessor to so inform the assessee shall in any way affect the validity of any assessment or the validity of any taxes levied pursuant thereto.",
    "(f) This section shall not apply to annual increases in the valuation of property which reflect the inflation rate, not to exceed 2 percent, pursuant to the authority of subdivision (b) of Section 2 of Article XIIIA of the California Constitution, for purposes of property tax limitation determinations.",
    "(g) This section does not apply to increases in assessed value caused solely by changes in the assessment ratio provided for in Section 401.",
    "(h) This section shall become operative on January 1, 1999."]
  -- CA:620@RTC620.20113522
  | .ca620 =>
    ["If the assessor does not send a notice pursuant to Section 619 or 621 to an assessee whose property was not on the prior year’s secured roll, or to an assessee of real property on the local secured roll whose property’s full value has increased, then the assessee may pay taxes under protest. If payments are made in installments, the protest need not be repeated with the second installment. Protests shall be made by filing with the clerk of the county board, a petition for assessment reduction on the form prescribed by the county board. The county board may, after receipt of the petition for assessment reduction, hold a public hearing at the next regular board meeting, notice of time and place of which shall be sent to the person paying the tax under protest at the address stated in the protest or if no such address is stated, then to the address of the assessee according to the last equalized assessment roll. If the taxes are so paid and the assessee has not previously applied for a reduction of the assessment, the county board, at its next annual meeting as an equalization board, shall equalize the assessment in the manner prescribed by Article 1 (commencing with Section 1601) of Chapter 1 of Part 3 of this division.",
    "The tax rate fixed for property on the roll on which the property so equalized appears at the time of its original assessment shall be applied to the amount of the equalized assessment, determined in accordance with the preceding paragraph. In the event that the resulting figure is less than the tax computed, the taxpayer shall be liable for tax only for the lesser amount, and the difference shall be canceled. If the taxpayer has already paid the tax previously computed, the difference shall be refunded to him or her pursuant to Chapter 5 (commencing with Section 5096) of Part 9 of this division, as an erroneously collected tax.",
    "If any taxes are paid under protest pursuant to this section, the taxing agency to which the taxes are paid may, in accordance with Section 26906.1 of the Government Code, impound those taxes until the final disposition of the claim or action respecting the protest. No impounding of taxes is required."]
  -- CA:621@RTC621.20101855
  | .ca621 =>
    ["In any county the assessor, with the approval of the board of supervisors, may give the information required by Section 619, and similar information with reference to personal property, as an alternative to giving the information by United States mail, by having published lists of assessments in newspapers, or by posting the information to the assessor’s Internet Web site, or any combination of the above. In counties of more than 4 million population and counties of more than 1 million population, as determined by the July 1, 1965, Department of Finance revised estimate, which are contiguous to a county with more than 4 million population, the assessor, with the approval of the board of supervisors, may divide the county into publication areas not to exceed five in number. Within such areas the assessment listing may be grouped by assessment map books, by post office zones or by such other arrangements as may be determined by the assessor as most likely to give notice to assessees and as practicable for publication in local newspapers. The complete assessment data of one such area may be printed in one year, and for other areas in successive years as directed by him or her until the full county is covered. Each year at least all changes of assessment listings for all the areas shall be printed, together with a notice that no changes were made with regard to properties not on the list of changes, so that all changes will be on a current basis for the entire county. Newspapers for the publications shall be selected as they are for publication of the delinquent tax lists and the rate paid for the advertising shall be the same.",
    "Neither the failure of the assessee to receive this information nor the failure of the assessor to so inform the assessee shall in any way affect the validity of any assessment or the validity of any taxes levied pursuant thereto."]
  -- CA:619.2@RTC619.2.19781207
  | .ca619x2 =>
    ["Where the personal property on the secured roll of a person not required to file a property statement pursuant to Section 441 is assessed in excess of one thousand dollars ($1,000), excluding household furnishings and personal effects, the assessor, on or before July 15, may notify the assessee of the full value, the assessed value of such property, and the ratio used in the manner prescribed by Sections 619 and 619.1.",
    "If the assessee does not receive notice of the assessment pursuant to this section, the assessee may pay taxes based upon such assessment under protest and obtain equalization of the assessment in the same manner as set forth in Section 620."]
  -- CA:647@RTC647.1974180
  | .ca647 =>
    ["(a) If any city or lighting, water, or irrigation district, or any district described in Section 2131, on behalf of which the county does the assessing, makes written request, on or before the lien date, for a certified copy of the portion of the secured roll pertaining to property within its limits, the assessor shall comply with the request on or before July 1. Such roll is at all times, during office hours, open to the inspection of any person representing any taxing agency or revenue district, or any district described in Section 2131.",
    "(b) In counties of the first class, if any city or lighting, water or irrigation district, on behalf of which the county does the assessing, makes written request, on or before the lien date, for a certified copy of the portion of the secured roll pertaining to property within its limits, the assessor shall comply with the request on or before the third Monday in August."]
  -- CA:401.4@RTC401.4.1973208
  | .ca401x4 =>
    ["When valuing an owner-occupied single-family dwelling and the land on which it is situated that may be required for the convenient occupation and use of such dwelling, if such dwelling is on land which is zoned exclusively for single-family home use or which is zoned for agricultural use where single-family homes are permitted, the assessor shall not value the land at any value greater than that which would reflect the use of the land as a site for a single-family dwelling.",
    "As used in this section, owner-occupied single-family dwelling means any single-family dwelling occupied by an owner thereof as his principal place of residence on the lien date."]
  -- CA:401.6@RTC401.6.19953991
  | .ca401x6 =>
    ["(a) In any case in which the cost approach method is used to value special use property for purposes of taxation, the assessor shall not add a component for entrepreneurial profit unless he or she has market-derived evidence that entrepreneurial profit exists and has not been fully offset by physical deterioration or economic obsolescence.",
    "(b) For purposes of this section:",
    "(1) “Entrepreneurial profit” means either of the following:",
    "(A) The amount a developer would expect to recover with respect to a property in excess of the amount of the developer’s costs incurred with respect to that property.",
    "(B) The difference between the fair market value of a property and the total costs incurred with respect to that property.",
    "(2) “Total costs” means both direct costs of construction, including, but not limited to, the costs of land, building materials, and labor, and indirect costs of construction, including, but not limited to, the costs of construction capital and permit fees.",
    "(3) “Special use property” means a limited market property with a unique physical design, special construction materials, or a layout that restricts its utility to the use for which it was built."]
  -- CA:401.8@RTC401.8.19968012
  | .ca401x8 =>
    ["(a) Notwithstanding any other provision of law, commencing with the 1995–96 fiscal year, the county assessor shall determine the property tax assessed value in the county attributable to assessable intercounty pipeline rights-of-way on the basis of a single, countywide parcel per taxpayer by combining the assessed values of each separate right-of-way interest, or segment thereof, of the taxpayer in the county. However, the assessor shall maintain a separate base year value as determined pursuant to Section 110.1 for each separate right-of-way interest, or segment thereof.",
    "(b) Any assessment appeal that is authorized to be filed in Sections 401.10 to 401.12, inclusive, with respect to an intercounty pipeline right-of-way interest, or segment thereof, for which the assessor did not assign a value in the manner specified in subdivision (a) of Section 401.10, shall be filed by the taxpayer upon one or more specified intercounty pipeline right-of-way interests, or segments thereof, as described in subdivision (a), and in no event shall be filed with respect to a taxpayer’s entire, undivided intercounty pipeline right-of-way. The assessor shall maintain for five calendar years those records for each assessment year that identify each intercounty pipeline right-of-way interest, or segment thereof, located within his or her county, and shall provide the information in those records with respect to a given intercounty pipeline right-of-way interest, or segment thereof, to the taxpayer upon request."]
  -- CA:401.16@RTC401.16.20022991
  | .ca401x16 =>
    ["If, for purposes of property taxation, the county assessor utilizes the reproduction or replacement cost approach to value to determine the value of tangible personal property or trade fixtures, both of the following apply:",
    "(a) (1) If the county assessor depreciates this property using percent good factors published by the State Board of Equalization that provide separate factors for property that is first acquired new and property that is first acquired used, the assessor may not average the published factors to apply these factors to both classes of new and used property.",
    "(2) Notwithstanding paragraph (1), if information reported by a taxpayer does not indicate whether this property was first acquired by the taxpayer new or used, the assessor may average the published factors.",
    "(b) If the county assessor depreciates this property using percent good factors that include a minimum percent good, the minimum percent good factors shall be determined in a manner that is supportable."]
  -- CA:401.20@RTC401.20.20064172
  | .ca401x20 =>
    ["(a) (1) The State Board of Equalization shall, in consultation with the California Assessors’ Association and representatives of the computer, semiconductor, and biopharmaceutical industries, conduct a study to obtain and analyze data in order to update the information used to develop the valuation factors annually published by the State Board of Equalization that are applied to nonproduction computers, semiconductor manufacturing equipment, and biopharmaceutical industry equipment and fixtures.",
    "(2) The State Board of Equalization shall conduct the study described in paragraph (1) only if funds are appropriated by the Legislature to the board for that purpose during the 2005-06 Regular Session.",
    "(3) To the extent the State Board of Equalization periodically conducts these studies, the board shall publish revised valuation factors based on the updated information. If the board reviews the data and determines that an update is not warranted, the existing factors shall remain in effect.",
    "(b) (1) Notwithstanding any other provision of law relating to the determination of the values for property tax assessment, values determined by using valuation factors resulting from the study described in subdivision (a), as instructed by the State Board of Equalization for nonproduction computers, semiconductor manufacturing equipment, and biopharmaceutical industry equipment and fixtures, shall be rebuttably presumed to be the full cash value.",
    "(2) The assessor or the taxpayer shall have the right to present evidence supporting values different from those based on the published factors in order to attempt to overcome the presumption.",
    "(c) The presumption in subdivision (b) shall not apply to any particular tax year if the information upon which the valuation factors for that category of property are based was last reviewed by the State Board of Equalization more than six years before the lien date for that tax year."]
  -- CA:402.1@RTC402.1.20245807.5
  | .ca402x1 =>
    ["(a) In the assessment of land, the assessor shall consider the effect upon value of any enforceable restrictions to which the use of the land may be subjected. These restrictions shall include, but are not limited to, all of the following:",
    "(1) Zoning.",
    "(2) Recorded contracts with governmental agencies other than those provided in Sections 422, 422.5, and 422.7.",
    "(3) Permit authority of, and permits issued by, governmental agencies exercising land use powers concurrently with local governments, including the California Coastal Commission and regional coastal commissions, the San Francisco Bay Conservation and Development Commission, and the California Tahoe Regional Planning Agency.",
    "(4) Development controls of a local government in accordance with any local coastal program certified pursuant to Division 20 (commencing with Section 30000) of the Public Resources Code.",
    "(5) Development controls of a local government in accordance with a local protection program, or any component thereof, certified pursuant to Division 19 (commencing with Section 29000) of the Public Resources Code.",
    "(6) Environmental constraints applied to the use of land pursuant to provisions of statutes.",
    "(7) Hazardous waste land use restriction pursuant to Section 25226 of the Health and Safety Code.",
    "(8) (A) A recorded conservation, trail, or scenic easement, as described in Section 815.1 of the Civil Code, that is granted in favor of a public agency, or in favor of a nonprofit corporation organized pursuant to Section 501(c)(3) of the Internal Revenue Code that has as its primary purpose the preservation, protection, or enhancement of land in its natural, scenic, historical, agricultural, forested, or open-space condition or use.",
    "(B) A recorded greenway easement, as described in Section 816.52 of the Civil Code, that is granted in favor of a public agency, or in favor of a nonprofit corporation organized pursuant to Section 501(c)(3) of the Internal Revenue Code that has as its primary purpose the developing and preserving of greenways.",
    "(9) A solar-use easement pursuant to Chapter 6.9 (commencing with Section 51190) of Part 1 of Division 1 of Title 5 of the Government Code.",
    "(10) (A) A contract where the following apply:",
    "(i) The contract is with a nonprofit corporation organized pursuant to Section 501(c)(3) of the Internal Revenue Code that has received a welfare exemption under Section 214.15 for properties intended to be sold to low-income families who participate in a special no-interest loan program.",
    "(ii) The contract restricts the use of the land for at least 30 years to owner-occupied housing available at affordable housing cost in accordance with Section 50052.5 of the Health and Safety Code.",
    "(iii) The contract includes a deed of trust on the property in favor of the nonprofit corporation to ensure compliance with the terms of the program, which has no value unless the owner fails to comply with the covenants and restrictions of the terms of the home sale.",
    "(iv) The local housing authority or an equivalent agency, or, if none exists, the city attorney or county counsel, has made a finding that the long-term deed restrictions in the contract serve a public purpose.",
    "(v) The contract is recorded and provided to the assessor.",
    "(B) For real property subject to a contract that satisfies all the requirements of subparagraph (A), there shall be a rebuttable presumption that, at the time of purchase, an assessor shall not include the value of the deed of trust referenced in clause (iii) of subparagraph (A) of this paragraph.",
    "(11) (A) A contract where the following apply:",
    "(i) The contract is a renewable 99-year ground lease between a community land trust, or a wholly owned subsidiary of a community land trust that is solely directed and managed by the community land trust, and the qualified owner of an owner-occupied single-family dwelling or an owner-occupied unit in a multifamily dwelling.",
    "(ii) The contract subjects a single-family dwelling or unit in a multifamily dwelling, and the land on which the dwelling or unit is situated that is leased to the qualified owner by a community land trust for the convenient occupation and use of that dwelling or unit, to affordability restrictions.",
    "(iii) One of the following public agencies or officials has made a finding that the affordability restrictions in the contract serve the public interest to create and preserve the affordability of residential housing for persons and families of low or moderate income:",
    "(I) The director of the local housing authority or equivalent agency.",
    "(II) The county counsel.",
    "(III) The director of a county housing department.",
    "(IV) The city attorney.",
    "(V) The director of a city housing department.",
    "(iv) The contract is recorded and is provided to the assessor.",
    "(B) (i) For purposes of this paragraph, the sale or resale price of the dwelling or unit is rebuttably presumed to include both the dwelling or unit and the leased land on which the dwelling or unit is situated. This presumption may be overcome if the assessor establishes by a preponderance of the evidence that all or a portion of the value of the leased land is not reflected in the sale or resale price of the dwelling or unit.",
    "(ii) Notwithstanding any other law, corrections of base year values and declines in value owing to the restrictions on properties assessed under this subparagraph shall apply to all lien dates occurring after September 27, 2016.",
    "(C) For purposes of this paragraph, all of the following definitions shall apply:",
    "(i) “Affordability restrictions” mean that all of the following conditions are met:",
    "(I) The dwelling or unit can only be sold or resold to a qualified owner to be occupied as a principal place of residence.",
    "(II) The sale or resale price of the dwelling or unit is determined by a formula that ensures the dwelling or unit has a purchase price that is affordable to qualified owners.",
    "(III) There is a purchase option for the dwelling or unit in favor of a community land trust intended to preserve the dwelling or unit as affordable to qualified owners.",
    "(IV) The dwelling or unit is to remain affordable to qualified owners by a renewable 99-year ground lease.",
    "(ii) “Community land trust” means a nonprofit corporation exempt from federal income tax pursuant to Section 501(c)(3) of the Internal Revenue Code that satisfies all of the following:",
    "(I) Has as its primary purposes the creation and maintenance of permanently affordable single-family or multifamily residences.",
    "(II) (ia) All dwellings and units located on the land owned by the nonprofit corporation or its wholly owned subsidiary are either sold to a qualified owner to be occupied as the qualified owner’s primary residence or rented to persons and families of low or moderate income.",
    "(ib) In the case of dwellings or units sold to qualified owners, if the community land trust, directly or through its wholly owned subsidiary, owns the land underneath the dwellings or units, then the land underneath the dwellings or units shall be leased to the qualified owner of a dwelling or unit on the land for the convenient occupation and use of that dwelling or unit for a renewable term of 99 years. In the case of dwellings or units that are part of a condominium, cooperative, or other common interest development under which the land is owned by a homeowners’ association or person other than the community land trust, then the condominium unit or interest owned by the community land trust shall be sold to qualified owners for the convenient occupation and use of that dwelling or unit subject to affordability restrictions as that term is defined in this subdivision, except that in lieu of a ground lease there shall be an affordability covenant, of a duration of at least 99 years, recorded against the unit or interest.",
    "(iii) “Limited equity housing cooperative” has the same meaning as that term is defined in Section 817 of the Civil Code.",
    "(iv) “Persons and families of low or moderate income” has the same meaning as that term is defined in Section 50093 of the Health and Safety Code.",
    "(v) “Qualified owner” means persons and families of low or moderate income, including persons and families of low or moderate income that own a dwelling or unit collectively as member occupants or resident shareholders of a limited equity housing cooperative.",
    "(b) There is a rebuttable presumption that restrictions will not be removed or substantially modified in the predictable future and that they will substantially equate the value of the land to the value attributable to the legally permissible use or uses.",
    "(c) Grounds for rebutting the presumption may include, but are not necessarily limited to, the past history of like use restrictions in the jurisdiction in question and the similarity of sales prices for restricted and unrestricted land. The possible expiration of a restriction at a time certain shall not be conclusive evidence of the future removal or modification of the restriction unless there is no opportunity or likelihood of the continuation or renewal of the restriction, or unless a necessary party to the restriction has indicated an intent to permit its expiration at that time.",
    "(d) In assessing land with respect to which the presumption is unrebutted, the assessor shall not consider sales of otherwise comparable land not similarly restricted as to use as indicative of value of land under restriction, unless the restrictions have a demonstrably minimal effect upon value.",
    "(e) In assessing land under an enforceable use restriction wherein the presumption of no predictable removal or substantial modification of the restriction has been rebutted, but where the restriction nevertheless retains some future life and has some effect on present value, the assessor may consider, in addition to all other legally permissible information, representative sales of comparable lands that are not under restriction but upon which natural limitations have substantially the same effect as restrictions.",
    "(f) For the purposes of this section the following definitions apply:",
    "(1) “Comparable lands” are lands that are similar to the land being valued in respect to legally permissible uses and physical attributes.",
    "(2) “Representative sales information” is information from sales of a sufficient number of comparable lands to give an accurate indication of the full cash value of the land being valued.",
    "(g) It is hereby declared that the purpose and intent of the Legislature in enacting this section is to provide for a method of determining whether a sufficient amount of representative sales information is available for land under use restriction to ensure the accurate assessment of that land. It is also hereby declared that the further purpose and intent of the Legislature in enacting this section and Section 1630 is to avoid an assessment policy which, in the absence of special circumstances, considers uses for land that legally are not available to the owner and not contemplated by government, and that these sections are necessary to implement the public policy of encouraging and maintaining effective land use planning. This statute shall not be construed as requiring the assessment of any land at a value less than as required by Section 401 or as prohibiting the use of representative comparable sales information on land under similar restrictions when this information is available."]
  -- CA:421@RTC421.19969971
  | .ca421 =>
    ["For the purposes of this article:",
    "(a) “Agricultural preserve” means an agricultural preserve created pursuant to the California Land Conservation Act of 1965 (Williamson Act) (Chapter 7 (commencing with Section 51200) of Part 1 of Division 1 of Title 5 of the Government Code).",
    "(b) “Contract” means a contract executed pursuant to the California Land Conservation Act.",
    "(c) “Agreement” means an agreement executed pursuant to the California Land Conservation Act prior to the 61st day following the final adjournment of the 1969 Regular Session of the Legislature and that, taken as a whole, provides restrictions, terms and conditions that are substantially similar or more restrictive than those required by statute for a contract.",
    "(d) “Scenic restriction” means any interest or right in real property acquired by a city or county pursuant to Chapter 12 (commencing with Section 6950) of Division 7 of Title 1 of the Government Code, where the deed or other instrument granting such right or interest imposes restrictions that, through limitation of their future use, will effectively preserve for public use and enjoyment, the character of open spaces and areas as defined in Section 6954 of the Government Code.",
    "A scenic restriction shall be for an initial term of 10 years or more, and shall provide for either of the following:",
    "(1) A method whereby the term may be extended by mutual agreement of the parties.",
    "(2) That the initial term shall be subject to annual automatic one-year extensions as provided for contracts in Sections 51244, 51244.5, and 51246 of the Government Code, unless notice of nonrenewal is given as provided in Section 51245 of the Government Code.",
    "A scenic restriction may not be terminated prior to the expiration of the initial term, and any extension thereof, except as provided for cancellation of contracts in Sections 51281, 51282, 51283 and 51283.3 of the Government Code, and subject to the provisions therein for payment of the cancellation fee.",
    "(e) “Open-space easement” means an open-space easement granted to a county or city pursuant to Chapter 6.5 (commencing with Section 51050) of Part 1 of Division 1 of Title 5 of the Government Code if the easement is acquired prior to January 1, 1975, or an open-space easement granted to a county, city, or nonprofit organization pursuant to Chapter 6.6 (commencing with Section 51070) of Part 1 of Division 1 of Title 5 of the Government Code if the easement is acquired after January 1, 1975, or an open-space easement granted to a regional park district, regional park and open-space district, or regional open-space district under Article 3 (commencing with Section 5500) of Chapter 3 of Division 5 of the Public Resources Code.",
    "(f) “Wildlife habitat contract” means any contract or amended contract or covenant involving, except as provided in Section 423.8, 150 acres or more of land entered into by a landowner with any agency or political subdivision of the federal or state government limiting the use of lands for a period of 10 or more years by the landowner to habitat for native or migratory wildlife and native pasture. These lands shall, by contract, be eligible to receive water for waterfowl or waterfowl management purposes from the federal government.",
    "(g) “Open-space land” means any of the following:",
    "(1) Land within an agricultural preserve and subject to a contract or an agreement.",
    "(2) Land subject to a scenic restriction.",
    "(3) Land subject to an open-space easement.",
    "(4) Land that has been restricted by a political subdivision or an entity of the state or federal government, acting within the scope of its regulatory or other legal authority, for the benefit of wildlife, endangered species, or their habitats.",
    "(h) “Typical rotation period” means a period of years during which different crops are grown as part of a plant cultural program. Typical rotation period does not mean the rotation period of timber.",
    "(i) “Wildlife” means waterfowl of every kind and any other undomesticated mammal, fish, or bird, or any reptile, amphibian, insect, or plant.",
    "(j) “Endangered species” means any species or subcategory thereof, as defined in the California Endangered Species Act (Chapter 1.5 (commencing with Section 2050) of Division 3 of the Fish and Game Code) or the federal Endangered Species Act (16 U.S.C. Sec. 1531 et seq.), that has been classified and protected as an endangered, threatened, rare, or candidate species by any entity of the state or federal government."]
  -- CA:422@RTC422.1975224
  | .ca422 =>
    ["For the purposes of this article and within the meaning of Section 8 of Article XIII of the Constitution, open-space land is “enforceably restricted” if it is subject to any of the following:",
    "(a) A contract;",
    "(b) An agreement;",
    "(c) A scenic restriction entered into prior to January 1, 1975;",
    "(d) An open-space easement; or",
    "(e) A wildlife habitat contract.",
    "For the purposes of this article no restriction upon the use of land other than those enumerated in this section shall be considered to be an enforceable restriction."]
  -- CA:421.5@RTC421.5.200261637
  | .ca421x5 =>
    ["For purposes of this article, the following terms have the following meaning:",
    "(a) “Agricultural conservation easement” shall have the same meaning as defined in Section 10211 of the Public Resources Code.",
    "(b) “Open-space land” includes land subject to an agricultural conservation easement."]
  -- CA:422.7@RTC422.7.20134063
  | .ca422x7 =>
    ["(a) For purposes of this section, the term “open-space land” includes land subject to contract for an urban agricultural incentive zone, as defined in subdivision (b) of Section 51040.3 of the Government Code. For purposes of this section, open-space land is enforceably restricted within the meaning of Section 8 of Article XIII of the California Constitution if it is subject to an urban agriculture incentive zone contract.",
    "(b) (1) Open-space land subject to contract for an urban agricultural incentive zone pursuant to Section 52010.3 shall be valued for assessment at the rate based on the average per-acre value of irrigated cropland in California, adjusted proportionally to reflect the acreage of the property under contract, as most recently published by the National Agricultural Statistics Service of the United States Department of Agriculture.",
    "(2) Notwithstanding the published rate, the valuation resulting from the section shall not exceed the lesser of either the valuation that would have resulted by a calculation under Section 110, or the valuation that would have resulted by a valuation under Section 110.1, as though the property was not subject to an enforceable restriction in the base year.",
    "(c) The State Board of Equalization shall post the per-acre land value as published by the National Agricultural Statistics Service of the United States Department of Agriculture on its Internet Web site within 30 days of publication, and shall provide the rate to county assessors no later than January 1 of each assessment year."]
  -- CA:423@RTC423.200347113
  | .ca423 =>
    ["Except as provided in Sections 423.7 and 423.8, when valuing enforceably restricted open-space land, other than land used for the production of timber for commercial purposes, the county assessor shall not consider sales data on lands, whether or not enforceably restricted, but shall value these lands by the capitalization of income method in the following manner:",
    "(a) The annual income to be capitalized shall be determined as follows:",
    "(1) Where sufficient rental information is available the income shall be the fair rent which can be imputed to the land being valued based upon rent actually received for the land by the owner and upon typical rentals received in the area for similar land in similar use, where the owner pays the property tax. Any cash rent or its equivalent considered in determining the fair rent of the land shall be the amount for which comparable lands have been rented, determined by average rents paid to owners as evidenced by typical land leases in the area, giving recognition to the terms and conditions of the leases and the uses permitted within the leases and within the enforceable restrictions imposed.",
    "(2) Where sufficient rental information is not available, the income shall be that which the land being valued reasonably can be expected to yield under prudent management and subject to applicable provisions under which the land is enforceably restricted. There shall be a rebuttable presumption that “prudent management” does not include use of the land for a recreational use, as defined in subdivision (n) of Section 51201 of the Government Code, unless the land is actually devoted to that use.",
    "(3) Notwithstanding any other provision herein, if the parties to an instrument which enforceably restricts the land stipulate therein an amount which constitutes the minimum annual income per acre to be capitalized, then the income to be capitalized shall not be less than the amount so stipulated.",
    "For the purposes of this section, income shall be determined in accordance with rules and regulations issued by the board and with this section and shall be the difference between revenue and expenditures. Revenue shall be the amount of money or money’s worth, including any cash rent or its equivalent, which the land can be expected to yield to an owner-operator annually on the average from any use of the land permitted under the terms by which the land is enforceably restricted, including, but not limited to, that from the production of salt and from typical crops grown in the area during a typical rotation period, as evidenced by historic cropping patterns and agricultural commodities grown. When the land is planted to fruit-bearing or nut-bearing trees, vines, bushes, or perennial plants, the revenue shall not be less than the land would be expected to yield to an owner-operator from other typical crops grown in the area during a typical rotation period, as evidenced by historic cropping patterns and agricultural commodities grown. Proceeds from the sale of the land being valued shall not be included in the revenue from the land.",
    "Expenditures shall be any outlay or average annual allocation of money or money’s worth that has been charged against the revenue received during the period used in computing that revenue. Those expenditures to be charged against revenue shall be only those that are ordinary and necessary in the production and maintenance of the revenue for that period. Expenditures shall not include depletion charges, debt retirement, interest on funds invested in the land, interest on funds invested in trees and vines valued as land as provided by Section 429, property taxes, corporation income taxes, or corporation franchise taxes based on income. When the income used is from operating the land being valued or from operating comparable land, amounts shall be excluded from the income to provide a fair return on capital investment in operating assets other than the land, to amortize depreciable property, and to fairly compensate the owner-operator for his operating and managing services.",
    "(b) The capitalization rate to be used in valuing land pursuant to this article shall not be derived from sales data and shall be the sum of the following components:",
    "(1) An interest component, to be determined by the board and announced no later than October 1 of the year preceding the assessment year, which is the arithmetic mean, rounded to the nearest 1/4 percent, of the yield rate for long-term United States government bonds, as most recently published by the Federal Reserve Board as of September 1, and the corresponding yield rates for those bonds, as most recently published by the Federal Reserve Board as of each September 1 immediately prior to each of the four immediately preceding assessment years.",
    "(2) A risk component that shall be a percentage determined on the basis of the location and characteristics of the land, the crops to be grown thereon and the provisions of any lease or rental agreement to which the land is subject.",
    "(3) A component for property taxes that shall be a percentage equal to the estimated total tax rate applicable to the land for the assessment year times the assessment ratio. The estimated total tax rate shall be the cumulative rates used to compute the state’s reimbursement of local governments for revenues lost on account of homeowners’ property tax exemptions in the tax rate area in which the enforceably restricted land is situated.",
    "(4) A component for amortization of any investment in perennials over their estimated economic life when the total income from land and perennials other than timber exceeds the yield from other typical crops grown in the area.",
    "(c) The value of the land shall be the quotient for the income determined as provided in subdivision (a) divided by the capitalization rate determined as provided in subdivision (b).",
    "(d) Unless a party to an instrument which creates an enforceable restriction expressly prohibits such a valuation, the valuation resulting from the capitalization of income method described in this section shall not exceed the lesser of either the valuation that would have resulted by calculation under Section 110, or the valuation that would have resulted by calculation under Section 110.1, as though the property was not subject to an enforceable restriction in the base year.",
    "In determining the 1975 base year value under Article XIIIA of the California Constitution for any parcel for comparison, the county may charge a contractholder a fee limited to the reasonable costs of the determination not to exceed twenty dollars ($20) per parcel.",
    "(e) If the parties to an instrument that creates an enforceable restriction expressly so provide therein, the assessor shall assess those improvements that contribute to the income of land in the manner provided herein. As used in this subdivision “improvements which contribute to the income of the land” shall include, but are not limited to, wells, pumps, pipelines, fences, and structures which are necessary or convenient to the use of the land within the enforceable restrictions imposed."]
  -- CA:439.2@RTC439.2.202037127
  | .ca439x2 =>
    ["When valuing enforceably restricted historical property, the county assessor shall not consider sales data on similar property, whether or not enforceably restricted, and shall value that restricted historical property by the capitalization of income method in the following manner:",
    "(a) The annual income to be capitalized shall be determined as follows:",
    "(1) Where sufficient rental information is available, the income shall be the fair rent that can be imputed to the restricted historical property being valued based upon rent actually received for the property by the owner and upon typical rentals received in the area for similar property in similar use where the owner pays the property tax. When the restricted historical property being valued is actually encumbered by a lease, any cash rent or its equivalent considered in determining the fair rent of the property shall be the amount for which the property would be expected to rent were the rental payment to be renegotiated in the light of current conditions, including applicable provisions under which the property is enforceably restricted.",
    "(2) Where sufficient rental information is not available, the income shall be that which the restricted historical property being valued reasonably can be expected to yield under prudent management and subject to applicable provisions under which the property is enforceably restricted.",
    "(3) If the parties to an instrument that enforceably restricts the property stipulate therein an amount that constitutes the minimum annual income to be capitalized, then the income to be capitalized shall not be less than the amount so stipulated.",
    "For purposes of this section, income shall be determined in accordance with rules and regulations issued by the board and with this section and shall be the difference between revenue and expenditures. Revenue shall be the amount of money or money’s worth, including any cash rent or its equivalent, that the property can be expected to yield to an owner-operator annually on the average from any use of the property permitted under the terms by which the property is enforceably restricted.",
    "Expenditures shall be any outlay or average annual allocation of money or money’s worth that can be fairly charged against the revenue expected to be received during the period used in computing the revenue. Those expenditures to be charged against revenue shall be only those that are ordinary and necessary in the production and maintenance of the revenue for that period. Expenditures shall not include depletion charges, debt retirement, interest on funds invested in the property, property taxes, corporation income taxes, or corporation franchise taxes based on income.",
    "(b) The capitalization rate to be used in valuing owner-occupied single-family dwellings pursuant to this article shall not be derived from sales data and shall be the sum of the following components:",
    "(1) An interest component to be determined by the board and announced no later than October 1 of the year preceding the assessment year and that was the yield rate equal to the effective average interest rate on conventional mortgages as most recently published by the Federal Home Loan Mortgage Corporation, or as that entity may be known in the future, as of September 1, rounded to the nearest one-fourth of 1 percent.",
    "(2) A historical property risk component of 4 percent.",
    "(3) A component for property taxes that shall be a percentage equal to the estimated total tax rate applicable to the property for the assessment year times the assessment ratio.",
    "(4) A component for amortization of the improvements that shall be a percentage equivalent to the reciprocal of the remaining life.",
    "(c) The capitalization rate to be used in valuing all other restricted historical property pursuant to this article shall not be derived from sales data and shall be the sum of the following components:",
    "(1) An interest component to be determined by the board and announced no later than October 1 of the year preceding the assessment year and that was the yield rate equal to the effective average interest rate on conventional mortgages as determined by the Federal Home Loan Mortgage Corporation, or as that entity may be known in the future, as of September 1, rounded to the nearest one-fourth of 1 percent.",
    "(2) A historical property risk component of 2 percent.",
    "(3) A component for property taxes that shall be a percentage equal to the estimated total tax rate applicable to the property for the assessment year times the assessment ratio.",
    "(4) A component for amortization of the improvements that shall be a percentage equivalent to the reciprocal of the remaining life.",
    "(d) Unless a party to an instrument that creates an enforceable restriction expressly prohibits the valuation, the valuation resulting from the capitalization of income method described in this section shall not exceed the lesser of either the valuation that would have resulted by calculation under Section 110, or the valuation that would have resulted by calculation under Section 110.1, as though the property was not subject to an enforceable restriction in the base year.",
    "(e) The value of the restricted historical property shall be the quotient of the income determined as provided in subdivision (a) divided by the capitalization rate determined as provided in subdivision (b) or (c).",
    "(f) The ratio prescribed in Section 401 shall be applied to the value of the property determined in subdivision (d) to obtain its assessed value."]
  -- CA:426@RTC426.200362274
  | .ca426 =>
    ["(a) Notwithstanding any provision of Section 423 to the contrary, if either the county, city, or nonprofit organization or the owner of land subject to contract, agreement, scenic restriction, or open-space easement has served notice of nonrenewal as provided in Section 51091, 51245, or 51296.9 of the Government Code, and the county assessors shall, unless the parties shall have subsequently rescinded the contract pursuant to Section 51254 or 51255 of the Government Code, value the land as provided in this section.",
    "(b) If the owner of land serves notice of nonrenewal or the county, city, or nonprofit organization serves notice of nonrenewal and the owner fails to protest as provided in Section 51091, 51245, or 51296.9 of the Government Code, subdivision (c) shall apply immediately. If the county, city, or nonprofit organization serves notice of nonrenewal and the owner does protest as provided in Section 51091, 51245, or 51296 of the Government Code, subdivision (c) shall apply when less than six years remain until the termination of the period for which the land is enforceably restricted.",
    "(c) Where any of the conditions in subdivision (b) apply, the board or assessor in each year until the termination of the period for which the land is enforceably restricted shall do all of the following:",
    "(1) Determine the value of the land pursuant to Section 110.1. If the land is not subject to Section 110.1 when the restriction expires, the value shall be determined pursuant to Section 110 as if it were free of contractual restriction. If the land will be subject to a use for which this code provides a special restricted assessment, the value shall be determined as if it were subject to the new restriction.",
    "(2) Determine the value of the land by capitalization of income as provided in Section 423 and without regard to the existence of any of the conditions in subdivision (b).",
    "(3) Subtract the value determined in paragraph (2) of subdivision (c) by capitalization of income from the full value determined in paragraph (1).",
    "(4) Using the rate announced by the board pursuant to paragraph (1) of subdivision (b) of Section 423, discount the amount obtained in paragraph (3) for the number of years remaining until the termination of the contract, agreement, scenic restriction, or open-space easement.",
    "(5) Determine the value of the land by adding the value determined by capitalization of income as provided in paragraph (2) and the value obtained in paragraph (4).",
    "(6) Apply the ratio prescribed in Section 401 to the value of the land determined in paragraph (5) to obtain its assessed value."]
  -- CA:439.3@RTC439.3.19938314
  | .ca439x3 =>
    ["Notwithstanding any provision of Section 439.2 to the contrary, if either the county or city or the owner of restricted historical property subject to contract has served notice of nonrenewal as provided in Section 50282 of the Government Code, the county assessor shall value that restricted historical property as provided in this section.",
    "(a) Following the hearing conducted pursuant to Section 50285 of the Government Code, subdivision (b) shall apply until the termination of the period for which the restricted historical property is enforceably restricted.",
    "(b) The board or assessor in each year until the termination of the period for which the property is enforceably restricted shall do all of the following:",
    "(1) Determine the full cash value of the property pursuant to Section 110.1. If the property is not subject to Section 110.1 when the restriction expires, the value shall be determined pursuant to Section 110 as if the property were free of contractual restriction. If the property will be subject to a use for which this chapter provides a special restricted assessment, the value of the property shall be determined as if it were subject to the new restriction.",
    "(2) Determine the value of the property by the capitalization of income method as provided in Section 439.2 and without regard to the fact that a notice of nonrenewal or cancellation has occurred.",
    "(3) Subtract the value determined in paragraph (2) of this subdivision by capitalization of income from the full cash value determined in paragraph (1).",
    "(4) Using the rate announced by the board pursuant to paragraph (1) of subdivision (b) of Section 439.2, discount the amount obtained in paragraph (3) for the number of years remaining until the termination of the period for which the property is enforceably restricted.",
    "(5) Determine the value of the property by adding the value determined by the capitalization of income method as provided in paragraph (2) and the value obtained in paragraph (4).",
    "(6) Apply the ratios prescribed in Section 401 to the value of the property determined in paragraph (5) to obtain its assessed value."]
  -- CA:423.3@RTC423.3.201686275
  | .ca423x3 =>
    ["Any city or county may allow land subject to an enforceable restriction under the Williamson Act or a migratory waterfowl habitat contract to be assessed in accordance with one or more of the following:",
    "(a) Land specified in paragraph (1) of subdivision (a) of Section 16142 of the Government Code shall be assessed at the value determined as provided in Section 423, but not to exceed a uniformly applied percentage of its base year value pursuant to Section 110.1, adjusted to reflect the percentage change in the cost of living not to exceed 2 percent per year. In no event shall that percentage be less than 70 percent.",
    "(b) Prime commercial rangeland shall be assessed at the value determined as provided in Section 423, but not to exceed a uniformly applied percentage of its base year value pursuant to Section 110.1, adjusted to reflect the percentage change in the cost of living not to exceed 2 percent per year. In no event shall that percentage be less than 80 percent.",
    "For purposes of this subdivision, “prime commercial rangeland” means rangeland that meets all of the following physical-chemical parameters:",
    "(1) Soil depth of 12 inches or more.",
    "(2) Soil texture of fine sandy loam to clay.",
    "(3) Soil permeability of rapid to slow.",
    "(4) Soil with at least 2.5 inches of available water holding capacity in profile.",
    "(5) A slope of less than 30 percent.",
    "(6) A climate with 80 or more frost-free days per year.",
    "(7) Ten inches or more average annual precipitation.",
    "(8) When managed at potential, the land generally requires less than 17 acres to support one animal unit per year.",
    "Property owners of land specified in this subdivision shall demonstrate that their land falls within the above definition when requested by the city or county.",
    "(c) Land specified in paragraph (2) of subdivision (a) of Section 16142 of the Government Code shall be assessed at the value determined as provided in Section 423, but not to exceed a uniformly applied percentage of its base year value pursuant to Section 110.1, adjusted to reflect the percentage change in the cost of living not to exceed 2 percent per year. In no event shall that percentage be less than 90 percent.",
    "(d) Waterfowl habitat shall be assessed at the value determined as provided in Section 423.7 but not to exceed a uniformly applied percentage of its base year value pursuant to Section 110.1, adjusted to reflect the percentage change in the cost of living not to exceed 2 percent per year. In no event shall that percentage be less than 90 percent."]
  -- CA:423.7@RTC423.7.1983128116
  | .ca423x7 =>
    ["(a) When valuing open-space land subject to a wildlife habitat contract, as defined in subdivision (f) of Section 421, the board, for purposes of surveys required by Section 15640 of the Government Code, and all assessors shall value that land by using the average current per-acre value based on recent sales including the sale of an undivided interest therein, of lands subject to a wildlife habitat contract within the same county. Whenever ownership of open-space land is held by a corporation and the principal underlying asset of that corporation is represented by those lands, the price received for each bona fide sale of shares of stock in those corporations or certificates of membership in nonprofit corporations shall be treated as a sale of open-space land by the assessor in determining average value for open-space lands within the meaning of this section.",
    "(b) In the valuation of open-space land subject to a wildlife habitat contract as defined in subdivision (f) of Section 421, irrespective of the number of parcels represented by a single ownership, the assessor shall use sales of less than 150 acres in determining the average value of those lands only if the sale is of an undivided interest of land subject to a wildlife habitat contract as defined in subdivision (f) of Section 421. The assessor shall not use any other sale of less than 150 acres of land.",
    "(c) In the event of sales of corporate stock or membership, as referred to in subdivision (a), the assessor shall determine the average per-acre sales price and multiply such sales price by the number of acres held under the single ownership from which the land was sold, in order to determine the current total value of the single ownership.",
    "(d) The assessor shall then determine the average current per-acre value of that land subject to a wildlife habitat contract, as defined in subdivision (f) of Section 421, by adding the current value of all those lands including corporate sales as set forth in subdivision (c), of which there has been a recent sale, and then dividing the total current value by the total number of acres of all that land of which there has been a recent sale.",
    "(e) Whenever less than 10 years remain to the expiration of a wildlife habitat contract, the value of land determined under subdivision (a) shall be modified pursuant to this subdivision. If the full cash value of that land as determined under Section 110.1 is greater than the value determined under subdivision (a) of this section, a pro rata share of the amount of that difference shall be added in annual equal installments to the value determined pursuant to subdivision (a) over the remaining term of the wildlife habitat contract.",
    "(f) Owners of open-space land subject to a wildlife habitat contract which has been used exclusively for habitat by native or migratory wildlife, recreation, and native pasture shall report the sale of that land, or an interest therein, to the county assessor within 30 days of the sale.",
    "(g) In the event that a wildlife habitat contract is canceled upon the application of an owner of the land covered by the contract, a penalty equal to 6 percent of the full cash value of the land as determined under Section 110.1 on the lien date next following cancellation shall be imposed. The penalty shall become delinquent on the December 10 next following that lien date and shall be treated in all respects as a delinquent penalty imposed under Section 2617 or 2704. This subdivision shall not apply when a wildlife habitat contract is canceled without the consent of an owner of the land affected.",
    "(h) The provisions of Section 426 shall not apply to any lands valued for assessment purposes pursuant to the provisions of this section.",
    "(i) The assessor shall not value any land under a single ownership under this section unless the owners of that land have provided the assessor with a schedule of sales of that land that have occurred during the previous four years.",
    "(j) If there are no prior sales within the county of open-space land subject to a wildlife contract and used exclusively for habitat by native or migratory wildlife, recreation, and native pasture, the assessor shall value the land pursuant to Section 110.1.",
    "(k) Unless a party to an instrument which creates an enforceable restriction expressly prohibits that valuation, the valuation resulting from the method described in this section shall not exceed the valuation that would have resulted by calculation under Section 110.1, as though the property was not subject to an enforceable restriction in the base year."]
  -- CA:423.8@RTC423.8.200261639
  | .ca423x8 =>
    ["(a) Notwithstanding the acreage requirement specified in subdivision (f) of Section 421, both of the following apply with respect to enrollment in a wildlife habitat contract:",
    "(1) Any open-space land that has been restricted as wildlife or endangered species habitat by a political subdivision of the state or entity of state government shall, upon the request of the owner of that land, be enrolled in a wildlife habitat contract with the political subdivision of the state or entity of state government that has so restricted the subject open-space land.",
    "(2) Any open-space land that has been restricted as wildlife or endangered species habitat by an agency of the federal government shall, upon the request of the landowner, be enrolled in a wildlife habitat contract with the city or county having jurisdiction over the restricted open-space land.",
    "For any open-space land eligible for valuation under Section 422.5, 423, 423.3, 423.5, 426, or 435, that has also been enrolled in a wildlife habitat contract pursuant to this section, the controlling value of the land shall, except as otherwise provided in the following sentence, be the lower of the values determined for that land pursuant to those sections or Section 402.1. Other lands enrolled in a wildlife habitat contract pursuant to this section shall be assessed at the value determined as provided in Section 402.1.",
    "(b) In no event shall this section or Section 421 be construed to authorize a political subdivision or any entity of the state or federal government to restrict the otherwise lawful use of property by designating all or part of that property as wildlife habitat or endangered species habitat without the consent of the owner of that property.",
    "(c) It is the intent of the Legislature in adding this section to establish a nonexclusive alternative method of recognizing, for purposes of property taxation, the existence of certain governmental restrictions on the use of property. Neither this section nor Section 402.1 shall be construed or applied to require the existence of a wildlife habitat contract, as described in this section, as a necessary condition for recognizing the effect upon the taxable value of property of any enforceable restriction that is recognized under Section 422, 422.5, or 402.1 and is legally established by statute, regulation, or any action or classification by a governmental entity, for the benefit of wildlife, endangered species, or their habitats."]
  -- CA:423.5@RTC423.5.198467821
  | .ca423x5 =>
    ["When valuing open-space land which is enforceably restricted and used for the production of timber for commercial purposes, the county assessor shall not consider sales data on lands, whether or not enforceably restricted, but shall determine the value of such timberland to be the present worth of the income which the future harvest of timber crops from the land and the income from other allowed compatible uses can reasonably be expected to yield under prudent management. The value of timberland pursuant to this section shall be determined in accordance with rules and regulations issued by the board. In determining the value of timberland pursuant to this section, the board and the county assessor shall use the capitalization rate derived pursuant to subdivision (b) of Section 423. The ratio prescribed in Section 401 shall be applied to the value of the land determined in accordance with this section to obtain its assessed value.",
    "For the purposes of this section, the income of each acre of land shall be presumed to be no less than two dollars ($2), and the present worth of this income shall not be reduced by the value of any exempt timber on the land.",
    "There shall be a rebuttable presumption that “prudent management” does not include use of the land for recreational use, as defined in subdivision (n) of Section 51201 of the Government Code, unless the land is actually devoted to such use."]
  -- CA:431@RTC431.199897226
  | .ca431 =>
    ["For purposes of this article, the following terms have the following meaning:",
    "(a) “Timber” means trees of any species maintained for eventual harvest for forest products purposes, whether planted or of natural growth, standing or down, on privately or publicly owned lands, including Christmas trees, but does not mean nursery stock.",
    "(b) “Timberland” means land zoned pursuant to Chapter 6.7 (commencing with Section 51100) of Part 1 of Division 1 of Title 5 of the Government Code.",
    "(c) “Timber Advisory Committee” means a standing committee appointed by the board composed of one representative of the Board of Equalization, one representative of the State Board of Forestry and Fire Protection, five assessors from the rate adjustment counties defined in Section 38105, and one member representing small-scale timber owners, and one member representing large-scale timber owners."]
  -- CA:434.1@RTC434.1.1976176
  | .ca434x1 =>
    ["(a) On or before March 1, 1977, the board after consultation with the Timber Advisory Committee shall adopt rules setting forth final procedures for grading timberland on the basis of its site quality and operability. Such rules shall follow the format set forth in Section 434.",
    "(b) On or before March 1, 1978, each assessor in accordance with rules set forth in subdivision (a) shall grade all timberland in his county. The assessor’s grading is subject to the appeals procedure established by law for other assessments as provided in Chapter 1 (commencing with Section 1601) of Part 3."]
  -- CA:434.5@RTC434.5.19979409
  | .ca434x5 =>
    ["(a) On March 1, 1984, for the Redwood Region and Pine-Mixed Conifer Region, and on January 1, 1985, for the Whitewood Subzone of the Redwood Region, and January 1 of each year thereafter, the value per acre of timberland zoned under the provisions of Section 51110 or Section 51113 of the Government Code shall be determined from the following schedule:",
    "Redwood Region | Site I | $180 Site II | $150 Site III | $130 Site IV | $114 Site V (and inoperable) | $ 35 Pine-Mixed Conifer Region | Site I | $ 98 Site II | $ 69 Site III | $ 56 Site IV | $ 39 Site V (and inoperable) | $ 23 Whitewood Subzone of the Redwood Region | Site I | $130 Site II | $ 95 Site III | $ 80 Site IV | $ 60 Site V (and inoperable) | $ 30",
    "For purposes of this section:",
    "(1) “Redwood Region” means all those timberlands located in Del Norte, Humboldt, Sonoma, Marin, Monterey, Santa Cruz, and San Mateo Counties and that portion of Mendocino County which lies west and south of the main Eel River.",
    "(2) “Whitewood Subzone of the Redwood Region” means that timberland located within the Redwood Region within which the assessor has determined that redwood did not exist as a species in the composition of the original timber stand, or which has not been replanted with redwood for commercial purposes.",
    "(3) “Pine-Mixed Conifer Region” means all other timberlands outside the Redwood Region.",
    "When the assessor, pursuant to Section 434, designates a timberland parcel or portion thereof as inoperable, that timberland parcel or portion thereof shall be valued as if it is Site V.",
    "(b) In 1985, the board shall determine the current value of timberland by the following process:",
    "(1) For each fiscal year between July 1, 1979, and June 30, 1984, divide the total value of all timber harvested within the state, less miscellaneous forest products not reported by board foot volume, by the total volume of timber harvested, as reported pursuant to Section 38402. Average the five fiscal year values to obtain the five-year periodic immediate harvest value.",
    "(2) For each fiscal year between July 1, 1978, and June 30, 1983, follow the same procedure as described in paragraph (1).",
    "(3) Divide the value obtained by paragraph (1) by the value obtained by paragraph (2) to obtain the percentage change, rounded to the nearest one-tenth of 1 percent.",
    "(4) Increase or decrease to the nearest dollar the full market values contained in subdivision (a) by one-half of the percentage change determined by paragraph (3).",
    "(c) Beginning January 1, 1986, and each year thereafter, the board shall determine the current value of timberland using the same procedure as described in subdivision (b), except that this adjustment shall be made to the prior year’s adjusted values, and the five-year periodic immediate harvest values shall be successively one year more recent.",
    "(d) The board shall certify the values determined pursuant to this section to the county assessors by November 30 of each year.",
    "(e) The Legislature finds and declares that the foregoing values are consistent with the taxation of timberland used primarily for growing timber and that these values are consistent with the intent of subdivision (j) of Section 3 of Article XIII of the Constitution."]
  -- CA:435@RTC435.198311982
  | .ca435 =>
    ["(a) In preparing the assessment roll for the 1984–85 fiscal year and each fiscal year thereafter, the assessor shall use as the value of each parcel of timberland the appropriate site value pursuant to Section 434.5 plus the value, if any, attributable to existing, compatible, nonexclusive uses of the land. Assessments of values attributable to compatible uses determined in accordance with this part are subject to the appeals procedure established by law for other assessments.",
    "(b) Nothing in this article shall prevent the assessor in valuing timberland from taking into consideration the existence of any mines, minerals, and quarries in or upon the land being valued, including, but not limited to, geothermal resources and oil, gas, and other hydrocarbon substances.",
    "(c) The provisions of this article shall not apply to any structure on the land being valued or to an area of reasonable size used as a site for approved compatible uses."]
  -- CA:437@RTC437.198467823
  | .ca437 =>
    ["Whenever the debt limit of a taxing agency is based wholly or in part on the assessed value of the agency, there shall be added to such assessed value the assessed valuation equivalents of revenue amounts certified pursuant to Section 27423 of the Government Code.",
    "The assessed valuation equivalents for revenue amounts certified pursuant to Section 27423 of the Government Code shall be derived by multiplying such amounts by a factor of 100 and dividing the product by the secured tax rate for the prior year."]
end TaxLaw.StateProcedureCompletingLocalRollLaw
