import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.SingleDecisionsSpecificTradeFromCA_6043Law
open Lean

inductive Code where
  | byCA_6043
  | byCA_6046
  | byCA_6391
  | byCA_6403
  | byCA_6407
  | byCA_6408
  | byCA_6409
  | byCA_32457
  | byCA_19731
  | byCA_19734
  | byCA_19738
  | byCA_7053
  | byCA_7054
  | byCA_7055
  | byCA_7071
  | byCA_7075
  | byCA_7076
  | byCA_7089
  | byCA_7098
  | byCA_7101_3
  | byCA_7101
  | byCA_7104_1
  | byCA_7153
  | byCA_7154
  | byCA_7176
  | byCA_11337
  | byCA_11651_5
  | byCA_40045
  | byCA_40046
  | byCA_1017
  | byCA_1018
  | byCA_1019
  | byCA_1020
  | byCA_1137
  | byCA_1139
  | byCA_1140
  | byCA_1141
  | byCA_402_5
  | byCA_402_95
  | byCA_402_9
  | byCA_103
  | byCA_107_10
  | byCA_109
  | byCA_110_5
  | byCA_115
  | byCA_117
  | byCA_118
  | byCA_121
  | byCA_124
  | byCA_155_3
  | byCA_155
  | byCA_156
  | byCA_160
  | byCA_162_5
  | byCA_168_5
  | byCA_172
  | byCA_194_2
  | byCA_194_3
  | byCA_194_4
  | byCA_194_5
  | byCA_195_1
  | byCA_223
  | byCA_401_3
  | byCA_401
  | byCA_81
  | byCA_82
  | byCA_423_4
  | byCA_5331
  | byCA_5332
  | byCA_5362
  | byCA_5703
  | byCA_5705
  | byCA_5717
  | byCA_5718
  | byCA_5741
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .byCA_6043 => "6043"
  | .byCA_6046 => "6046"
  | .byCA_6391 => "6391"
  | .byCA_6403 => "6403"
  | .byCA_6407 => "6407"
  | .byCA_6408 => "6408"
  | .byCA_6409 => "6409"
  | .byCA_32457 => "32457"
  | .byCA_19731 => "19731"
  | .byCA_19734 => "19734"
  | .byCA_19738 => "19738"
  | .byCA_7053 => "7053"
  | .byCA_7054 => "7054"
  | .byCA_7055 => "7055"
  | .byCA_7071 => "7071"
  | .byCA_7075 => "7075"
  | .byCA_7076 => "CA:7076@RTC7076.20042266"
  | .byCA_7089 => "7089"
  | .byCA_7098 => "7098"
  | .byCA_7101_3 => "7101.3"
  | .byCA_7101 => "7101"
  | .byCA_7104_1 => "7104.1"
  | .byCA_7153 => "7153"
  | .byCA_7154 => "7154"
  | .byCA_7176 => "7176"
  | .byCA_11337 => "11337"
  | .byCA_11651_5 => "11651.5"
  | .byCA_40045 => "40045"
  | .byCA_40046 => "40046"
  | .byCA_1017 => "1017"
  | .byCA_1018 => "1018"
  | .byCA_1019 => "1019"
  | .byCA_1020 => "1020"
  | .byCA_1137 => "1137"
  | .byCA_1139 => "1139"
  | .byCA_1140 => "1140"
  | .byCA_1141 => "1141"
  | .byCA_402_5 => "402.5"
  | .byCA_402_95 => "402.95"
  | .byCA_402_9 => "402.9"
  | .byCA_103 => "103"
  | .byCA_107_10 => "107.10"
  | .byCA_109 => "109"
  | .byCA_110_5 => "110.5"
  | .byCA_115 => "115"
  | .byCA_117 => "117"
  | .byCA_118 => "118"
  | .byCA_121 => "121"
  | .byCA_124 => "124"
  | .byCA_155_3 => "155.3"
  | .byCA_155 => "155"
  | .byCA_156 => "156"
  | .byCA_160 => "160"
  | .byCA_162_5 => "162.5"
  | .byCA_168_5 => "168.5"
  | .byCA_172 => "172"
  | .byCA_194_2 => "194.2"
  | .byCA_194_3 => "194.3"
  | .byCA_194_4 => "194.4"
  | .byCA_194_5 => "194.5"
  | .byCA_195_1 => "195.1"
  | .byCA_223 => "223"
  | .byCA_401_3 => "401.3"
  | .byCA_401 => "401"
  | .byCA_81 => "81"
  | .byCA_82 => "82"
  | .byCA_423_4 => "423.4"
  | .byCA_5331 => "5331"
  | .byCA_5332 => "5332"
  | .byCA_5362 => "5362"
  | .byCA_5703 => "5703"
  | .byCA_5705 => "5705"
  | .byCA_5717 => "5717"
  | .byCA_5718 => "5718"
  | .byCA_5741 => "5741"

def Code.words : Code → List String
  -- CA:6043@RTC6043.201952
  | .byCA_6043 =>
    ["A marketplace facilitator that is registered with the department or required to register with the department under Chapter 2 (commencing with Section 6051) or Chapter 3 (commencing with Section 6201) and that facilitates a retail sale of tangible personal property by a marketplace seller is the retailer selling or making the sale of the tangible personal property sold through its marketplace for purposes of this part."]
  -- CA:6046@RTC6046.20214216
  | .byCA_6046 =>
    ["If the marketplace facilitator demonstrates to the satisfaction of the department that the marketplace facilitator has made a reasonable effort to obtain accurate and complete information from an unrelated marketplace seller about a retail sale and that the failure to remit the correct amount of taxes or fees imposed under this part, or under any other law that imposes a fee administered pursuant to Part 30 (commencing with Section 55001), was due to incorrect or incomplete information provided to the marketplace facilitator by the unrelated marketplace seller, then the marketplace facilitator shall be relieved of liability for the taxes or fees for that retail sale. This section does not apply with regard to a retail sale for which the marketplace facilitator is the retailer selling or making the sale of the tangible personal property on its own behalf or if the marketplace facilitator and marketplace seller are related. Where a marketplace facilitator is relieved of liability for the taxes or fees on a retail sale under this section, the marketplace seller is the retailer for that retail sale."]
  -- CA:6391@RTC6391.1967832
  | .byCA_6391 =>
    ["There are exempted from the computation of the amount of the sales tax the rentals payable under a lease of tangible personal property for any period of time for which the lessor is obligated to lease the property for an amount fixed by the lease prior to August 1, 1965, and the lessor did not elect under Sections 6094 or 6244 to pay use tax measured by the amount of the rental charge. The lessor shall be deemed not to be obligated for any period of time for which he has the unconditional right to terminate the lease upon notice, whether or not the right is exercised."]
  -- CA:6403@RTC6403.198913871
  | .byCA_6403 =>
    ["The storage, use, or other consumption in this state of property donated by any seller to any organization described in Section 170(b)(1)(A) of the Internal Revenue Code and located in California, is exempt from the use tax. A museum shall not be a qualifying donee organization under this section unless the museum is a nonprofit museum described in subdivision (c) of Section 6366.4, and uses the donated property exclusively for display purposes within a museum."]
  -- CA:6407@RTC6407.1967832
  | .byCA_6407 =>
    ["The possession of, or the exercise of any right or power over, tangible personal property under a lease of such property is exempt from the use tax for any period of time for which the lessee is obligated to lease the property for an amount fixed by the lease prior to August 1, 1965. The lessee shall be deemed not to be obligated for any period of time for which he has the unconditional right to terminate the lease upon notice, whether or not the right is exercised."]
  -- CA:6408@RTC6408.197826
  | .byCA_6408 =>
    ["The storage, use, or other consumption in this state of medical health information literature purchased by any organization formed and operated for charitable purposes which qualifies for the exemption provided by Section 214 (known as the “welfare exemption”), which is engaged in the dissemination of medical health information, is exempted from the use tax; provided, however, that such purchases are made from a national office, or another branch of that national office, of the same organization."]
  -- CA:6409@RTC6409.197826
  | .byCA_6409 =>
    ["The storage, use, or other consumption in this state of health and safety educational materials and insignia routinely sold in connection with health and safety and first aid classes, purchased or sold by any national organization formed and operated for charitable purposes which qualifies for the exemption provided by Section 214 (known as the “welfare exemption”), which is engaged in the dissemination of health and safety information, is exempted from the use tax; provided, however, that such purchases are made from a national office or another branch or chapter of such national office of the same organization."]
  -- CA:32457@RTC32457.1996108747
  | .byCA_32457 =>
    ["Notwithstanding Section 15619 of the Government Code, all information contained in the Vendor’s Report of Beer Shipments into California may be made public."]
  -- CA:19731@RTC19731.200422611
  | .byCA_19731 =>
    ["The tax amnesty program shall be conducted during a two-month period beginning February 1, 2005, and ending March 31, 2005, inclusive, or during a timeframe ending no later than June 30, 2005, pursuant to Section 19733. The program shall apply to tax liabilities for taxable years beginning before January 1, 2003."]
  -- CA:19734@RTC19734.200422611
  | .byCA_19734 =>
    ["Notwithstanding any other provision of this chapter, if any overpayment of tax shown on an original or amended return filed under this article is refunded or credited within 180 days after the return is filed, no interest shall be allowed under Section 19340 on that overpayment."]
  -- CA:19738@RTC19738.20053987
  | .byCA_19738 =>
    ["Any taxpayer who has an existing installment payment agreement under Section 19008 as of the start of the amnesty program, and who does not participate in the amnesty program, may not be subject to the penalty imposed under Section 19777.5 with respect to amounts payable under that agreement."]
  -- CA:7053@RTC7053.194136
  | .byCA_7053 =>
    ["Every seller, every retailer as defined in subdivision (b) of Section 6015, and every person storing, using, or otherwise consuming in this State tangible personal property purchased from a retailer shall keep such records, receipts, invoices, and other pertinent papers in such form as the board may require."]
  -- CA:7054@RTC7054.194136
  | .byCA_7054 =>
    ["The board or any person authorized in writing by it may examine the books, papers, records, and equipment of any person selling tangible personal property and any person liable for the use tax and may investigate the character of the business of the person in order to verify the accuracy of any return made, or, if no return is made by the person, to ascertain and determine the amount required to be paid."]
  -- CA:7055@RTC7055.194136
  | .byCA_7055 =>
    ["In administration of the use tax the board may require the filing of reports by any person or class of persons having in his or their possession or custody information relating to sales of tangible personal property the storage, use, or other consumption of which is subject to the tax. The reports shall be filed when the board requires and shall set forth the names and addresses of purchasers of the tangible personal property, the sales price of the property, the date of sale, and such other information as the board may require."]
  -- CA:7071@RTC7071.20042266
  | .byCA_7071 =>
    ["The tax amnesty program shall be conducted for a two month period beginning February 1, 2005 through March 31, 2005, inclusive, or during a timeframe ending no later than June 30, 2005. The program shall apply to tax liabilities due and payable for tax reporting periods beginning before January 1, 2003."]
  -- CA:7075@RTC7075.20042266
  | .byCA_7075 =>
    ["Any taxpayer who has an existing installment payment agreement under Section 6832 as of the start of the amnesty program, and who does not participate in the amnesty program, may not be subject to the penalty imposed under Section 7074."]
  -- CA:7076@RTC7076.20042266
  | .byCA_7076 =>
    ["The board shall issue forms and instructions and take other actions needed to implement this article. The provisions contained in subdivision (c) of Section 19735, to the extent feasible and practical, shall also apply to the board."]
  -- CA:7089@RTC7089.198815741
  | .byCA_7089 =>
    ["No later than July 1, 1989, the board shall, in cooperation with the State Bar of California, the California Society of Certified Public Accountants, the Taxpayers’ Rights Advocate, and other interested taxpayer-oriented groups, develop a plan to reduce the time required to resolve petitions for redetermination and claims for refunds. The plan shall include determination of standard time frames and special review of cases which take more time than the appropriate standard time frame."]
  -- CA:7098@RTC7098.19896546
  | .byCA_7098 =>
    ["For the purposes of this part only, the board shall not revoke or suspend a person’s permit pursuant to Section 6070 or 6072 unless the board has mailed a notice preliminary to revocation or suspension which indicates that the person’s permit will be revoked or suspended by a date certain pursuant to that section. The board shall mail the notice preliminary to revocation or suspension to the taxpayer at least 60 days before the date certain."]
  -- CA:7101.3@RTC7101.3.2003137
  | .byCA_7101_3 =>
    ["Notwithstanding Section 7101, all revenues, less refunds, derived from the taxes imposed to Sections 6051.5 and 6201.5 shall be deposited in the State Treasury to the credit of the Fiscal Recovery Fund, as established pursuant to Section 99008 of the Government Code."]
  -- CA:7101@RTC7101.201172711
  | .byCA_7101 =>
    ["All fees, taxes, interest, and penalties imposed and all amounts of tax required to be paid to the state under this part, and restitution orders or any other amounts otherwise authorized by law to be collected by the board, or any other amounts imposed by a court of competent jurisdiction to be paid to the board shall, except as provided in Section 6452.1, be paid to the board in the form of remittances payable to the State Board of Equalization of the State of California. The board shall transmit the payments to the Treasurer to be deposited in the State Treasury to the credit of the Retail Sales Tax Fund."]
  -- CA:7104.1@RTC7104.1.20037161
  | .byCA_7104_1 =>
    ["Notwithstanding any other provision of law, the requirements imposed on cities and counties by subdivision (f) of Section 7104 shall not apply for any fiscal year in which the transfer of revenues from the General Fund to the Transportation Investment Fund is suspended pursuant to Article XIXB of the California Constitution and funds consequently are not made available for allocation to cities or counties pursuant to paragraphs (4) and (5) of subdivision (c) of Section 7104."]
  -- CA:7153@RTC7153.1984149015
  | .byCA_7153 =>
    ["Any violation of this part by any person, except as otherwise provided, is a misdemeanor. Each offense shall be punished by a fine of not less than one thousand dollars ($1,000) and not more than five thousand dollars ($5,000), or imprisonment not exceeding one year in the county jail, or both the fine and imprisonment in the discretion of the court."]
  -- CA:7154@RTC7154.19929028
  | .byCA_7154 =>
    ["Any prosecution for violation of any of the penal provisions of this part shall be instituted within five years after the commission of the offense, or within two years after the violation is discovered, whichever is later."]
  -- CA:7176@RTC7176.194136
  | .byCA_7176 =>
    ["In the determination of any case arising under this part the rule of res judicata is applicable only if the liability involved is for the same quarterly period as was involved in another case previously determined."]
  -- CA:11337@RTC11337.198111329
  | .byCA_11337 =>
    ["Between August 1 and August 21, the assessments made by the board shall be open for inspection by all persons interested."]
  -- CA:11651.5@RTC11651.5.19781209
  | .byCA_11651_5 =>
    ["If the board for any reason fails to complete the private railroad car tax assessments by the time specified in Section 11336, it may nevertheless complete them within the next calendar month. In such case there shall be added one calendar month to the dates specified in Sections 11337, 11338, 11401, 11404, and 11405. The board shall notify each assessee by mail at his address as it appears in the records of the board of the substituted dates during which the assessment may be examined, a petition for reassessment filed, and the tax paid without penalty."]
  -- CA:40045@RTC40045.1974991
  | .byCA_40045 =>
    ["For the purpose of the proper administration of this part it shall be presumed that electrical energy sold by an electric utility in this state to other than an electric utility is consumed by the purchaser in this state until the contrary is established."]
  -- CA:40046@RTC40046.1974991
  | .byCA_40046 =>
    ["The amount of kilowatt-hours of electrical energy determined by or stated on a billing of an electric utility in accordance with its business practices and accounting records to have been sold to a consumer during any calendar quarter or billing period of the electric utility shall be presumed to be correct. The presumption may be rebutted by evidence which establishes that the amount of kilowatt-hours was other than such amount."]
  -- CA:1017@RTC1017.1939154
  | .byCA_1017 =>
    ["As used in this article, “goods in transit” means personal property which, on the lien date, is in transit and is possessed or controlled and managed by an intrastate water carrier."]
  -- CA:1018@RTC1018.1939154
  | .byCA_1018 =>
    ["As used in this article, “residence of the owner” means the county where the goods in transit were produced or from which the shipment was made, if the owner owns real property other than possessory interests there, or, if he does not own real property other than possessory interests there, his place of domicile."]
  -- CA:1019@RTC1019.1939154
  | .byCA_1019 =>
    ["Goods in transit have the residence of the owner as their situs for taxation."]
  -- CA:1020@RTC1020.1939154
  | .byCA_1020 =>
    ["Every intrastate water carrier shall file a copy of the bill of lading or manifest for all goods in transit with the forwarding agent or warehouse proprietor for delivery to the assessor of his county. If the goods are delivered for transportation by other persons, the intrastate water carrier shall report the goods in transit to the assessor of the county from which they were received."]
  -- CA:1137@RTC1137.1939154
  | .byCA_1137 =>
    ["Where a ferry connects points in more than one county, the wharves, storehouses, and stationary property connected with it shall be assessed in the county where located, and the ferryboats shall be assessed in equal proportions in the counties it connects."]
  -- CA:1139@RTC1139.1939154
  | .byCA_1139 =>
    ["Except as otherwise provided in this article, when the owner or master of a taxable vessel gives written notice of its habitual place of mooring when not in service to the assessor of the county where the vessel is documented, the vessel shall be assessed only in the county where habitually moored."]
  -- CA:1140@RTC1140.1939154
  | .byCA_1140 =>
    ["Vessels, except ferryboats, regularly engaged in transporting passengers or cargo between two or more ports and vessels concerning which notice of habitual place of mooring has not been given shall be assessed only in the county where documented."]
  -- CA:1141@RTC1141.1939154
  | .byCA_1141 =>
    ["Vessels not required to be documented shall be assessed in the county where habitually moored when not in service."]
  -- CA:402.5@RTC402.5.20143251
  | .byCA_402_5 =>
    ["When valuing property by comparison with sales of other properties, in order to be considered comparable, the sales shall be sufficiently near in time to the valuation date, and the properties sold shall be located sufficiently near the property being valued, and shall be sufficiently alike in respect to character, size, situation, usability, zoning, or other legal restriction as to use unless rebutted pursuant to Section 402.1, to make it clear that the properties sold and the properties being valued are comparable in value and that the cash equivalent price realized for the properties sold may fairly be considered as shedding light on the value of the property being valued. “Near in time to the valuation date” does not include any sale more than 90 days after the valuation date."]
  -- CA:402.95@RTC402.95.20047861
  | .byCA_402_95 =>
    ["In valuing property under the income method of appraisal, the assessor shall exclude from income the benefit from federal and state low-income housing tax credits allocated by the California Tax Credit Allocation Committee pursuant to Section 42 of the Internal Revenue Code and Sections 12206, 17058, and 23610.5."]
  -- CA:402.9@RTC402.9.199994110
  | .byCA_402_9 =>
    ["In valuing property for persons of low and moderate income that is financed under Section 236 or Section 515 of the federal National Housing Act, since federal restrictions accompanying these programs substantially affect actual income and expenses of the property owner, the assessor shall not consider as income any interest subsidy payments made to a lender on that property by the federal government."]
  -- CA:103@RTC103.1939154
  | .byCA_103 =>
    ["“Property” includes all matters and things, real, personal, and mixed, capable of private ownership."]
  -- CA:107.10@RTC107.10.20237851
  | .byCA_107_10 =>
    ["For purposes of paragraph (1) of subdivision (a) of Section 107, there is no independent possession or use of land or improvements if that possession or use is a tenancy in a residential unit of a publicly owned housing project by a low-income household, as defined by Section 50079.5 of the Health and Safety Code, rented at affordable rents as described in Section 50053 of the Health and Safety Code."]
  -- CA:109@RTC109.1939154
  | .byCA_109 =>
    ["“Roll” means the entire assessment roll. The “secured roll” is that part of the roll containing State assessed property and property the taxes on which are a lien on real property sufficient, in the opinion of the assessor, to secure payment of the taxes. The remainder of the roll is the “unsecured roll.” The “local roll” is those parts of the secured and unsecured roll containing property which it is the county assessor’s duty to assess. The “board roll” is that part of the secured roll containing State assessed property."]
  -- CA:110.5@RTC110.5.1978292
  | .byCA_110_5 =>
    ["“Full value” means fair market value, full cash value, or such other value standard as is prescribed by the Constitution or in this code under the authorization of the Constitution."]
  -- CA:115@RTC115.1939154
  | .byCA_115 =>
    ["“Interest” in any property includes any legal or equitable interest."]
  -- CA:117@RTC117.1939154
  | .byCA_117 =>
    ["“Lien date” is the time when taxes for any fiscal year become a lien on property."]
  -- CA:118@RTC118.1939154
  | .byCA_118 =>
    ["“Assessment year” means the period beginning with a lien date and ending immediately prior to the succeeding lien date for taxes levied by the same agency."]
  -- CA:121@RTC121.19418
  | .byCA_121 =>
    ["“Taxing agency” includes the State, county, and city. “Taxing agency” also includes every district that assesses property for taxation purposes and levies taxes or assessments on the property so assessed."]
  -- CA:124@RTC124.19849881.1
  | .byCA_124 =>
    ["“Current taxes” means taxes which are a lien on property, but which are not included in “amount of defaulted taxes” except that, between a lien date and the time in the same calendar year when property is declared to be tax-defaulted, the taxes becoming a lien on this lien date in such calendar year are not yet “current taxes.”"]
  -- CA:155.3@RTC155.3.19804116
  | .byCA_155_3 =>
    ["The time fixed for the performance of any act by the auditor or tax collector may be extended by the Controller for not more than 30 days, or, in the case of public calamity, 40 days. If an extension of time is granted, the Controller shall give written notice thereof to the county auditor, tax collector, assessor, and board of supervisors. There shall be the same extension of time for any act of the Controller dependent on the act for which time was extended."]
  -- CA:155@RTC155.20034718
  | .byCA_155 =>
    ["The time fixed in this division for the performance of any act by the assessor or county board may be extended by the board or its executive director for not more than 30 days, or, in case of public calamity, 40 days. If an extension of time is granted, the executive director of the board shall give written notice thereof to the county auditor, county tax collector, and the officer or county board to whom the extension is granted. The executive director shall inform the board at its next regular meeting of any action with respect to extensions taken by him or her. There shall be the same extension of time for any act of the board dependent on the act for which time was extended."]
  -- CA:156@RTC156.1967609
  | .byCA_156 =>
    ["In the assessment, advertisement, and sale of real property for taxes, initial letters, abbreviations, and figures may be used to designate the township, range, section, or part of a section. Any other abbreviations approved by the board may be used if an explanation of them appears on each page of the roll or a reference appears on each page to a list of abbreviations within each volume of the roll, or if the procedure in Section 109.6 is adopted the list of abbreviations used shall be available to the public in the office of the tax collector. Such list of abbreviations shall be furnished to the tax collector by the assessor."]
  -- CA:160@RTC160.198614207
  | .byCA_160 =>
    ["In any action against the county to quiet title allowed under this division, service of process shall be made on the tax collector of the county where the real property is situated."]
  -- CA:162.5@RTC162.5.1957155
  | .byCA_162_5 =>
    ["Any taxing agency, including a taxing agency having its own system for the levying and collection of taxes or assessments, but excluding a county, may by ordinance or resolution of its governing body provide that the county recorder shall file, record, index, and make notations upon, written instruments pertaining to the assessment, sale, and deeding (whether to such agency or a purchaser therefrom) of property taxed or assessed by such agency in the same manner and with the same effect as provided in this division with respect to comparable instruments pertaining to property subject to county taxes, and the county recorder shall comply with such ordinance or resolution upon payment of the same fees as if the taxing agency were the county. The recorded duplicate of any deed to a taxing agency other than the State or county shall be forwarded by the county recorder to the officer designated in the ordinance or resolution."]
  -- CA:168.5@RTC168.5.19999418
  | .byCA_168_5 =>
    ["Any document required in this division to be acknowledged by the county clerk at no charge may be acknowledged by a notary public or other county official pursuant to Section 1181 of the Civil Code, at no charge."]
  -- CA:172@RTC172.20027759
  | .byCA_172 =>
    ["Whenever a manufactured home is destroyed on or after January 1, 1982, as the result of a disaster declared by the Governor, the owner shall be entitled to relief from local property taxation or vehicle license fees in accordance with the provisions of this chapter."]
  -- CA:194.2@RTC194.2.19993871
  | .byCA_194_2 =>
    ["On or before January 15 or May 15, whichever date is sooner, the tax collector of an eligible county shall certify to the Director of Finance the total amount of the most recent installment of property taxes for all eligible property on both the regular secured roll that were deferred pursuant to Section 194.1 or pursuant to an ordinance adopted by the eligible county pursuant to Section 195.1."]
  -- CA:194.3@RTC194.3.1988150714
  | .byCA_194_3 =>
    ["If an eligible county has adopted an ordinance in accordance with Section 194.9, the tax collector shall certify to the Director of Finance on or before January 31 or May 31, whichever date is sooner, the total amount of supplemental roll property tax deferral claims submitted pursuant to Section 194.9 to the county by 5 p.m. on the most recent property tax installment payment date."]
  -- CA:194.4@RTC194.4.19993872
  | .byCA_194_4 =>
    ["After the tax collector of an eligible county has certified an amount to the Director of Finance pursuant to Section 194.2 or Section 194.3, the director shall, within 30 days and after verification, certify this amount to the Controller for allocation to the county. Upon receipt of certification by the Director of Finance, the Controller shall make the appropriate allocation to the county within 10 working days thereafter."]
  -- CA:194.5@RTC194.5.19993873
  | .byCA_194_5 =>
    ["On or before the December 31 or April 30 next following an eligible county’s receipt of an allocation pursuant to Section 194.4, whichever date is sooner, the eligible county shall compute and remit to the Controller for deposit in the General Fund an amount equal to the amount of that allocation."]
  -- CA:195.1@RTC195.1.19993875
  | .byCA_195_1 =>
    ["Any eligible county may adopt an ordinance providing for the temporary postponement of the second consecutive installment of taxes on property on the regular secured roll until the next property tax installment payment date, and, notwithstanding any other provision of this chapter, also for the further postponement of the preceding installment of taxes on property on the regular secured roll which was deferred pursuant to Section 194.1, until that date. The state shall provide no reimbursement payments to local jurisdictions for the postponement of property taxes pursuant to this section, unless the Governor specifies otherwise in the proclamation of the emergency with respect to which the postponement was implemented."]
  -- CA:223@RTC223.1968236
  | .byCA_223 =>
    ["Fruit trees, nut trees, and grapevines of a grower, which are personal property, held on the lien date for subsequent planting in orchard or vineyard form and are planted during the assessment year by the grower shall be exempt from taxation. This section does not apply to plant nurseries."]
  -- CA:401.3@RTC401.3.19866089
  | .byCA_401_3 =>
    ["The assessor shall assess all property subject to general property taxation on the lien date as provided in Articles XIII and XIIIA of the Constitution and any legislative authorization thereunder."]
  -- CA:401@RTC401.19781207
  | .byCA_401 =>
    ["Every assessor shall assess all property subject to general property taxation at its full value."]
  -- CA:81@RTC81.1979242
  | .byCA_81 =>
    ["Where real property has been assessed using a base value other than the 1975 base value, the applicant in equalization proceedings pursuant to Chapter 1 (commencing with Section 1601) of Part 3 may establish the correct base year value applicable to the current year’s assessment, subject to the limitations of Section 80."]
  -- CA:82@RTC82.2017803
  | .byCA_82 =>
    ["An application for reduction in the value of new construction that is in progress on the lien date on the current roll may be filed during the regular filing period for that year as set forth in Section 1603 or 1840. An application for reduction in the base year value determined upon completion of new construction may be filed during the regular equalization period for the year in which the assessment is placed on the assessment roll or in any of the three succeeding years, as provided in Section 80."]
  -- CA:423.4@RTC423.4.200261638
  | .byCA_423_4 =>
    ["Land subject to a farmland security zone contract specified in Section 51296.1 of the Government Code shall be valued for assessment purposes at 65 percent of the value under Section 423 or 65 percent of the value under Section 110.1, whichever is lower."]
  -- CA:5331@RTC5331.19611703
  | .byCA_5331 =>
    ["Aircraft owned by the United States, by any foreign government, or by a consul or other official representative of any foreign government, are exempt from personal property taxation."]
  -- CA:5332@RTC5332.19611703
  | .byCA_5332 =>
    ["Aircraft owned by this State or by any county, city and county, city, district, political subdivision, public corporation or authority of this State are exempt from personal property taxation."]
  -- CA:5362@RTC5362.19611703
  | .byCA_5362 =>
    ["The assessor of the county in which the aircraft is habitually situated shall assess the aircraft at its market value."]
  -- CA:5703@RTC5703.198512504
  | .byCA_5703 =>
    ["“Racehorse” means each live horse, including a stallion, mare, gelding, ridgeling, colt, filly, or foal, that is or will be eligible to participate in or produce foals which will be eligible to participate in a horseracing contest in California wherein parimutuel racing is permitted under rules and regulations prescribed by the California Horse Racing Board. “Racehorse” does not mean or include any horse over three years old, or four years old in the case of an Arabian horse, that has not participated in a horserace contest on which parimutuel wagering is permitted or has not been used for breeding purposes in order to produce racehorses during the two previous calendar years."]
  -- CA:5705@RTC5705.1972665
  | .byCA_5705 =>
    ["“Annual tax” means a tax that is imposed on the owner for any racehorse domiciled in the State of California."]
  -- CA:5717@RTC5717.1972665
  | .byCA_5717 =>
    ["“Active racehorse” means a racehorse which has participated in a horseracing contest on which parimutuel wagering was permitted during the previous calendar year."]
  -- CA:5718@RTC5718.1972665
  | .byCA_5718 =>
    ["“Nonactive racehorse” means any racehorse which has not participated in any horseracing contest on which parimutuel wagering was permitted during the previous calendar year, except a racehorse three years of age or younger."]
  -- CA:5741@RTC5741.1972665
  | .byCA_5741 =>
    ["Foals born to a racehorse mare during the current calendar year shall be exempt from the tax imposed by this part or by any other part of this code."]
end TaxLaw.SingleDecisionsSpecificTradeFromCA_6043Law
