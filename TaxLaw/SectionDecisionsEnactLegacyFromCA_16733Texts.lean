import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.SectionDecisionsEnactLegacyFromCA_16733Law
open Lean

inductive Code where
  | readCA_16733
  | readCA_16734
  | readCA_16751
  | readCA_16752
  | readCA_16760
  | readCA_16761
  | readCA_16821
  | readCA_16852
  | readCA_16862
  | readCA_16870
  | readCA_16890
  | readCA_16903
  | readCA_16904
  | readCA_16911
  | readCA_7237
  | readCA_7283_51
  | readCA_7284_13
  | readCA_7284_8
  | readCA_7287_4
  | readCA_7287_8
  | readCA_2151
  | readCA_2186
  | readCA_2188_11
  | readCA_2191_5
  | readCA_2193
  | readCA_2195
  | readCA_2211
  | readCA_2232
  | readCA_2235
  | readCA_2237_5
  | readCA_2271_2
  | readCA_2192
  | readCA_10701
  | readCA_10702
  | readCA_10703
  | readCA_10704
  | readCA_10766
  | readCA_11002
  | readCA_17090
  | readCA_24275
  | readUS_88
  | readCA_7202_5
  | readCA_11102
  | readCA_11160
  | readCA_11901
  | readCA_11903
  | readCA_11921
  | readCA_11926
  | readCA_17276_22
  | readCA_24416_22
  | readCA_24352
  | readCA_61040
  | readUS_1241
  | readCA_17241
  | readCA_24343_3
  | readCA_6480_3
  | readCA_6592_5
  | readCA_25101_15
  | readCA_25101_1
  | readCA_25121
  | readCA_25122
  | readCA_25123
  | readCA_25128_7
  | readCA_25132
  | readCA_25134
  | readCA_17141
  | readCA_17143
  | readCA_24325
  | readCA_24426
  | readCA_24430
  | readUS_266
  | readCA_4105_1
  | readCA_4105
  | readCA_4110
  | readCA_4158
  | readCA_4222
  | readCA_4223
  | readCA_102
  | readCA_108
  | readCA_128
  | readCA_169
  | readCA_194_8
  | readCA_194_9
  | readCA_195
  | readCA_219
  | readCA_252_1
  | readCA_254_2
  | readCA_254
  | readCA_259_11
  | readCA_259_5
  | readCA_259_7
  | readCA_259_8
  | readCA_259_9
  | readCA_259
  | readCA_275_5
  | readCA_276_5
  | readCA_280
  | readCA_281
  | readCA_282_5
  | readCA_283
  | readCA_284
  | readCA_286
  | readCA_255_3
  | readCA_255_6
  | readCA_255_7
  | readCA_5140
  | readCA_24691
  | readCA_24401
  | readCA_24403
  | readUS_6674
  | readUS_7204
  | readCA_17506
  | readCA_17508
  | readCA_6073_1
  | readCA_6158
  | readCA_6168
  | readCA_17056
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .readCA_16733 => "16733"
  | .readCA_16734 => "16734"
  | .readCA_16751 => "16751"
  | .readCA_16752 => "16752"
  | .readCA_16760 => "16760"
  | .readCA_16761 => "16761"
  | .readCA_16821 => "16821"
  | .readCA_16852 => "16852"
  | .readCA_16862 => "16862"
  | .readCA_16870 => "16870"
  | .readCA_16890 => "16890"
  | .readCA_16903 => "16903"
  | .readCA_16904 => "16904"
  | .readCA_16911 => "16911"
  | .readCA_7237 => "7237"
  | .readCA_7283_51 => "7283.51"
  | .readCA_7284_13 => "7284.13"
  | .readCA_7284_8 => "7284.8"
  | .readCA_7287_4 => "7287.4"
  | .readCA_7287_8 => "7287.8"
  | .readCA_2151 => "2151"
  | .readCA_2186 => "2186"
  | .readCA_2188_11 => "2188.11"
  | .readCA_2191_5 => "2191.5"
  | .readCA_2193 => "2193"
  | .readCA_2195 => "2195"
  | .readCA_2211 => "2211"
  | .readCA_2232 => "2232"
  | .readCA_2235 => "2235"
  | .readCA_2237_5 => "2237.5"
  | .readCA_2271_2 => "2271.2"
  | .readCA_2192 => "2192"
  | .readCA_10701 => "10701"
  | .readCA_10702 => "10702"
  | .readCA_10703 => "10703"
  | .readCA_10704 => "10704"
  | .readCA_10766 => "10766"
  | .readCA_11002 => "11002"
  | .readCA_17090 => "17090"
  | .readCA_24275 => "24275"
  | .readUS_88 => "US:88"
  | .readCA_7202_5 => "7202.5"
  | .readCA_11102 => "11102"
  | .readCA_11160 => "11160"
  | .readCA_11901 => "11901"
  | .readCA_11903 => "11903"
  | .readCA_11921 => "11921"
  | .readCA_11926 => "11926"
  | .readCA_17276_22 => "17276.22"
  | .readCA_24416_22 => "24416.22"
  | .readCA_24352 => "24352"
  | .readCA_61040 => "61040"
  | .readUS_1241 => "US:1241"
  | .readCA_17241 => "17241"
  | .readCA_24343_3 => "24343.3"
  | .readCA_6480_3 => "6480.3"
  | .readCA_6592_5 => "6592.5"
  | .readCA_25101_15 => "25101.15"
  | .readCA_25101_1 => "25101.1"
  | .readCA_25121 => "25121"
  | .readCA_25122 => "25122"
  | .readCA_25123 => "25123"
  | .readCA_25128_7 => "25128.7"
  | .readCA_25132 => "25132"
  | .readCA_25134 => "25134"
  | .readCA_17141 => "17141"
  | .readCA_17143 => "17143"
  | .readCA_24325 => "24325"
  | .readCA_24426 => "24426"
  | .readCA_24430 => "24430"
  | .readUS_266 => "US:266"
  | .readCA_4105_1 => "4105.1"
  | .readCA_4105 => "4105"
  | .readCA_4110 => "4110"
  | .readCA_4158 => "4158"
  | .readCA_4222 => "4222"
  | .readCA_4223 => "4223"
  | .readCA_102 => "102"
  | .readCA_108 => "108"
  | .readCA_128 => "128"
  | .readCA_169 => "169"
  | .readCA_194_8 => "194.8"
  | .readCA_194_9 => "194.9"
  | .readCA_195 => "195"
  | .readCA_219 => "219"
  | .readCA_252_1 => "252.1"
  | .readCA_254_2 => "254.2"
  | .readCA_254 => "254"
  | .readCA_259_11 => "259.11"
  | .readCA_259_5 => "259.5"
  | .readCA_259_7 => "259.7"
  | .readCA_259_8 => "259.8"
  | .readCA_259_9 => "259.9"
  | .readCA_259 => "259"
  | .readCA_275_5 => "275.5"
  | .readCA_276_5 => "276.5"
  | .readCA_280 => "280"
  | .readCA_281 => "281"
  | .readCA_282_5 => "282.5"
  | .readCA_283 => "283"
  | .readCA_284 => "284"
  | .readCA_286 => "286"
  | .readCA_255_3 => "255.3"
  | .readCA_255_6 => "255.6"
  | .readCA_255_7 => "255.7"
  | .readCA_5140 => "5140"
  | .readCA_24691 => "24691"
  | .readCA_24401 => "24401"
  | .readCA_24403 => "24403"
  | .readUS_6674 => "US:6674"
  | .readUS_7204 => "US:7204"
  | .readCA_17506 => "17506"
  | .readCA_17508 => "17508"
  | .readCA_6073_1 => "6073.1"
  | .readCA_6158 => "6158"
  | .readCA_6168 => "6168"
  | .readCA_17056 => "17056"

def Code.words : Code → List String
  -- CA:16733@RTC16733.19771079
  | .readCA_16733 =>
    ["The Controller shall give notice of the deficiency determined, together with any penalty for failure to file a return or to show any transfer in the return filed, by personal service or by mail to the person filing the return at the address stated in the return, or, if no return is filed, to the person liable for the tax. Copies of the notice of deficiency may in like manner be given to such other persons as the Controller deems advisable."]
  -- CA:16734@RTC16734.19771079
  | .readCA_16734 =>
    ["In any case in which it is claimed that a deficiency has been determined in an erroneous amount, any person who is liable for the tax may, within three years after the determination was made, bring an action against the state in the superior court having jurisdiction to have the tax modified in whole or in part."]
  -- CA:16751@RTC16751.19771079
  | .readCA_16751 =>
    ["The tax imposed by this part is due upon a taxable distribution or a taxable termination as determined under applicable provisions of the federal generation skipping transfer tax."]
  -- CA:16752@RTC16752.19771079
  | .readCA_16752 =>
    ["The tax becomes delinquent from and after the last day allowed for filing a return for the generation skipping transfer."]
  -- CA:16760@RTC16760.20003638
  | .readCA_16760 =>
    ["If the tax is not paid before it becomes delinquent, it bears interest thereafter and until it is paid at the same rate per annum as provided in Section 6621(a)(2) of the Internal Revenue Code, compounded daily."]
  -- CA:16761@RTC16761.19771079
  | .readCA_16761 =>
    ["Every payment on the tax imposed by this part is applied, first, to any interest due on the tax, and then, if there is any balance, to the tax itself."]
  -- CA:16821@RTC16821.19771079
  | .readCA_16821 =>
    ["The writ shall be executed against any property of any person liable for the tax, or against any property subject to the lien of the tax."]
  -- CA:16852@RTC16852.19771079
  | .readCA_16852 =>
    ["Any person who has paid any tax imposed by this part which later is determined by judgment to have been in excess of the amount legally due, or an heir, the executor of the will, or the administrator of the estate of any such person, but not his assignee, is entitled to a refund in the amount of the excess paid within one year after the judgment becomes final."]
  -- CA:16862@RTC16862.19771079
  | .readCA_16862 =>
    ["After a hearing in which the Controller shall represent the state, the court shall review the Controller’s appraisement and determination of tax, and, as the case may require, shall by judgment modify or confirm the appraisement or determination in whole or in part."]
  -- CA:16870@RTC16870.20003639
  | .readCA_16870 =>
    ["Interest shall be allowed and paid upon any overpayment of tax due under this part in the same manner as provided in Section 6621(a)(1) and 6622 of the Internal Revenue Code."]
  -- CA:16890@RTC16890.19771079
  | .readCA_16890 =>
    ["Except as otherwise provided in this part, the provisions of the Code of Civil Procedure relative to judgments, new trials, appeals, attachments and execution of judgments, so far as applicable, govern all proceedings under this part."]
  -- CA:16903@RTC16903.19771079
  | .readCA_16903 =>
    ["Under rules and regulations upon which the Controller and Franchise Tax Board may agree, the Franchise Tax Board shall cooperate in the enforcement of this part by reporting to the Controller any changes in the gross or net income of any person, or any other information obtained in the enforcement of any act administered by the Franchise Tax Board which may in any way indicate that a transfer has been made which is taxable under this part."]
  -- CA:16904@RTC16904.19771079
  | .readCA_16904 =>
    ["Under rules and regulations upon which the Controller and State Board of Equalization may agree, the State Board of Equalization shall cooperate in the enforcement of this part by reporting to the Controller any information obtained in the enforcement of any act administered by the State Board of Equalization which may in any way indicate that a transfer has been made which is taxable under this part."]
  -- CA:16911@RTC16911.19771079
  | .readCA_16911 =>
    ["The Controller may allow any local, state, or federal official charged with the administration of any tax law to examine his generation skipping transfer tax records under such rules and regulations as he may prescribe."]
  -- CA:7237@RTC7237.1996104248
  | .readCA_7237 =>
    ["This chapter is enacted for the purpose of creating a special fund to cover the costs to the Department of the California Highway Patrol to deter commercial motor vehicle cargo thefts and provide security of highway carriers and cargoes throughout the state."]
  -- CA:7283.51@RTC7283.51.20049363
  | .readCA_7283_51 =>
    ["Notwithstanding any other provision of law, except in the case of fraud or the failure of a property owner to file a transient occupancy tax return, a city, county, or city and county may institute an action to collect unpaid transient occupancy taxes within four years of the date on which the transient occupancy taxes were required to be paid."]
  -- CA:7284.13@RTC7284.13.2018611
  | .readCA_7284_13 =>
    ["The provisions of this chapter are to be construed liberally so as to effectuate their intent, policy, and purposes."]
  -- CA:7284.8@RTC7284.8.2018611
  | .readCA_7284_8 =>
    ["This chapter shall be known and may be cited as the Keep Groceries Affordable Act of 2018."]
  -- CA:7287.4@RTC7287.4.199014111
  | .readCA_7287_4 =>
    ["Every retailer engaged in business in a city or county, or city and county, which has an operative ordinance enacted pursuant to this chapter shall, at the time of making the sales of aerosol paint containers or felt tip markers, collect the tax from the consumer and give to the consumer a receipt therefor in the manner and form prescribed by the State Board of Equalization."]
  -- CA:7287.8@RTC7287.8.199014111
  | .readCA_7287_8 =>
    ["The State Board of Equalization shall administer and enforce the provisions of this chapter, and may prescribe, adopt, and enforce, rules and regulations for those purposes pursuant to Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code. The board may prescribe the extent to which any rule or regulation shall be applied without retroactive effect."]
  -- CA:2151@RTC2151.1939154
  | .readCA_2151 =>
    ["The board of supervisors shall fix the rates of county and district taxes and shall levy the State, county, and district taxes as provided by law."]
  -- CA:2186@RTC2186.1939154
  | .readCA_2186 =>
    ["Every tax has the effect of a judgment against the person."]
  -- CA:2188.11@RTC2188.11.1994122213.5
  | .readCA_2188_11 =>
    ["The assessor shall separately assess undivided interests in accordance with Chapter 3 (commencing with Section 2801) of Part 5."]
  -- CA:2191.5@RTC2191.5.19671128
  | .readCA_2191_5 =>
    ["Section 2191.4 does not give the county a preference over any other lien which attached prior to the date when the certificate of delinquency of unsecured property tax, tax on possessory interest, tax on goods in transit or such tax on improvements respectively, was recorded, and the lien set forth in Section 2191.4 is subordinate to the preferences given to claims for personal services by Sections 1204 and 1206 of the Code of Civil Procedure."]
  -- CA:2193@RTC2193.1939611
  | .readCA_2193 =>
    ["Every lien created by this division has the effect of an execution duly levied against the property subject to the lien."]
  -- CA:2195@RTC2195.19975462
  | .readCA_2195 =>
    ["Thirty years after any tax becomes a lien, if the lien has not been otherwise removed, the lien ceases to exist and the tax is conclusively presumed to be paid. The official having charge of the records of the tax shall mark it “Conclusively presumed paid.” Property for which a power to sell has been recorded for nonpayment of taxes is not subject to the provisions of this section."]
  -- CA:2211@RTC2211.19812428
  | .readCA_2211 =>
    ["“Local agency” means any city, county, special district, authority or other political subdivision of the state."]
  -- CA:2232@RTC2232.198012569
  | .readCA_2232 =>
    ["Any funds received by a local agency or school district pursuant to the provisions of this chapter may be used for any public purpose."]
  -- CA:2235@RTC2235.1977309
  | .readCA_2235 =>
    ["Claims for direct and indirect costs filed pursuant to Sections 2229 and 2231 shall be filed in the manner prescribed by the State Controller."]
  -- CA:2237.5@RTC2237.5.1986145722.5
  | .readCA_2237_5 =>
    ["For the 1979–80 fiscal year and thereafter, except as provided by subdivision (b) of Section 12 of Article XIII of the Constitution, for purposes of computing tax rates on the unsecured tax roll, the county auditor may add to the 1-percent rate the rate levied on the prior year’s secured tax roll for indebtedness approved by the voters prior to July 1, 1978, and bonded indebtedness for the acquisition or improvement of real property approved by two-thirds of the voters on or after June 4, 1986, as described in subdivision (b) of Section 1 of Article XIIIA of the California Constitution."]
  -- CA:2271.2@RTC2271.2.1977309
  | .readCA_2271_2 =>
    ["The Controller shall issue, and shall revise, as needed, advisory guidelines to assist local agencies in determining when an additional property tax rate may be levied pursuant to Section 2271."]
  -- CA:2192@RTC2192.199549918
  | .readCA_2192 =>
    ["Except as otherwise specifically provided, all tax liens attach annually as of 12:01 a.m. on the first day of January preceding the fiscal year for which the taxes are levied."]
  -- CA:10701@RTC10701.194140
  | .readCA_10701 =>
    ["This part is known and may be cited as the “Vehicle License Fee Law.”"]
  -- CA:10702@RTC10702.194140
  | .readCA_10702 =>
    ["“Vehicle” means every vehicle subject to registration under the Vehicle Code."]
  -- CA:10703@RTC10703.194140
  | .readCA_10703 =>
    ["“Department” means the Department of Motor Vehicles."]
  -- CA:10704@RTC10704.19711437
  | .readCA_10704 =>
    ["“Horseless carriage” means any vehicle within the provisions of Section 5004 of the Vehicle Code."]
  -- CA:10766@RTC10766.19551653
  | .readCA_10766 =>
    ["For the purpose of this article, “trailer coach” shall have the same meaning that is provided in the Vehicle Code."]
  -- CA:11002@RTC11002.194140
  | .readCA_11002 =>
    ["The money in the Motor Vehicle License Fee Fund is hereby appropriated as provided in this chapter."]
  -- CA:17090@RTC17090.19925546
  | .readCA_17090 =>
    ["Gross income includes cash allowances received by an employee under a parking cash-out program, except any portion used for a ridesharing purpose and excluded from gross income by Section 17149."]
  -- CA:24275@RTC24275.2000862115
  | .readCA_24275 =>
    ["In the case of any taxpayer who is required to include the amount of any nuclear decommissioning costs in the taxpayer’s cost of service for ratemaking purposes, there shall be includable in the gross income of that taxpayer the amount so included for any taxable year."]
  -- US:88
  | .readUS_88 =>
    ["In the case of any taxpayer who is required to include the amount of any nuclear decommissioning costs in the taxpayer’s cost of service for ratemaking purposes, there shall be includible in the gross income of such taxpayer the amount so included for any taxable year."]
  -- CA:7202.5@RTC7202.5.19929053
  | .readCA_7202_5 =>
    ["In addition to the provisions set forth in paragraphs (1) to (8), inclusive, of subdivision (h) of Section 7202, a city, county, or city and county sales and use tax ordinance may provide that any person subject to a sales and use tax under the city's, county's, or city and county’s ordinance shall be entitled to credit against the payment of taxes due under that ordinance the amount of sales and use taxes due to the redevelopment agency pursuant to Section 7202.6."]
  -- CA:11102@RTC11102.19671221
  | .readCA_11102 =>
    ["As used in this part, “department” means the Department of Motor Vehicles."]
  -- CA:11160@RTC11160.20128382
  | .readCA_11160 =>
    ["This part is applicable only to the City and County of San Francisco."]
  -- CA:11901@RTC11901.196817
  | .readCA_11901 =>
    ["This act is known and may be cited as the “Documentary Transfer Tax Act.”"]
  -- CA:11903@RTC11903.196817
  | .readCA_11903 =>
    ["“Recorder” means the recorder of a county."]
  -- CA:11921@RTC11921.19671332
  | .readCA_11921 =>
    ["Any tax imposed pursuant to this part shall not apply to any instrument in writing given to secure a debt."]
  -- CA:11926@RTC11926.1974413
  | .readCA_11926 =>
    ["Any tax imposed pursuant to this part shall not apply with respect to any deed, instrument, or writing to a beneficiary or mortgagee, which is taken from the mortgagor or trustor as a result of or in lieu of foreclosure; provided, that such tax shall apply to the extent that the consideration exceeds the unpaid debt, including accrued interest and cost of foreclosure. Consideration, unpaid debt amount and identification of grantee as beneficiary or mortgagee shall be noted on said deed, instrument or writing or stated in an affidavit or declaration under penalty of perjury for tax purposes."]
  -- CA:17276.22@RTC17276.22.202623620
  | .readCA_17276_22 =>
    ["Notwithstanding Section 17276.2, 17276.5, or 17276.6, as those sections read on November 30, 2014, or Section 17276.1, 17276.4, or 17276.7 to the contrary, a net operating loss attributable to a taxable year beginning on or after January 1, 2008, shall be a net operating carryover to each of the 20 taxable years following the year of the loss, and a net operating loss attributable to a taxable year beginning on or after January 1, 2013, and before January 1, 2019, shall also be a net operating loss carryback to each of the two taxable years preceding the taxable year of loss."]
  -- CA:24416.22@RTC24416.22.202623642
  | .readCA_24416_22 =>
    ["Notwithstanding Section 24416.1, 24416.4, or 22416.7, or Section 24416.2, 24416.5, or 24416.6, as those sections read on November 30, 2014, to the contrary, a net operating loss attributable to a taxable year beginning on or after January 1, 2008, shall be a net operating carryover to each of the 20 taxable years following the year of the loss, and a net operating loss attributable to a taxable year beginning on or after January 1, 2013, and before January 1, 2019, shall also be a net operating loss carryback to each of the two taxable years preceding the taxable year of loss."]
  -- CA:24352@RTC24352.19591127
  | .readCA_24352 =>
    ["In the absence of an agreement under Section 24351 containing a provision to the contrary, a taxpayer may at any time elect in accordance with regulations prescribed by the Franchise Tax Board to change from the method of depreciation described in Section 24349(b)(2) to the method described in Section 24349(b)(1)."]
  -- CA:61040@RTC61040.20193842
  | .readCA_61040 =>
    ["The provisions of this part are severable. If any provision of this part or its application is held invalid, that invalidity shall not affect other provisions or applications that can be given effect without the invalid provision or application."]
  -- US:1241
  | .readUS_1241 =>
    ["Amounts received by a lessee for the cancellation of a lease, or by a distributor of goods for the cancellation of a distributor’s agreement (if the distributor has a substantial capital investment in the distributorship), shall be considered as amounts received in exchange for such lease or agreement."]
  -- CA:17241@RTC17241.202523135
  | .readCA_17241 =>
    ["Section 213(a) of the Internal Revenue Code, relating to allowance of deduction, is modified by substituting “7.5 percent” for “10 percent” for taxable years beginning before January 1, 2021."]
  -- CA:24343.3@RTC24343.3.2000862122
  | .readCA_24343_3 =>
    ["Any employer contribution to a medical savings account, as defined in Section 220 of the Internal Revenue Code, relating to medical savings accounts, if otherwise deductible under this part, shall be allowed only for the taxable year in which paid."]
  -- CA:6480.3@RTC6480.3.20014295
  | .readCA_6480_3 =>
    ["The supplier or wholesaler shall file his or her prepayment form together with a remittance of the prepayment amounts, if any, required to be collected pursuant to Section 6480.1 payable to the State Board of Equalization, on or before the last day of the month following the monthly period to which the prepayment form or each prepayment relates."]
  -- CA:6592.5@RTC6592.5.199311096
  | .readCA_6592_5 =>
    ["Any person who is granted relief from the penalty imposed by Section 6476 or 6477 shall pay, in addition to any prepayment, interest at the “modified adjusted rate per month, or fraction thereof” established pursuant to subdivision (b) of Section 6591.5, from the date on which the prepayment would have been due until the date of payment."]
  -- CA:25101.15@RTC25101.15.19803901
  | .readCA_25101_15 =>
    ["If the income of two or more taxpayers is derived solely from sources within this state and their business activities are such that if conducted within and without this state a combined report would be required to determine their business income derived from sources within this state, then such taxpayers shall be allowed to determine their business income in accordance with Section 25101."]
  -- CA:25101.1@RTC25101.1.19572097
  | .readCA_25101_1 =>
    ["The amendments made at the 1957 Regular Session of the Legislature to Section 25101 of the Revenue and Taxation Code shall be applicable only with respect to income years beginning after December 31, 1956. The determination as to whether income derived from or attributable to transportation by sea or air is allocable to or taxable by California for any income year beginning before January 1, 1957, shall be made as if Section 25101 had not been amended at the 1957 Regular Session of the Legislature and without inferences drawn from the fact that such amendments were not expressly made applicable with respect to income years beginning before January 1, 1957."]
  -- CA:25121@RTC25121.19662
  | .readCA_25121 =>
    ["Any taxpayer having income from business activity which is taxable both within and without this state shall allocate and apportion its net income as provided in this act."]
  -- CA:25122@RTC25122.19662
  | .readCA_25122 =>
    ["For purposes of allocation and apportionment of income under this act, a taxpayer is taxable in another state if (a) in that state it is subject to a net income tax, a franchise tax measured by net income, a franchise tax for the privilege of doing business, or a corporate stock tax, or (b) that state has jurisdiction to subject the taxpayer to a net income tax regardless of whether, in fact, the state does or does not."]
  -- CA:25123@RTC25123.19662
  | .readCA_25123 =>
    ["Rents and royalties from real or tangible personal property, capital gains, interest, dividends, or patent or copyright royalties, to the extent that they constitute nonbusiness income, shall be allocated as provided in Sections 25124 through 25127 of this act."]
  -- CA:25128.7@RTC25128.7.20126
  | .readCA_25128_7 =>
    ["Notwithstanding Section 38006, for taxable years beginning on or after January 1, 2013, all business income of an apportioning trade or business, other than an apportioning trade or business described in subdivision (b) of Section 25128, shall be apportioned to this state by multiplying the business income by the sales factor."]
  -- CA:25132@RTC25132.2000862224
  | .readCA_25132 =>
    ["The payroll factor is a fraction, the numerator of which is the total amount paid in this state during the taxable year by the taxpayer for compensation, and the denominator of which is the total compensation paid everywhere during the taxable year."]
  -- CA:25134@RTC25134.2000862225
  | .readCA_25134 =>
    ["The sales factor is a fraction, the numerator of which is the total sales of the taxpayer in this state during the taxable year, and the denominator of which is the total sales of the taxpayer everywhere during the taxable year."]
  -- CA:17141@RTC17141.1983498140
  | .readCA_17141 =>
    ["Gross income does not include income derived from an obligation of a Community Energy Authority established under the provisions of Part 3 (commencing with Section 52000) of Division 1 of Title 5 of the Government Code."]
  -- CA:17143@RTC17143.199998725
  | .readCA_17143 =>
    ["Sections 103 and 141 to 150, inclusive, of the Internal Revenue Code, relating to interest on governmental obligations, shall not apply."]
  -- CA:24325@RTC24325.199269820
  | .readCA_24325 =>
    ["Section 118 of the Internal Revenue Code, relating to contributions to the capital of a corporation, shall apply to contributions made on or after January 1, 1992."]
  -- CA:24426@RTC24426.1955938
  | .readCA_24426 =>
    ["Amounts paid or accrued for such taxes and carrying charges as, under regulations prescribed by the Franchise Tax Board, are chargeable to capital account with respect to property, if the taxpayer elects, in accordance with such regulations, to treat such taxes or charges as so chargeable."]
  -- CA:24430@RTC24430.2025231101
  | .readCA_24430 =>
    ["The amendments made by Section 13304 of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) to Section 274 of the Internal Revenue Code, relating to limitation on deduction by employers of expenses for fringe benefits, shall not apply."]
  -- US:266
  | .readUS_266 =>
    ["No deduction shall be allowed for amounts paid or accrued for such taxes and carrying charges as, under regulations prescribed by the Secretary, are chargeable to capital account with respect to property, if the taxpayer elects, in accordance with such regulations, to treat such taxes or charges as so chargeable."]
  -- CA:4105.1@RTC4105.1.19711177
  | .readCA_4105_1 =>
    ["The tax collector shall prepare an estimate of the amount necessary to redeem."]
  -- CA:4105@RTC4105.198883022
  | .readCA_4105 =>
    ["The tax collector shall be the redemption officer of the county. Application to redeem shall be made to the tax collector."]
  -- CA:4110@RTC4110.198531646
  | .readCA_4110 =>
    ["The tax collector shall prepare and set up a convenient and appropriate index record, or other workable system of tax-defaulted property. The record shall be kept regularly posted to reflect the immediate status of all items remaining unpaid on the delinquent rolls or abstract lists."]
  -- CA:4158@RTC4158.19681293
  | .readCA_4158 =>
    ["Where delinquent taxes are being paid in installments, and a parcel is separately redeemed under this chapter, there shall be credited on the amount necessary to redeem the parcel an amount which bears the same proportion to the total amount which has been paid in installments on the whole parcel as the redemption amount less the redemption fee on the parcel bears to the redemption amount less the redemption fee on the whole parcel."]
  -- CA:4222@RTC4222.198883023
  | .readCA_4222 =>
    ["If all payments are not made on or before the dates prescribed, the property may become subject to a power of sale pursuant to Section 3691 in the same manner as if no election to pay delinquent taxes in installments had been made. In the event that the default occurs at the time the second or subsequent installment is due and the assessee or agent of the assessee can, by substantial evidence, convince the tax collector that the payment was not made through any fault of the assessee, the tax collector may reinstate the account upon receipt of a payment in an amount reflecting the installment due plus interest under Section 4221 to the date of reinstatement, provided the payment is physically received by the tax collector prior to the time the property becomes subject to the tax collector’s power to sell or prior to June 30 of the current fiscal year, whichever occurs earlier."]
  -- CA:4223@RTC4223.198531658
  | .readCA_4223 =>
    ["Payments under this article are not a redemption or partial redemption."]
  -- CA:102@RTC102.1939154
  | .readCA_102 =>
    ["Nothing in this division shall be construed to permit double taxation."]
  -- CA:108@RTC108.1974311
  | .readCA_108 =>
    ["“State-assessed property” means all property required to be assessed by the board under Section 19 of Article XIII of the Constitution and which is subject to local taxation."]
  -- CA:128@RTC128.1939154
  | .readCA_128 =>
    ["“Assessor” means the assessing officer of a county, by whatever title he may be known."]
  -- CA:169@RTC169.19933871
  | .readCA_169 =>
    ["The board shall encourage uniform statewide appraisal and assessment practices."]
  -- CA:194.8@RTC194.8.1988150714
  | .readCA_194_8 =>
    ["The allocation of funds to, and the repayment of funds by, counties made pursuant to this chapter shall be subject to review and audit by the Controller."]
  -- CA:194.9@RTC194.9.1988150714
  | .readCA_194_9 =>
    ["Each eligible county may adopt an ordinance to permit the deferral of unpaid nondelinquent current fiscal year supplemental roll taxes on eligible property reassessed pursuant to Chapter 3.5 (commencing with Section 75) of Part 0. 5 if the owner files with the assessor a claim for deferral on or before the next property tax installment payment date. Taxes deferred pursuant to this section shall be due on the last day of the month following the month in which the corrected bill is mailed or the delinquent date of the next installment of the original bill, whichever is later."]
  -- CA:195@RTC195.1988150714
  | .readCA_195 =>
    ["The Department of Finance shall establish guidelines in carrying out this chapter. These guidelines shall include a procedure for the review of claims submitted by an eligible county to the Department of Finance."]
  -- CA:219@RTC219.19804118
  | .readCA_219 =>
    ["For the 1980–81 fiscal year and fiscal years thereafter, business inventories are exempt from taxation and the assessor shall not assess business inventories."]
  -- CA:252.1@RTC252.1.19741107
  | .readCA_252_1 =>
    ["Among other facts, the veterans’ exemption affidavit shall contain a statement, showing the claimant’s residence. When the affidavit is filed in a county other than the county of the claimant’s residence, it shall be filed in duplicate and the assessor shall transmit the duplicate copy to the assessor of the county of residence."]
  -- CA:254.2@RTC254.2.1947666
  | .readCA_254_2 =>
    ["All property owned by the United States or any agency thereof and used exclusively for migratory water fowl refuges, or used for the promotion or protection of migratory water fowl or for migratory water fowl public shooting grounds is exempt from taxation. No affidavit need be filed for this exemption."]
  -- CA:254@RTC254.200277515
  | .readCA_254 =>
    ["Any person claiming the church, cemetery, college, exhibition, welfare, veterans’ organization, free public libraries, free museums, aircraft of historical significance, tribal housing, or public schools property tax exemption and anyone claiming the classification of a vessel as a documented vessel eligible for assessment under Section 227, shall submit to the assessor annually an affidavit, giving any information required by the board."]
  -- CA:259.11@RTC259.11.198812717
  | .readCA_259_11 =>
    ["The affidavit for the aircraft of historical significance exemption shall show that both the property and the owner meet all the requirements entitling the property to the exemption."]
  -- CA:259.5@RTC259.5.200347112.3
  | .readCA_259_5 =>
    ["The claim for the welfare exemption shall show that the property use requirements entitling the property to the exemption are met, and that the claimant has a valid organizational clearance certificate issued pursuant to Section 254.6."]
  -- CA:259.7@RTC259.7.200347112.4
  | .readCA_259_7 =>
    ["The claim for the veterans’ organization exemption shall show that the property use requirements entitling the property to the exemption are met, and that the claimant has a valid organizational clearance certificate issued pursuant to Section 254.6."]
  -- CA:259.8@RTC259.8.1974186
  | .readCA_259_8 =>
    ["The affidavit for the free public libraries exemption shall indicate the extent to which the property is open to the public, whether or not any admission or user charge is made for the use of library books, periodicals or facilities and the extent (if any) to which sales or business activites are conducted on the premises."]
  -- CA:259.9@RTC259.9.1974186
  | .readCA_259_9 =>
    ["The affidavit for the free museums exemption shall indicate whether or not any admission or user charge is made to those viewing the museum contents and the extent (if any) to which sales or business activities are conducted on the premises."]
  -- CA:259@RTC259.1939154
  | .readCA_259 =>
    ["The affidavit for the exhibition exemption shall state the facts showing that the property comes within all the descriptions entitling it to the exemption."]
  -- CA:275.5@RTC275.5.19986953
  | .readCA_275_5 =>
    ["If a person claiming classification of a vessel as a documented vessel eligible for assessment under Section 227 fails to file the affidavit required by Section 254 by 5 p.m. on February 15 of the calendar year in which the fiscal year begins, but files that affidavit on or before the following August 1, the assessment shall be reduced in a sum equal to 80 percent of the reduction that would have been allowed had the affidavit been timely filed."]
  -- CA:276.5@RTC276.5.20036046
  | .readCA_276_5 =>
    ["If a person claiming the exemption of an aircraft of historical significance under Section 220.5 fails to file the affidavit required by that section by 5 p.m. on February 15 of the fiscal year for which the exemption is claimed, but files that affidavit on or before the following August 1, the assessment shall be reduced by an amount equal to 80 percent of the reduction that would have been allowed had the affidavit been timely filed."]
  -- CA:280@RTC280.19743ll
  | .readCA_280 =>
    ["Commencing on or after July 1, an audit of the exemptions granted pursuant to subdivision (o), (p), (q) or (r) of Section 3, Article XIII of the Constitution shall be conducted by the auditor. The audit shall cover such exemptions claimed for the current tax year as well as any prior tax years in respect to which escaped assessments would be timely pursuant to Section 532."]
  -- CA:281@RTC281.1967148
  | .readCA_281 =>
    ["The auditor shall determine the procedures and the extent of auditing required."]
  -- CA:282.5@RTC282.5.19681035
  | .readCA_282_5 =>
    ["If a taxpayer refuses to comply with a written demand made pursuant to Section 282, the exemption shall be disallowed and, if an exemption has previously been allowed, an assessment pursuant to Section 531.1 shall be made."]
  -- CA:283@RTC283.19761079
  | .readCA_283 =>
    ["Should the audit prescribed by this article indicate that a claim of exemption pursuant to subdivision (o), (p), (q) or (r) of Section 3, Article XIII of the Constitution has been improperly denied, the assessor shall be notified. Upon receipt of such notice the assessor shall make a redetermination and if he finds the claimant eligible he shall notify the claimant in the manner provided in Section 1605 of such erroneous determination, effect an amendment of the assessment roll, and if the claimant has already paid the tax he shall have 30 days from receipt of such notice in which to file claim pursuant to Article 1 (commencing with Section 5096), Chapter 5, Part 9 of this division. The notice shall advise the time in which claim may be filed."]
  -- CA:284@RTC284.1967148
  | .readCA_284 =>
    ["Should the audit prescribed by this article indicate that a veteran’s exemption has been incorrectly allowed, the assessor shall be notified."]
  -- CA:286@RTC286.1967148
  | .readCA_286 =>
    ["As used in this article “auditor” means the auditor, auditor-controller, or director of finance of a county."]
  -- CA:255.3@RTC255.3.19979414
  | .readCA_255_3 =>
    ["For the 1998–99 fiscal year and each fiscal year thereafter, the assessor shall on or before January 15 mail a claim form for the homeowners’ exemption to a person acquiring title to, and recording his or her ownership of an eligible dwelling after the immediately preceding lien date and before the lien date of the calendar year of the claim. The failure of a person to receive a claim form shall not, however, excuse the person from timely filing of the required affidavit."]
  -- CA:255.6@RTC255.6.197411077
  | .readCA_255_6 =>
    ["The assessor shall verify the eligibility of each claimant who is receiving a homeowners’ exemption to continue to receive such an exemption in accordance with rules issued by the board to provide for a periodic audit and for the establishment of a control system for the homeowners’ exemption claims."]
  -- CA:255.7@RTC255.7.197460
  | .readCA_255_7 =>
    ["Whenever a change of ownership is recorded in the county recorder’s office, the county recorder shall provide the assessor with a copy of the transfer of ownership document as soon as possible."]
  -- CA:5140@RTC5140.200734010
  | .readCA_5140 =>
    ["The person who paid the tax, his or her guardian or conservator, the executor of his or her will, or the administrator of his or her estate may bring an action only in the superior court, but not in the small claims division of the superior court, against a county or a city to recover a tax which the board of supervisors of the county or the city council of the city has refused to refund on a claim filed pursuant to Article 1 (commencing with Section 5096) of this chapter. No other person may bring such an action; but if another should do so, judgment shall not be rendered for the plaintiff."]
  -- CA:24691@RTC24691.19881178
  | .readCA_24691 =>
    ["Section 465 of the Internal Revenue Code, relating to limitations of deductions to the amount at risk, shall apply."]
  -- CA:24401@RTC24401.1984193130
  | .readCA_24401 =>
    ["In addition to the deductions provided in Article 1 (commencing with Section 24341), there shall be allowed as deductions in computing taxable income the items specified in this article."]
  -- CA:24403@RTC24403.1955938
  | .readCA_24403 =>
    ["In the case of a building and loan association, organized and operating wholly or partly on a mutual plan, or a federal savings and loan association, organized and operating wholly or partly on a mutual plan, the return paid or credited on or apportioned to their withdrawable shares."]
  -- US:6674
  | .readUS_6674 =>
    ["In addition to the criminal penalty provided by section 7204, any person required under the provisions of section 6051 or 6053(b) to furnish a statement to an employee who willfully furnishes a false or fraudulent statement, or who willfully fails to furnish a statement in the manner, at the time, and showing the information required under section 6051 or 6053(b), or regulations prescribed thereunder, shall for each such failure be subject to a penalty under this subchapter of $50, which shall be assessed and collected in the same manner as the tax on employers imposed by section 3111."]
  -- US:7204
  | .readUS_7204 =>
    ["In lieu of any other penalty provided by law (except the penalty provided by section 6674) any person required under the provisions of section 6051 to furnish a statement who willfully furnishes a false or fraudulent statement or who willfully fails to furnish a statement in the manner, at the time, and showing the information required under section 6051, or regulations prescribed thereunder, shall, for each such offense, upon conviction thereof, be fined not more than $1,000, or imprisoned not more than 1 year, or both."]
  -- CA:17506@RTC17506.1994124323
  | .readCA_17506 =>
    ["The provisions of Section 403 of the Internal Revenue Code, relating to taxation of employee annuities, shall be modified to provide that the basis of any person in an employee annuity shall include the amount of any contributions made prior to January 1, 1987, which were not allowed as a deduction under former Sections 17503 and 17513 of the Revenue and Taxation Code (including predecessor Section 17524 repealed by Chapter 488 of the Statutes of 1983) relating to special limitations for self-employed individuals."]
  -- CA:17508@RTC17508.19933112
  | .readCA_17508 =>
    ["The provisions of Section 408(o) of the Internal Revenue Code, relating to definitions and rules relating to nondeductible contributions to individual retirement plans, shall be applicable and the information required to be reported shall be reported on the return filed pursuant to Chapter 2 (commencing with Section 18501) of Part 10.2 at the time and in the manner as specified in that section."]
  -- CA:6073.1@RTC6073.1.198811388
  | .readCA_6073_1 =>
    ["An operator of a swap meet or flea market, as defined in Section 6073, or special event, who verifies that a seller has a valid seller’s permit, or who obtains from the seller a certificate that the seller is not offering for sale any item that is taxable under this part and who completes the form requirements of Section 21663 of the Business and Professions Code, shall be deemed to have complied with the requirements of Section 6073. No additional forms will be required by the State Board of Equalization."]
  -- CA:6158@RTC6158.20107257
  | .readCA_6158 =>
    ["After compliance by the seller with Section 6156 and by the seller and the board with Section 6067, the board shall grant and issue a permit or permits to each applicant pursuant to Section 6067, except that the board shall grant and issue a single permit to the State Department of Social Services without regard to its multiple places of business."]
  -- CA:6168@RTC6168.20107257
  | .readCA_6168 =>
    ["Notwithstanding Section 7101, all revenues, less refunds, derived from the taxes extended by this article shall be deposited in the State Treasury to the credit of the Personal Care IHSS Quality Assurance Revenue Fund, which is hereby created. Notwithstanding Section 13340 of the Government Code, the money in the fund is continuously appropriated, without regard to fiscal years, to the State Department of Social Services for disbursement in the manner, and for the purposes, set forth in Section 12306.6 of the Welfare and Institutions Code. All interest or other increment resulting from investment or deposit of moneys in the fund shall be deposited in the fund, notwithstanding Section 16305.7 of the Government Code."]
  -- CA:17056@RTC17056.198348815
  | .readCA_17056 =>
    ["For the purposes of this part, the term “dependents” has the same meaning as that term is defined by Section 152 of the Internal Revenue Code."]
end TaxLaw.SectionDecisionsEnactLegacyFromCA_16733Law
