import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.SectionDecisionsEnactProceedingsLaw
open Lean

inductive Code where
  | readCA_19542
  | readCA_19708
  | readCA_19709
  | readCA_19710
  | readCA_19711
  | readCA_19714
  | readUS_7202
  | readUS_7207
  | readUS_7209
  | readUS_7210
  | readUS_7231
  | readUS_7232
  | readUS_7270
  | readUS_7273
  | readUS_7302
  | readUS_7401
  | readUS_7424
  | readUS_7441
  | readUS_7446
  | readUS_7452
  | readUS_7455
  | readUS_7464
  | readUS_7473
  | readCA_6351
  | readCA_6363_9
  | readCA_11201
  | readCA_11251
  | readCA_11293
  | readCA_11401
  | readCA_11404
  | readCA_11405
  | readCA_11406
  | readCA_11701
  | readCA_18007
  | readCA_18008
  | readCA_18009
  | readCA_17131_10
  | readCA_17131_11
  | readCA_17158_4
  | readCA_17135
  | readCA_6291
  | readCA_205_1
  | readCA_17015
  | readCA_46001
  | readCA_46002
  | readCA_46003
  | readCA_46006
  | readCA_46009
  | readCA_46051
  | readCA_46052
  | readCA_47015
  | readCA_47060
  | readCA_50101
  | readCA_50102
  | readCA_50103
  | readCA_50106
  | readCA_50107
  | readCA_50152
  | readCA_50157
  | readCA_432
  | readCA_34017
  | readCA_34019_5
  | readCA_34020
  | readUS_6021
  | readUS_6036
  | readCA_4801
  | readCA_4802
  | readCA_4834
  | readCA_4912
  | readCA_4915
  | readCA_4916
  | readCA_4921
  | readCA_4924
  | readCA_4925
  | readCA_5088
  | readCA_17139_5
  | readCA_4501
  | readCA_4526
  | readCA_4653_4
  | readCA_4653_6
  | readCA_4655_2
  | readCA_4656_2
  | readCA_4656_3
  | readCA_4658_2
  | readCA_4673
  | readCA_4707
  | readCA_4713
  | readCA_6051_3
  | readCA_6092_1
  | readCA_6095
  | readCA_6201_3
  | readCA_6202_5
  | readCA_6245
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .readCA_19542 => "19542"
  | .readCA_19708 => "19708"
  | .readCA_19709 => "19709"
  | .readCA_19710 => "19710"
  | .readCA_19711 => "19711"
  | .readCA_19714 => "19714"
  | .readUS_7202 => "US:7202"
  | .readUS_7207 => "US:7207"
  | .readUS_7209 => "US:7209"
  | .readUS_7210 => "US:7210"
  | .readUS_7231 => "US:7231"
  | .readUS_7232 => "US:7232"
  | .readUS_7270 => "US:7270"
  | .readUS_7273 => "US:7273"
  | .readUS_7302 => "US:7302"
  | .readUS_7401 => "US:7401"
  | .readUS_7424 => "US:7424"
  | .readUS_7441 => "US:7441"
  | .readUS_7446 => "US:7446"
  | .readUS_7452 => "US:7452"
  | .readUS_7455 => "US:7455"
  | .readUS_7464 => "US:7464"
  | .readUS_7473 => "US:7473"
  | .readCA_6351 => "6351"
  | .readCA_6363_9 => "6363.9"
  | .readCA_11201 => "11201"
  | .readCA_11251 => "11251"
  | .readCA_11293 => "11293"
  | .readCA_11401 => "11401"
  | .readCA_11404 => "11404"
  | .readCA_11405 => "11405"
  | .readCA_11406 => "11406"
  | .readCA_11701 => "11701"
  | .readCA_18007 => "18007"
  | .readCA_18008 => "18008"
  | .readCA_18009 => "18009"
  | .readCA_17131_10 => "17131.10"
  | .readCA_17131_11 => "17131.11"
  | .readCA_17158_4 => "17158.4"
  | .readCA_17135 => "17135"
  | .readCA_6291 => "6291"
  | .readCA_205_1 => "205.1"
  | .readCA_17015 => "17015"
  | .readCA_46001 => "46001"
  | .readCA_46002 => "46002"
  | .readCA_46003 => "46003"
  | .readCA_46006 => "46006"
  | .readCA_46009 => "46009"
  | .readCA_46051 => "46051"
  | .readCA_46052 => "46052"
  | .readCA_47015 => "47015"
  | .readCA_47060 => "47060"
  | .readCA_50101 => "50101"
  | .readCA_50102 => "50102"
  | .readCA_50103 => "50103"
  | .readCA_50106 => "50106"
  | .readCA_50107 => "50107"
  | .readCA_50152 => "50152"
  | .readCA_50157 => "50157"
  | .readCA_432 => "432"
  | .readCA_34017 => "34017"
  | .readCA_34019_5 => "34019.5"
  | .readCA_34020 => "34020"
  | .readUS_6021 => "US:6021"
  | .readUS_6036 => "US:6036"
  | .readCA_4801 => "4801"
  | .readCA_4802 => "4802"
  | .readCA_4834 => "4834"
  | .readCA_4912 => "4912"
  | .readCA_4915 => "4915"
  | .readCA_4916 => "4916"
  | .readCA_4921 => "4921"
  | .readCA_4924 => "4924"
  | .readCA_4925 => "4925"
  | .readCA_5088 => "5088"
  | .readCA_17139_5 => "17139.5"
  | .readCA_4501 => "4501"
  | .readCA_4526 => "4526"
  | .readCA_4653_4 => "4653.4"
  | .readCA_4653_6 => "4653.6"
  | .readCA_4655_2 => "4655.2"
  | .readCA_4656_2 => "4656.2"
  | .readCA_4656_3 => "4656.3"
  | .readCA_4658_2 => "4658.2"
  | .readCA_4673 => "4673"
  | .readCA_4707 => "4707"
  | .readCA_4713 => "4713"
  | .readCA_6051_3 => "6051.3"
  | .readCA_6092_1 => "6092.1"
  | .readCA_6095 => "6095"
  | .readCA_6201_3 => "6201.3"
  | .readCA_6202_5 => "6202.5"
  | .readCA_6245 => "6245"

def Code.words : Code → List String
  -- CA:19542@RTC19542.20202302
  | .readCA_19542 =>
    ["Except as otherwise provided in this article and as required to administer Section 19005, it is a misdemeanor for the Franchise Tax Board or any member thereof, or any deputy, agent, clerk, or other officer or employee of the state, including its political subdivisions, or a jury commissioner, or any former officer or employee or other individual, who in the course of their employment or duty has or had access to returns, reports, or documents required to be filed under this part, to disclose or make known in any manner information as to the amount of income or any particulars, including the business affairs of a corporation, set forth or disclosed therein."]
  -- CA:19708@RTC19708.201115573
  | .readCA_19708 =>
    ["Any person required under this part to collect, account for, and pay over any tax or amount required to be withheld who willfully fails to collect or truthfully account for and pay over the tax or amount shall, in addition to other penalties provided by law, be guilty of a felony, and, upon conviction thereof, shall be fined not more than two thousand dollars ($2,000) or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both."]
  -- CA:19709@RTC19709.19933126
  | .readCA_19709 =>
    ["Any person who, with or without intent to evade, fails to withhold, pursuant to Section 18662 or 18666, or pay over any tax withheld, is guilty of a misdemeanor, and, upon conviction be fined an amount not to exceed one thousand dollars ($1,000) or imprisoned for not more than one year, or both, at the discretion of the court."]
  -- CA:19710@RTC19710.19933126
  | .readCA_19710 =>
    ["If a taxpayer fails to file a return within 60 days after the Franchise Tax Board issues a notice and demand for the return, the Franchise Tax Board may petition the court for a writ of mandate to require the taxpayer to file a return. The judgment shall include costs in favor of the prevailing party."]
  -- CA:19711@RTC19711.19933126
  | .readCA_19711 =>
    ["Any individual required to supply information to his or her employer under Section 13040, 13041, or 13042 of the Unemployment Insurance Code, who willfully supplies false or fraudulent information, or who willfully fails to supply information thereunder which would require an increase in the tax to be withheld under Section 13020 of the Unemployment Insurance Code, shall, in addition to any other penalty otherwise provided by law, upon conviction thereof, be fined not more than one thousand dollars ($1,000), or imprisoned not more than one year, or both."]
  -- CA:19714@RTC19714.19933126
  | .readCA_19714 =>
    ["Whenever it appears to the State Board of Equalization or any court of record of this state that proceedings before it under this part have been instituted or maintained by the taxpayer primarily for delay or that the taxpayer’s position in the proceedings is frivolous or groundless, or that the taxpayer unreasonably failed to pursue available administrative remedies, a penalty in an amount not in excess of five thousand dollars ($5,000) shall be imposed. Any penalty so imposed shall be paid upon notice and demand from the Franchise Tax Board and shall be collected as a tax."]
  -- US:7202
  | .readUS_7202 =>
    ["Any person required under this title to collect, account for, and pay over any tax imposed by this title who willfully fails to collect or truthfully account for and pay over such tax shall, in addition to other penalties provided by law, be guilty of a felony and, upon conviction thereof, shall be fined not more than $10,000, or imprisoned not more than 5 years, or both, together with the costs of prosecution."]
  -- US:7207
  | .readUS_7207 =>
    ["Any person who willfully delivers or discloses to the Secretary any list, return, account, statement, or other document, known by him to be fraudulent or to be false as to any material matter, shall be fined not more than $10,000 ($50,000 in the case of a corporation), or imprisoned not more than 1 year, or both. Any person required pursuant to section 6047(b), section 6104(d), or subsection (i) or (j) of section 527 to furnish any information to the Secretary or any other person who willfully furnishes to the Secretary or such other person any information known by him to be fraudulent or to be false as to any material matter shall be fined not more than $10,000 ($50,000 in the case of a corporation), or imprisoned not more than 1 year, or both."]
  -- US:7209
  | .readUS_7209 =>
    ["Any person who buys, sells, offers for sale, uses, transfers, takes or gives in exchange, or pledges or gives in pledge, except as authorized in this title or in regulations made pursuant thereto, any stamp, coupon, ticket, book, or other device prescribed by the Secretary under this title for the collection or payment of any tax imposed by this title, shall, upon conviction thereof, be fined not more than $1,000, or imprisoned not more than 6 months, or both."]
  -- US:7210
  | .readUS_7210 =>
    ["Any person who, being duly summoned to appear to testify, or to appear and produce books, accounts, records, memoranda, or other papers, as required under sections 6420(e)(2), 6421(g)(2), 6427(j)(2), 7602, 7603, and 7604(b), neglects to appear or to produce such books, accounts, records, memoranda, or other papers, shall, upon conviction thereof, be fined not more than $1,000, or imprisoned not more than 1 year, or both, together with costs of prosecution."]
  -- US:7231
  | .readUS_7231 =>
    ["Any person required by section 7001 (relating to collection of certain foreign items) to obtain a license who knowingly undertakes to collect the payments described in section 7001 without having obtained a license therefor, or without complying with regulations prescribed under section 7001, shall be guilty of a misdemeanor and, upon conviction thereof, shall be fined not more than $5,000, or imprisoned not more than 1 year, or both."]
  -- US:7232
  | .readUS_7232 =>
    ["Every person who fails to register or reregister as required by section 4101, or who in connection with any purchase of any taxable fuel (as defined in section 4083) or aviation fuel falsely represents himself to be registered as provided by section 4101, or who willfully makes any false statement in an application for registration or reregistration under section 4101, shall, upon conviction thereof, be fined not more than $10,000, or imprisoned not more than 5 years, or both, together with the costs of prosecution."]
  -- US:7270
  | .readUS_7270 =>
    ["Any person who fails to comply with the requirements of section 4374 (relating to liability for tax on policies issued by foreign insurers), with intent to evade the tax shall, in addition to other penalties provided therefor, pay a fine of double the amount of the tax."]
  -- US:7273
  | .readUS_7273 =>
    ["Any person who shall fail to place and keep stamps denoting the payment of the special tax as provided in section 6806 shall be liable to a penalty (not less than $10) equal to the special tax for which his business rendered him liable, unless such failure is shown to be due to reasonable cause. If such failure to comply with section 6806 is through willful neglect or refusal, then the penalty shall be double the amount above prescribed."]
  -- US:7302
  | .readUS_7302 =>
    ["It shall be unlawful to have or possess any property intended for use in violating the provisions of the internal revenue laws, or regulations prescribed under such laws, or which has been so used, and no property rights shall exist in any such property. A search warrant may issue as provided in chapter 205 of title 18 of the United States Code and the Federal Rules of Criminal Procedure for the seizure of such property. Nothing in this section shall in any manner limit or affect any criminal or forfeiture provision of the internal revenue laws, or of any other law. The seizure and forfeiture of any property under the provisions of this section and the disposition of such property subsequent to seizure and forfeiture, or the disposition of the proceeds from the sale of such property, shall be in accordance with existing laws or those hereafter in existence relating to seizures, forfeitures, and disposition of property or proceeds, for violation of the internal revenue laws."]
  -- US:7401
  | .readUS_7401 =>
    ["No civil action for the collection or recovery of taxes, or of any fine, penalty, or forfeiture, shall be commenced unless the Secretary authorizes or sanctions the proceedings and the Attorney General or his delegate directs that the action be commenced."]
  -- US:7424
  | .readUS_7424 =>
    ["If the United States is not a party to a civil action or suit, the United States may intervene in such action or suit to assert any lien arising under this title on the property which is the subject of such action or suit. The provisions of section 2410 of title 28 of the United States Code (except subsection (b)) and of section 1444 of title 28 of the United States Code shall apply in any case in which the United States intervenes as if the United States had originally been named a defendant in such action or suit. In any case in which the application of the United States to intervene is denied, the adjudication in such civil action or suit shall have no effect upon such lien."]
  -- US:7441
  | .readUS_7441 =>
    ["There is hereby established, under article I of the Constitution of the United States, a court of record to be known as the United States Tax Court. The members of the Tax Court shall be the chief judge and the judges of the Tax Court. The Tax Court is not an agency of, and shall be independent of, the executive branch of the Government."]
  -- US:7446
  | .readUS_7446 =>
    ["The times and places of the sessions of the Tax Court and of its divisions shall be prescribed by the chief judge with a view to securing reasonable opportunity to taxpayers to appear before the Tax Court or any of its divisions, with as little inconvenience and expense to taxpayers as is practicable."]
  -- US:7452
  | .readUS_7452 =>
    ["The Secretary shall be represented by the Chief Counsel for the Internal Revenue Service or his delegate in the same manner before the Tax Court as he has heretofore been represented in proceedings before such Court. The taxpayer shall continue to be represented in accordance with the rules of practice prescribed by the Court. No qualified person shall be denied admission to practice before the Tax Court because of his failure to be a member of any profession or calling."]
  -- US:7455
  | .readUS_7455 =>
    ["The mailing by certified mail or registered mail of any pleading, decision, order, notice, or process in respect of proceedings before the Tax Court shall be held sufficient service of such pleading, decision, order, notice, or process."]
  -- US:7464
  | .readUS_7464 =>
    ["The trustee of the debtor’s estate in any case under title 11 of the United States Code may intervene, on behalf of the debtor’s estate, in any proceeding before the Tax Court to which the debtor is a party."]
  -- US:7473
  | .readUS_7473 =>
    ["Except as provided in sections 7470A and 7475, all fees received by the Tax Court pursuant to this title shall be deposited into a special fund of the Treasury to be available to offset funds appropriated for the operation and maintenance of the Tax Court."]
  -- CA:6351@RTC6351.194136
  | .readCA_6351 =>
    ["“Exempted from the taxes imposed by this part,” as used in this article, means, in case of the sales tax, exempted from the computation of the amount of tax imposed."]
  -- CA:6363.9@RTC6363.9.2021822
  | .readCA_6363_9 =>
    ["On and after January 1, 2020, there are exempted from the taxes imposed by this part the gross receipts from the sale in this state of, and the storage, use, or other consumption in this state of, diapers designed, manufactured, processed, fabricated, or packaged for use by infants, toddlers, and children."]
  -- CA:11201@RTC11201.19781209
  | .readCA_11201 =>
    ["This part is known and may be cited as the “Private Railroad Car Tax Law.”"]
  -- CA:11251@RTC11251.19952203
  | .readCA_11251 =>
    ["Private railroad cars operated upon railroads into, out of, or through this state shall be assessed and taxed by the board as prescribed in this part."]
  -- CA:11293@RTC11293.19952207
  | .readCA_11293 =>
    ["In making an assessment, the board shall determine the average number of each class of private railroad cars physically present in the state in the calendar year immediately preceding the fiscal year in which the tax is imposed upon the basis of car days. The board shall multiply the average number so determined by the value of a car of that class as determined under Section 11292 and use the product for the assessment of the cars."]
  -- CA:11401@RTC11401.19781209
  | .readCA_11401 =>
    ["On or before October 1, the board shall levy upon private railroad cars assessed under this part, for each year, a tax computed at the next preceding year’s average rate of general property taxation in the state and shall enter the tax upon a record maintained by the board for that purpose."]
  -- CA:11404@RTC11404.1953976
  | .readCA_11404 =>
    ["On or before October 15th in each year the board shall cause to be mailed to each person against whom a tax is levied a notice stating the amount of the assessment, the rate and amount of tax, and a demand that the tax be paid to the board not later than December 10th following."]
  -- CA:11405@RTC11405.1996108739
  | .readCA_11405 =>
    ["If the tax is not paid on or before December 10th following the levy of the tax, a penalty of 10 percent of the amount of the tax shall be added thereto plus interest on the amount of the tax at the adjusted annual rate established pursuant to Section 19521 from December 10th until the date of payment."]
  -- CA:11406@RTC11406.194141
  | .readCA_11406 =>
    ["Failure to pay the tax is not excused nor is any assessment or levy invalidated because of the failure of the board to send the notice prescribed by Section 11404, the sending of an erroneous notice, or the failure of the person whose property is assessed to receive the notice."]
  -- CA:11701@RTC11701.194141
  | .readCA_11701 =>
    ["All money received by the board under this part shall be transmitted to the State Treasurer and shall be deposited in the State Treasury to the credit of the General Fund."]
  -- CA:18007@RTC18007.1959321
  | .readCA_18007 =>
    ["If any taxes paid to another state for which a taxpayer has been allowed a credit under this chapter are at any time credited or refunded to the taxpayer, the taxpayer shall immediately report that fact to the Franchise Tax Board."]
  -- CA:18008@RTC18008.1957215
  | .readCA_18008 =>
    ["A tax equal to the credit allowed for the taxes credited or refunded by the other state is due and payable from the taxpayer upon notice and demand from the Franchise Tax Board."]
  -- CA:18009@RTC18009.19933116
  | .readCA_18009 =>
    ["Interest shall be assessed, collected and paid in the same manner as the tax at the adjusted annual rate established pursuant to Section 19521 from the date the credit was allowed under this part to the date of payment."]
  -- CA:17131.10@RTC17131.10.2011181
  | .readCA_17131_10 =>
    ["Notwithstanding any other law, for purposes of this part, the natural gas transmission line explosion on September 9, 2010, in San Bruno, California, shall be treated as a qualified disaster within the meaning of Section 139 of the Internal Revenue Code. This section shall apply to payments made on or after September 9, 2010."]
  -- CA:17131.11@RTC17131.11.202523118
  | .readCA_17131_11 =>
    ["Section 4 of the Federal Disaster Tax Relief Act of 2023 (Public Law 118-148), relating to East Palestine disaster relief payments, shall not apply."]
  -- CA:17158.4@RTC17158.4.202523125
  | .readCA_17158_4 =>
    ["Section 343 of the Protecting Americans from Tax Hikes Act of 2015 (Public Law 114-113), relating to exclusion from gross income of certain coal power grants to non-corporate taxpayers, shall not apply."]
  -- CA:17135@RTC17135.1987113856
  | .readCA_17135 =>
    ["The use of an automobile by a special agent of federal or state taxing agencies shall be treated in the manner provided for by Section 1567 of Public Law 99-514."]
  -- CA:6291@RTC6291.20008616.2
  | .readCA_6291 =>
    ["Notwithstanding Section 6451, the use taxes imposed by this part with respect to the storage, use or other consumption in this state of a mobilehome or commercial coach required to be registered annually under the Health and Safety Code, or of a vehicle required to be registered under the Vehicle Code, or of a vehicle subject to identification under Division 16.5 (commencing with Section 38000) of the Vehicle Code, or a vehicle that qualifies under the permanent trailer identification plate program pursuant to subdivision (a) of Section 5014.1 of the Vehicle Code, or of a vessel or an aircraft as defined in this chapter are due and payable by the purchaser at the time the storage, use, or other consumption of the property first becomes taxable. Delinquency penalties and interest with respect to use tax for mobilehomes or commercial coaches registered annually with the Department of Housing and Community Development or for vehicles registered with the Department of Motor Vehicles shall be as provided in Section 6292. Delinquency penalties and interest with respect to use tax for vehicles subject to identification under Division 16.5 (commencing with Section 38000) of the Vehicle Code or a vehicle that qualifies under the permanent trailer identification plate program pursuant to subdivision (a) of Section 5014.1 of the Vehicle Code shall be as provided in Section 6293. Delinquency penalties and interest with respect to use tax for vessels and aircraft shall be imposed as if the due date of the tax were fixed by Section 6451."]
  -- CA:205.1@RTC205.1.19791161
  | .readCA_205_1 =>
    ["Section 205 of this code fulfills the intent of subdivisions (o), (p), (q), and (r) of Section 3 of Article XIII of the Constitution. To further carry out the intent of subdivisions (o), (p), (q), and (r) of Section 3 of Article XIII of the Constitution, if the assessment ratio is increased from 25 percent to 100 percent the amount of assessed value subject to the exemption shall be increased from one thousand dollars ($1,000) to four thousand dollars ($4,000) in order to maintain the same proportionate value of the exemption. Whenever assessed value is used to determine eligibility for such exemption based on the limitations on the value of property owned, 25 percent of the assessed value shall be used when the assessment ratio is increased to 100 percent to maintain the same proportionate values of such property and such limitations."]
  -- CA:17015@RTC17015.1955939
  | .readCA_17015 =>
    ["“Nonresident” means every individual other than a resident."]
  -- CA:46001@RTC46001.19913006
  | .readCA_46001 =>
    ["This part shall be known and may be cited as the Oil Spill Response, Prevention, and Administration Fees Law."]
  -- CA:46002@RTC46002.201435158
  | .readCA_46002 =>
    ["The collection and administration of the fees referred to in Sections 46051 and 46052 shall be governed by the definitions contained in Chapter 7.4 (commencing with Section 8670.1) of Division 1 of Title 2 of the Government Code and this part."]
  -- CA:46003@RTC46003.19913006
  | .readCA_46003 =>
    ["Except where the context otherwise requires, the definitions contained in this chapter govern the construction of this part."]
  -- CA:46006@RTC46006.201435159
  | .readCA_46006 =>
    ["“Administrator” means the person appointed by the Governor pursuant to Section 8670.4 of the Government Code to implement the Lempert-Keene-Seastrand Oil Spill Prevention and Response Act (Chapter 7.4 (commencing with Section 8670.1) of Division 1 of Title 2 of the Government Code)."]
  -- CA:46009@RTC46009.202449995
  | .readCA_46009 =>
    ["“Board” or “department” means the California Department of Tax and Fee Administration."]
  -- CA:46051@RTC46051.19913006
  | .readCA_46051 =>
    ["The fee imposed pursuant to Section 8670.40 of the Government Code shall be administered and collected by the board in accordance with this part."]
  -- CA:46052@RTC46052.19913006
  | .readCA_46052 =>
    ["The fee imposed pursuant to Section 8670.48 of the Government Code shall be administered and collected by the board in accordance with this part."]
  -- CA:47015@RTC47015.2022636
  | .readCA_47015 =>
    ["For purposes of this part, the lithium and lithium compounds extracted shall be converted to lithium carbonate equivalent by multiplying the tonnage of lithium and lithium compounds by the appropriate conversion factor, as follows:Lithium or lithium compound: Conversion factor: Lithium (Li) 5.323 Lithium oxide (Li2O) 2.473 Lithium chloride (LiCl) 0.871 Lithium bromide (LiBr) 0.425 Lithium hydroxide monohydrate (LiOH.H2O) 0.880 Butyllithium (C4HgLi) 0.576 Lithium carbonate (Li2CO3) 1.000"]
  -- CA:47060@RTC47060.2022636
  | .readCA_47060 =>
    ["The department shall administer and collect the taxes imposed by this part pursuant to the Fee Collection Procedures Law (Part 30 (commencing with Section 55001)). For purposes of this part, the references in the Fee Collection Procedures Law to “fee” shall include the taxes imposed by this part, and references to “feepayer” shall include a person required to pay the taxes imposed by this part."]
  -- CA:50101@RTC50101.198914426
  | .readCA_50101 =>
    ["This part shall be known and may be cited as the Underground Storage Tank Maintenance Fee Law."]
  -- CA:50102@RTC50102.198914426
  | .readCA_50102 =>
    ["The collection and administration of the fee specified in Section 50108 shall be governed by the definitions contained in Chapter 6.75 (commencing with Section 25299.10) of Division 20 of the Health and Safety Code, unless expressly superseded by the definitions contained in this part."]
  -- CA:50103@RTC50103.198914426
  | .readCA_50103 =>
    ["Except where the context otherwise requires, the definitions contained in this chapter govern the construction of this part."]
  -- CA:50106@RTC50106.2024499104
  | .readCA_50106 =>
    ["“Board” or “department” means the California Department of Tax and Fee Administration."]
  -- CA:50107@RTC50107.1990136634
  | .readCA_50107 =>
    ["“Fee payer” means any person liable for the payment of a fee imposed by Section 25299.41 of the Health and Safety Code."]
  -- CA:50152@RTC50152.198914426
  | .readCA_50152 =>
    ["The board shall enforce this part and may adopt, and enforce rules and regulations relating to the administration and enforcement of this part."]
  -- CA:50157@RTC50157.19983505
  | .readCA_50157 =>
    ["All fees, interest, and penalties imposed, and all amounts of fees required to be paid to the state pursuant to Section 50108 shall be paid to the board in the form of remittances payable to the State Board of Equalization of the State of California. The board shall transmit the payments to the Treasurer to be deposited in the Underground Storage Tank Cleanup Fund in the State Treasury."]
  -- CA:432@RTC432.1976176
  | .readCA_432 =>
    ["Any rule or regulation required to be adopted pursuant to this article shall be in compliance with procedures set forth for adoption of rules under the Administrative Procedure Act."]
  -- CA:34017@RTC34017.20167.1
  | .readCA_34017 =>
    ["The Legislative Analyst’s Office shall submit a report to the Legislature by January 1, 2020, with recommendations to the Legislature for adjustments to the tax rate to achieve the goals of undercutting illicit market prices and discouraging use by persons younger than 21 years of age while ensuring sufficient revenues are generated for the programs identified in Section 34019."]
  -- CA:34019.5@RTC34019.5.20194016
  | .readCA_34019_5 =>
    ["Contracts entered into or amended by the State Department of Health Care Services to implement and administer the programs identified in paragraph (1) of subdivision (f) of Section 34019 shall be exempt from Chapter 6 (commencing with Section 14825) of Part 5.5 of Division 3 of Title 2 of the Government Code, Section 19130 of the Government Code, Part 2 (commencing with Section 10100) of Division 2 of the Public Contract Code, shall be exempt from the State Administrative Manual, and shall not be subject to the review or approval of any division of the Department of General Services."]
  -- CA:34020@RTC34020.20167.1
  | .readCA_34020 =>
    ["The Controller shall periodically audit the Tax Fund to ensure that those funds are used and accounted for in a manner consistent with this part and as otherwise required by law."]
  -- US:6021
  | .readUS_6021 =>
    ["Whenever there are in any internal revenue district any articles subject to tax, which are not owned or possessed by or under the care or control of any person within such district, and of which no list has been transmitted to the Secretary, as required by law or by regulations prescribed pursuant to law, the Secretary shall enter the premises where such articles are situated, shall make such inspection of the articles as may be necessary and make lists of the same, according to the forms prescribed. Such lists, being subscribed by the Secretary, shall be sufficient lists of such articles for all purposes."]
  -- US:6036
  | .readUS_6036 =>
    ["Every receiver, trustee in a case under title 11 of the United States Code, assignee for benefit of creditors, or other like fiduciary, and every executor (as defined in section 2203), shall give notice of his qualification as such to the Secretary in such manner and at such time as may be required by regulations of the Secretary. The Secretary may by regulation provide such exemptions from the requirements of this section as the Secretary deems proper."]
  -- CA:4801@RTC4801.1939154
  | .readCA_4801 =>
    ["As used in this part, “taxes” includes assessments collected at the same time and in the same manner as county taxes."]
  -- CA:4802@RTC4802.1939154
  | .readCA_4802 =>
    ["As used in this part, “district attorney” means the civil legal adviser of the board of supervisors."]
  -- CA:4834@RTC4834.199153237
  | .readCA_4834 =>
    ["Corrections authorized under this article shall be made by the auditor."]
  -- CA:4912@RTC4912.1939154
  | .readCA_4912 =>
    ["The property owner shall sign and file with the tax collector a verified cancellation voucher containing complete details of the transaction. If the transfer is made the voucher shall be preserved as a public record and reference to it shall be entered on the roll opposite the unintended property."]
  -- CA:4915@RTC4915.1939154
  | .readCA_4915 =>
    ["If the amount paid is less than the amount due on the property intended, the balance of the amount due shall be paid before the transfer is made."]
  -- CA:4916@RTC4916.1965351
  | .readCA_4916 =>
    ["If the amount paid exceeds the amount due on the property intended, the applicant is entitled to a refund of the excess in the same manner as an overcollection of tax is refunded; provided, however, that if the refund is made within 90 days after the date of payment it may be made by the tax collector."]
  -- CA:4921@RTC4921.19741101
  | .readCA_4921 =>
    ["The redemptioner shall sign and file with the tax collector a verified statement containing complete details of the transaction. If the transfer is made the voucher shall be preserved as a public record and reference to it shall be entered on the delinquent roll opposite the unintended property."]
  -- CA:4924@RTC4924.19451011
  | .readCA_4924 =>
    ["If the amount paid by the redemptioner is less than the amount necessary to redeem the property intended or less than the amount required to be paid for the use of the property pursuant to Chapter 3 of Part 7 of this division, the balance of the amount due shall be paid before the transfer is made."]
  -- CA:4925@RTC4925.19741101
  | .readCA_4925 =>
    ["If the amount paid by the redemptioner exceeds the amount necessary to redeem the property intended or more than the amount required to be paid for the use of the property pursuant to Chapter 3 of Part 7 of this division the applicant is entitled to a refund of the excess which shall be paid in the same manner as an overcollection of tax is refunded; provided, however, that if the refund is made within 90 days after the date of payment it may be made by the tax collector."]
  -- CA:5088@RTC5088.198531691
  | .readCA_5088 =>
    ["Notwithstanding any other provision of this article, unpaid taxes, penalties, or costs shall not be transferred to the unsecured roll with respect to property that has become subject to a power of sale pursuant to Section 3691."]
  -- CA:17139.5@RTC17139.5.2000312
  | .readCA_17139_5 =>
    ["For taxpayers who were not allowed to deduct the vehicle smog impact fee imposed by Section 6262 when paid or incurred, any interest paid by this state in conjunction with the refund of the smog impact fee shall be excluded from gross income."]
  -- CA:4501@RTC4501.19951897
  | .readCA_4501 =>
    ["The definitions in this chapter shall govern the construction of this part."]
  -- CA:4526@RTC4526.19951897
  | .readCA_4526 =>
    ["A tax certificate shall not be considered as having any situs in the county in which the real property is located for which the tax certificate is issued."]
  -- CA:4653.4@RTC4653.4.196996
  | .readCA_4653_4 =>
    ["Taxes shall be distributed to each fund on the basis of the tax rate established for the current secured roll on which they are charged and in the same proportion that the tax rate for each fund bears to the total tax rate applicable."]
  -- CA:4653.6@RTC4653.6.1951430
  | .readCA_4653_6 =>
    ["Amounts paid as delinquent penalties shall be distributed to the county general fund."]
  -- CA:4655.2@RTC4655.2.196996
  | .readCA_4655_2 =>
    ["Taxes shall be distributed to each fund on the basis of the tax rate established for the current unsecured roll and in the same proportion that the tax rate for each fund bears to the total tax rate applicable."]
  -- CA:4656.2@RTC4656.2.199012629
  | .readCA_4656_2 =>
    ["Taxes, including taxes paid in accordance with provisions of Section 4837.5, and all delinquent penalties, interest and redemption penalties accruing thereon, shall be distributed to each fund on the basis of the tax rate established for the fiscal year preceding that in which distribution is made and in the same proportion as the tax rate for each fund bears to the total tax rate applicable."]
  -- CA:4656.3@RTC4656.3.1974708
  | .readCA_4656_3 =>
    ["Assessments, and all delinquent penalties, interest and redemption penalties accruing thereon, shall be distributed to each fund in the same proportion as the assessments due each fund bears to the total amount of assessments due at the time of payment."]
  -- CA:4658.2@RTC4658.2.196996
  | .readCA_4658_2 =>
    ["Taxes shall be distributed to each fund on the basis of the tax rate established for the fiscal year preceding that in which distribution is made and in the same proportion that the tax rate for each fund bears to the total tax rate applicable."]
  -- CA:4673@RTC4673.198531668
  | .readCA_4673 =>
    ["Amounts to reimburse the county for the cost of advertising sales of tax-defaulted property shall be distributed to the county general fund as provided in Section 3719."]
  -- CA:4707@RTC4707.1959482
  | .readCA_4707 =>
    ["Should any tax or assessment which was apportioned at the time of levy be changed by correction, cancellation or refund authorized by Part 9 of Division 1 of this code, a pro rata adjustment for the amount of such change shall be made in each of the funds to which apportionment previously has been made. The total pro rata adjustments of amounts previously apportioned shall be entered on the apportioned tax resources accounts of the auditor and the treasurer. The total amount of the changes shall be entered on the secured taxes receivable accounts of the auditor."]
  -- CA:4713@RTC4713.198531679
  | .readCA_4713 =>
    ["In any county electing to follow the procedure authorized by this chapter the tax collector and auditor, or either of them, upon approval of the county treasurer, may determine by analysis of the abstract of delinquencies the amounts included therein by the original tax and assessment levies for each fund, and, on the basis of such determination, the treasurer and auditor may forthwith enter the total tax levy on the apportioned tax resources accounts and apportion to each fund for which taxes were levied 95 percent of the fund amounts so determined. The remaining 5 percent of the tax amounts shall be apportioned to the tax losses reserve fund. These apportionments shall constitute a full liquidation of the share of each fund in the liens for delinquent taxes appearing on the abstract list and any amounts thereafter received through redemption or sale of the property shall be apportioned in the manner prescribed by Sections 4708, 4710, and 4711 for years in which the procedure authorized by this chapter has been in effect."]
  -- CA:6051.3@RTC6051.3.19911173
  | .readCA_6051_3 =>
    ["In addition to the taxes imposed by Sections 6051, 6051.2, 6051.5, and any other provision of this part, for the privilege of selling tangible personal property at retail, a tax is hereby imposed upon all retailers at the rate of 1/4 percent of the gross receipts of any retailer from the sale of all tangible personal property sold at retail in this state on and after July 15, 1991, and during any period in which this section is operative pursuant to Section 6051.4."]
  -- CA:6092.1@RTC6092.1.19791161
  | .readCA_6092_1 =>
    ["Notwithstanding any other provision of law, any person, other than a person exempt from payment of use tax in accordance with Section 6352, who leases mobile transportation equipment and who cannot otherwise properly issue a resale certificate may issue such a certificate for the limited purpose of reporting his use tax liability based on fair rental value as provided in subdivision (d) of Section 6094 and subdivision (d) of Section 6244. With respect to matters arising out of mergers or acquisitions, the provisions of this section shall apply to any matters pending before the board on the effective date of this section."]
  -- CA:6095@RTC6095.19833372
  | .readCA_6095 =>
    ["If a purchaser gives a certificate with respect to the purchase of fungible goods, or purchases those goods for resale in the regular course of business, and thereafter commingles these goods with other fungible goods not so purchased but of such similarity that the identity of the constituent goods in the commingled mass cannot be determined, sales from the mass of commingled goods shall be deemed to be sales of the goods so purchased until a quantity of commingled goods equal to the quantity of purchased goods so commingled has been sold. Goods removed from the commingled mass for consumption shall be deemed to be a consumption of goods not so purchased until a quantity of commingled goods equal to the quantity of goods not so purchased has been consumed."]
  -- CA:6201.3@RTC6201.3.1993589140
  | .readCA_6201_3 =>
    ["In addition to the taxes imposed by Sections 6201, 6201.2, 6201.5, and any other provision of this part, an excise tax is hereby imposed on the storage, use, or other consumption in this state of tangible personal property purchased from any retailer on and after July 15, 1991, and purchased during any period in which this section is operative pursuant to Section 6201.4 at the rate of 1/4 percent of the sales price of the property."]
  -- CA:6202.5@RTC6202.5.199612499
  | .readCA_6202_5 =>
    ["Any retailer, other than a nonprofit zoological society as defined in subdivision (c) of Section 6010.50, that stores, uses, or otherwise consumes in this state endangered or threatened animal or plant species, as defined in subdivision (b) of Section 6010.50, acquired through a trade or exchange with a nonprofit zoological society, shall be liable for the use tax."]
  -- CA:6245@RTC6245.19833373
  | .readCA_6245 =>
    ["If a purchaser gives a certificate with respect to the purchase of fungible goods, or purchases those goods for resale in the regular course of business, and thereafter commingles these goods with other fungible goods not so purchased but of such similarity that the identity of the constituent goods in the commingled mass can not be determined, sales from the mass of commingled goods shall be deemed to be sales of the goods so purchased until a quantity of commingled goods equal to the quantity of purchased goods so commingled has been sold. Goods removed from the commingled mass for consumption shall be deemed to be consumption of goods not so purchased until a quantity of commingled goods equal to the quantity of goods not so purchased has been consumed."]
end TaxLaw.SectionDecisionsEnactProceedingsLaw
