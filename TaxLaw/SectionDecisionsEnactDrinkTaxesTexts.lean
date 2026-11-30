import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.SectionDecisionsEnactDrinkTaxesLaw
open Lean

inductive Code where
  | readCA_32001
  | readCA_32003
  | readCA_32005
  | readCA_32007
  | readCA_32052
  | readCA_32053
  | readCA_32054
  | readCA_32172
  | readCA_32173
  | readCA_32174
  | readCA_32175
  | readCA_32178
  | readCA_32179
  | readCA_32202
  | readCA_32213
  | readCA_32214
  | readCA_32221
  | readCA_32222
  | readCA_32223
  | readUS_5055
  | readUS_5065
  | readUS_5102
  | readUS_5112
  | readUS_5113
  | readUS_5068
  | readCA_19235
  | readUS_6313
  | readUS_6315
  | readUS_6317
  | readUS_6321
  | readUS_6322
  | readUS_6333
  | readUS_6341
  | readUS_1502
  | readCA_43001
  | readCA_43003
  | readCA_43005
  | readCA_43006
  | readCA_43007
  | readCA_43008_1
  | readCA_43008
  | readCA_43012
  | readCA_43013
  | readCA_43053
  | readCA_43502
  | readCA_43505
  | readCA_43551
  | readCA_43552
  | readCA_43553
  | readCA_43554
  | readCA_43555
  | readCA_43603
  | readCA_43800
  | readCA_43802
  | readCA_43803
  | readCA_43805
  | readCA_43808
  | readCA_43810
  | readCA_44000
  | readCA_44001
  | readCA_44003
  | readCA_44007
  | readCA_45001
  | readCA_45003
  | readCA_45005
  | readCA_45006
  | readCA_45007
  | readCA_45009
  | readCA_45852
  | readCA_45855
  | readCA_45952
  | readCA_45983
  | readCA_45984
  | readCA_53000
  | readCA_53003
  | readCA_53007
  | readCA_55001
  | readCA_55003
  | readCA_55004
  | readCA_55021
  | readCA_55302
  | readCA_55362
  | readCA_1251
  | readCA_1256
  | readCA_1363
  | readCA_1364
  | readCA_321
  | readCA_410
  | readCA_413
  | readCA_448
  | readCA_456
  | readCA_459_5
  | readCA_464
  | readCA_501
  | readCA_503
  | readCA_505
  | readCA_531_3
  | readCA_531_4
  | readCA_531_5
  | readCA_535
  | readCA_504
  | readCA_506
  | readCA_531_1
  | readUS_7510
  | readCA_30213
  | readCA_30215
  | readCA_60201_2
  | readCA_60364
  | readCA_60366
  | readCA_7730
  | readCA_7732
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .readCA_32001 => "32001"
  | .readCA_32003 => "32003"
  | .readCA_32005 => "32005"
  | .readCA_32007 => "32007"
  | .readCA_32052 => "32052"
  | .readCA_32053 => "32053"
  | .readCA_32054 => "32054"
  | .readCA_32172 => "32172"
  | .readCA_32173 => "32173"
  | .readCA_32174 => "32174"
  | .readCA_32175 => "32175"
  | .readCA_32178 => "32178"
  | .readCA_32179 => "32179"
  | .readCA_32202 => "32202"
  | .readCA_32213 => "32213"
  | .readCA_32214 => "32214"
  | .readCA_32221 => "32221"
  | .readCA_32222 => "32222"
  | .readCA_32223 => "32223"
  | .readUS_5055 => "US:5055"
  | .readUS_5065 => "US:5065"
  | .readUS_5102 => "US:5102"
  | .readUS_5112 => "US:5112"
  | .readUS_5113 => "US:5113"
  | .readUS_5068 => "US:5068"
  | .readCA_19235 => "19235"
  | .readUS_6313 => "US:6313"
  | .readUS_6315 => "US:6315"
  | .readUS_6317 => "US:6317"
  | .readUS_6321 => "US:6321"
  | .readUS_6322 => "US:6322"
  | .readUS_6333 => "US:6333"
  | .readUS_6341 => "US:6341"
  | .readUS_1502 => "US:1502"
  | .readCA_43001 => "43001"
  | .readCA_43003 => "43003"
  | .readCA_43005 => "43005"
  | .readCA_43006 => "43006"
  | .readCA_43007 => "43007"
  | .readCA_43008_1 => "43008.1"
  | .readCA_43008 => "43008"
  | .readCA_43012 => "43012"
  | .readCA_43013 => "43013"
  | .readCA_43053 => "43053"
  | .readCA_43502 => "43502"
  | .readCA_43505 => "43505"
  | .readCA_43551 => "43551"
  | .readCA_43552 => "43552"
  | .readCA_43553 => "43553"
  | .readCA_43554 => "43554"
  | .readCA_43555 => "43555"
  | .readCA_43603 => "43603"
  | .readCA_43800 => "43800"
  | .readCA_43802 => "43802"
  | .readCA_43803 => "43803"
  | .readCA_43805 => "43805"
  | .readCA_43808 => "43808"
  | .readCA_43810 => "43810"
  | .readCA_44000 => "44000"
  | .readCA_44001 => "44001"
  | .readCA_44003 => "44003"
  | .readCA_44007 => "44007"
  | .readCA_45001 => "45001"
  | .readCA_45003 => "45003"
  | .readCA_45005 => "45005"
  | .readCA_45006 => "45006"
  | .readCA_45007 => "45007"
  | .readCA_45009 => "45009"
  | .readCA_45852 => "45852"
  | .readCA_45855 => "45855"
  | .readCA_45952 => "45952"
  | .readCA_45983 => "45983"
  | .readCA_45984 => "45984"
  | .readCA_53000 => "53000"
  | .readCA_53003 => "53003"
  | .readCA_53007 => "53007"
  | .readCA_55001 => "55001"
  | .readCA_55003 => "55003"
  | .readCA_55004 => "55004"
  | .readCA_55021 => "55021"
  | .readCA_55302 => "55302"
  | .readCA_55362 => "55362"
  | .readCA_1251 => "1251"
  | .readCA_1256 => "1256"
  | .readCA_1363 => "1363"
  | .readCA_1364 => "1364"
  | .readCA_321 => "321"
  | .readCA_410 => "410"
  | .readCA_413 => "413"
  | .readCA_448 => "448"
  | .readCA_456 => "456"
  | .readCA_459_5 => "459.5"
  | .readCA_464 => "464"
  | .readCA_501 => "501"
  | .readCA_503 => "503"
  | .readCA_505 => "505"
  | .readCA_531_3 => "531.3"
  | .readCA_531_4 => "531.4"
  | .readCA_531_5 => "531.5"
  | .readCA_535 => "535"
  | .readCA_504 => "504"
  | .readCA_506 => "506"
  | .readCA_531_1 => "531.1"
  | .readUS_7510 => "US:7510"
  | .readCA_30213 => "30213"
  | .readCA_30215 => "30215"
  | .readCA_60201_2 => "60201.2"
  | .readCA_60364 => "60364"
  | .readCA_60366 => "60366"
  | .readCA_7730 => "7730"
  | .readCA_7732 => "7732"

def Code.words : Code → List String
  -- CA:32001@RTC32001.19551842
  | .readCA_32001 =>
    ["This part is known and may be cited as the “Alcoholic Beverage Tax Law.”"]
  -- CA:32003@RTC32003.19551842
  | .readCA_32003 =>
    ["“Sale,” as used in Sections 32151 and 32201 of this code, includes, in addition to the definition in Section 23025 of the Business and Professions Code, the transaction whereby alcoholic beverages are transferred, with or without consideration, by a licensee holding one type of license to himself for purposes of sale under a retailer’s license held by him or to any person for any purpose; and the transaction whereby alcoholic beverages are transferred, with or without consideration, by a customs broker to any person within this State except a licensed importer."]
  -- CA:32005@RTC32005.19551842
  | .readCA_32005 =>
    ["“Taxpayer,” means a person liable for the payment of a tax pursuant to this part."]
  -- CA:32007@RTC32007.19551842
  | .readCA_32007 =>
    ["Any action or proceeding commenced before this part takes effect, or any right accrued, is not affected by this part, but all procedure taken shall conform to the provisions of this part as far as possible."]
  -- CA:32052@RTC32052.19551842
  | .readCA_32052 =>
    ["No tax shall be imposed upon the sale of alcohol, distilled spirits, or wine by distilled spirits manufacturers, brandy manufacturers, rectifiers, industrial alcohol dealers, or wine growers for use in the trades, professions, or industries, but not for beverage use. Complete information concerning sales of distilled spirits or wine for use in trades, professions, or industries by persons holding industrial alcohol dealers’ licenses, distilled spirits manufacturers’ licenses, brandy manufacturers’ licenses, rectifiers’ licenses, and wine growers’ licenses shall be reported to the board each month by such licensees on forms prescribed by the board."]
  -- CA:32053@RTC32053.19551842
  | .readCA_32053 =>
    ["Except as provided in Section 23113 of the Business and Professions Code, alcohol or other distilled spirits sold for the uses mentioned in Sections 23111 and 23112 of that code may be sold free of the tax imposed by this part only when sold in packages of a capacity of larger than one gallon."]
  -- CA:32054@RTC32054.19551842
  | .readCA_32054 =>
    ["No tax shall be imposed upon the sale of alcoholic beverages by a licensee in this State to a common carrier or to a person licensed to sell alcoholic beverages on boats, trains, or airplanes operated by a common carrier when the alcoholic beverages are to be used without this State; nor in such case need the common carrier procure a license for purposes of purchasing alcoholic beverages from a licensed manufacturer, wine grower, rectifier, importer, or wholesaler."]
  -- CA:32172@RTC32172.19551842
  | .readCA_32172 =>
    ["Beer consumed by employees of a manufacturer upon the premises of the manufacturer is exempted from the tax under such rules as the board may prescribe."]
  -- CA:32173@RTC32173.1957322
  | .readCA_32173 =>
    ["It shall be presumed, for the purposes of this part, that all wine removed from a winery or wine cellar bonded under the internal revenue laws of the United States on payment of the internal revenue tax by a wine grower has been sold in this State by the wine grower, unless it is proved to the satisfaction of the board, in reports on forms prescribed by the board, that the wine has been exported from this State or sold for export by the wine grower making the report and actually exported from this State or that the wine is otherwise exempt from taxation under this part."]
  -- CA:32174@RTC32174.19551842
  | .readCA_32174 =>
    ["No tax is imposed by this part upon any wine sold or delivered in internal revenue bond to another wine grower in this State."]
  -- CA:32175@RTC32175.1957322
  | .readCA_32175 =>
    ["It shall be presumed, for the purposes of this part, that all beer and wine imported into this State by a beer manufacturer or wine grower or importer has been sold in this State at the time it is received by the licensee, unless it is proved to the satisfaction of the board, on forms prescribed by the board, that the beer or wine is still in the possession of the beer manufacturer or the wine grower in internal revenue bond within this State, or has been exported from this State by the licensee making the report or has been sold by him for export and actually exported from this State, or is otherwise exempt under this part."]
  -- CA:32178@RTC32178.19551842
  | .readCA_32178 =>
    ["Any wine grower may claim and shall be allowed credit in any tax report filed or assessment made under this part with respect to the tax paid by him on wine sold to a wine rectifier and which has been exported from this State by the wine rectifier or sold for export by the wine rectifier and thereafter actually exported from this State. The board shall make rules prescribing the procedure for claiming and allowance of the credit."]
  -- CA:32179@RTC32179.1957322
  | .readCA_32179 =>
    ["Any claim for exemption from taxes under this article shall be made to the board in such manner as the board shall prescribe."]
  -- CA:32202@RTC32202.202449944
  | .readCA_32202 =>
    ["An excise tax is levied on sales made in this state of distilled spirits by common carriers on board boats, trains, and airplanes, or by persons licensed to sell distilled spirits on board such boats, trains, and airplanes, at the same rates as set forth in Section 32201. On or before the first day of each month such common carriers and such other licensed persons shall forward to the board a report of the sales of distilled spirits so made in the calendar month preceding the previous calendar month, in such detail and form as the board may prescribe and shall be filed using electronic media together with a payment sufficient to pay the tax on the sales."]
  -- CA:32213@RTC32213.19551842
  | .readCA_32213 =>
    ["Whenever distilled spirits are sold by manufacturers, rectifiers, importers, or wholesalers to common carriers engaged in interstate or foreign passenger service for use or sale by the carriers partly within the State and partly without the State on board boats, trains, or airplanes, or to persons licensed to sell distilled spirits on board such boats, trains, or airplanes, the tax shall not be levied on the sales made by manufacturers, rectifiers, importers, or wholesalers."]
  -- CA:32214@RTC32214.19631022
  | .readCA_32214 =>
    ["If taxes have been paid on distilled spirits sold to a person who holds a permit and identification number authorizing the filing of a claim for drawback of federal distilled spirits excise taxes under the Federal Non-Beverage Drawback Regulations and the distilled spirits have been used in the manufacture of food products, the taxpayer may claim and shall be allowed credit with respect to the taxes in any report or return made under this part."]
  -- CA:32221@RTC32221.19918812
  | .readCA_32221 =>
    ["Except with respect to beer and wine in the internal revenue bonded premises of a manufacturer, and except with respect to distilled spirits in the possession of a distilled spirits manufacturer, distilled spirits manufacturer’s agent, brandy manufacturer, rectifier, wholesaler, or common carrier licensed to sell distilled spirits on board boats, trains, and airplanes, floor stock taxes are hereby imposed in amounts equal to the surtaxes imposed by Section 32220 upon all alcoholic beverages upon which the surtaxes have not been paid, that are in the possession or under the control of every person licensed under Division 9 (commencing with Section 23000) of the Business and Professions Code at 2:01 a.m. on July 15, 1991. On or before August 31, 1991, each person subject to the tax imposed by this section shall prepare and file with the State Board of Equalization, on a form prescribed by the board, a return showing the amount of units of beer, wine, sparkling hard cider, and distilled spirits possessed by him or her at 2:01 a.m. on July 15, 1991, that are subject to the tax imposed by this section, and any other information the board deems necessary for the proper administration of this chapter. The taxpayer shall deliver the return, together with a remittance of the amount of tax due, to the office of the board on or before August 31, 1991."]
  -- CA:32222@RTC32222.1991861
  | .readCA_32222 =>
    ["The taxes imposed by this article are in addition to any other tax imposed upon beer, wine, sparkling hard cider, or distilled spirits by this part."]
  -- CA:32223@RTC32223.1991861
  | .readCA_32223 =>
    ["All the provisions of this part relating to excise taxes, with the exception of those contained in Chapter 10 (commencing with Section 32501), are applicable also to the taxes imposed by this article, to the extent that those provisions are not inconsistent with this article."]
  -- US:5055
  | .readUS_5055 =>
    ["On the exportation of beer, brewed or produced in the United States, the brewer thereof shall be allowed a drawback equal in amount to the tax paid on such beer if there is such proof of exportation as the Secretary may by regulations require. For the purpose of this section, exportation shall include delivery for use as supplies on the vessels and aircraft described in section 309 of the Tariff Act of 1930, as amended ( 19 U.S.C. 1309 )."]
  -- US:5065
  | .readUS_5065 =>
    ["The provisions of this part imposing taxes on distilled spirits, wines, and beer shall be held to extend to such articles produced anywhere within the exterior boundaries of the United States, whether the same be within an internal revenue district or not."]
  -- US:5102
  | .readUS_5102 =>
    ["Any person who manufactures any still or condenser to be used in distilling shall be deemed a manufacturer of stills."]
  -- US:5112
  | .readUS_5112 =>
    ["Every person claiming drawback under this subpart shall register annually with the Secretary; keep such books and records as may be necessary to establish the fact that distilled spirits received by him and on which the tax has been determined were used in the manufacture or production of medicines, medicinal preparations, food products, flavors, flavoring extracts, or perfume, which were unfit for use for beverage purposes; and be subject to such rules and regulations in relation thereto as the Secretary shall prescribe to secure the Treasury against frauds."]
  -- US:5113
  | .readUS_5113 =>
    ["For the purpose of ascertaining the correctness of any claim filed under this subpart, the Secretary is authorized to examine any books, papers, records, or memoranda bearing upon the matters required to be alleged in the claim, to require the attendance of the person filing the claim or of any officer or employee of such person or the attendance of any other person having knowledge in the premises, to take testimony with reference to any matter covered by the claim, and to administer oaths to any person giving such testimony."]
  -- US:5068
  | .readUS_5068 =>
    ["For general administrative provisions applicable to the assessment, collection, refund, etc., of taxes, see subtitle F."]
  -- CA:19235@RTC19235.19933126
  | .readCA_19235 =>
    ["Whenever property is levied upon by warrant pursuant to Section 19231, the reasonable costs associated with the sale of that property, including, but not limited to, appraisers’ fees, auctioneers’ fees, and advertising fees are an obligation of the taxpayer and may be collected from the taxpayer by virtue of the warrant or in any other manner provided in this part for the collection of tax."]
  -- US:6313
  | .readUS_6313 =>
    ["In the payment of any tax imposed by this title, a fractional part of a cent shall be disregarded unless it amounts to one-half cent or more, in which case it shall be increased to 1 cent."]
  -- US:6315
  | .readUS_6315 =>
    ["Payment of the estimated income tax, or any installment thereof, shall be considered payment on account of the income taxes imposed by subtitle A for the taxable year."]
  -- US:6317
  | .readUS_6317 =>
    ["Payment of Federal unemployment tax for a calendar quarter or other period within a calendar year pursuant to section 6157 shall be considered payment on account of the tax imposed by chapter 23 of such calendar year."]
  -- US:6321
  | .readUS_6321 =>
    ["If any person liable to pay any tax neglects or refuses to pay the same after demand, the amount (including any interest, additional amount, addition to tax, or assessable penalty, together with any costs that may accrue in addition thereto) shall be a lien in favor of the United States upon all property and rights to property, whether real or personal, belonging to such person."]
  -- US:6322
  | .readUS_6322 =>
    ["Unless another date is specifically fixed by law, the lien imposed by section 6321 shall arise at the time the assessment is made and shall continue until the liability for the amount so assessed (or a judgment against the taxpayer arising out of such liability) is satisfied or becomes unenforceable by reason of lapse of time."]
  -- US:6333
  | .readUS_6333 =>
    ["If a levy has been made or is about to be made on any property, or right to property, any person having custody or control of any books or records, containing evidence or statements relating to the property or right to property subject to levy, shall, upon demand of the Secretary, exhibit such books or records to the Secretary."]
  -- US:6341
  | .readUS_6341 =>
    ["The Secretary shall determine the expenses to be allowed in all cases of levy and sale."]
  -- US:1502
  | .readUS_1502 =>
    ["The Secretary shall prescribe such regulations as he may deem necessary in order that the tax liability of any affiliated group of corporations making a consolidated return and of each corporation in the group, both during and after the period of affiliation, may be returned, determined, computed, assessed, collected, and adjusted, in such manner as clearly to reflect the income-tax liability and the various factors necessary for the determination of such liability, and in order to prevent avoidance of such tax liability. In carrying out the preceding sentence, the Secretary may prescribe rules that are different from the provisions of chapter 1 that would apply if such corporations filed separate returns."]
  -- CA:43001@RTC43001.19817563
  | .readCA_43001 =>
    ["This part shall be known and may be cited as the Hazardous Substances Tax Law."]
  -- CA:43003@RTC43003.19817563
  | .readCA_43003 =>
    ["Except where the context otherwise requires, the definitions contained in this chapter shall govern the construction of this part."]
  -- CA:43005@RTC43005.19817563
  | .readCA_43005 =>
    ["Any action or proceeding commenced before this part takes effect, or any right accrued, is not affected by this part, but all procedures taken shall conform to the provisions of this part as far as possible."]
  -- CA:43006@RTC43006.1994120074
  | .readCA_43006 =>
    ["“Person” means an individual, trust, firm, joint stock company, business concern, corporation, including, but not limited to, a government corporation, partnership, limited liability company, and association. “Person” also includes any city, county, city and county, district, commission, the state or any department, agency, or political subdivision thereof, any interstate body, and the United States and its agencies and instrumentalities to the extent permitted by law."]
  -- CA:43007@RTC43007.202449977
  | .readCA_43007 =>
    ["“Board” means the California Department of Tax and Fee Administration."]
  -- CA:43008.1@RTC43008.1.1990126715
  | .readCA_43008_1 =>
    ["Any surcharge administered and collected by the board pursuant to this part is considered a tax for purposes of this part."]
  -- CA:43008@RTC43008.1986150615
  | .readCA_43008 =>
    ["Any fee administered and collected by the board pursuant to this part is a tax for purposes of this part."]
  -- CA:43012@RTC43012.2026628
  | .readCA_43012 =>
    ["For purposes of this part, “taxpayer” means any person liable for the payment of a fee or tax administered pursuant to this part."]
  -- CA:43013@RTC43013.1991112315
  | .readCA_43013 =>
    ["For purposes of this part, “feepayer” has the same meaning as taxpayer, as defined in Section 43012."]
  -- CA:43053@RTC43053.20247247
  | .readCA_43053 =>
    ["The fees imposed pursuant to Sections 25205.2 and 25205.5 of, and described in Section 25205.25 of, the Health and Safety Code shall be administered and collected by the California Department of Tax and Fee Administration in accordance with this part."]
  -- CA:43502@RTC43502.19817563
  | .readCA_43502 =>
    ["The board may make such examinations of the books and records of any taxpayer as it may deem necessary in carrying out the provisions of this part."]
  -- CA:43505@RTC43505.19817563
  | .readCA_43505 =>
    ["Any information regarding hazardous wastes which is available to the board shall be made available to the department."]
  -- CA:43551@RTC43551.199888213
  | .readCA_43551 =>
    ["All taxes, interest, and penalties imposed and all amounts of tax required to be paid to the state pursuant to Sections 43051, 43053, and 43055, shall be paid to the board in the form of remittances payable to the State Board of Equalization of the State of California. The board shall transmit the payments to the Treasurer to be deposited in the State Treasury to the credit of the Hazardous Waste Control Account."]
  -- CA:43552@RTC43552.199888214
  | .readCA_43552 =>
    ["All taxes, interest, and penalties imposed and all amounts of tax required to be paid to the state pursuant to Section 43054 shall be paid to the board in the form of remittances payable to the State Board of Equalization of the State of California. The board shall transmit the payments to the Treasurer for deposit in the State Treasury to the credit of the Toxic Substances Control Account."]
  -- CA:43553@RTC43553.19917988
  | .readCA_43553 =>
    ["All taxes, interest, and penalties imposed on all amounts of tax required to be paid to the state pursuant to Section 43056 shall be paid to the board in the form of remittances payable to the State Board of Equalization. The board shall transmit the payments to the Treasurer to be deposited into the State Treasury to the credit of the Occupational Lead Poisoning Prevention Account."]
  -- CA:43554@RTC43554.19917999
  | .readCA_43554 =>
    ["All fees, interest, and penalties imposed and all amounts of fees required to be paid to the state pursuant to Section 43057 shall be paid to the board in the form of remittances payable to the Board of Equalization of the State of California. The board shall transmit the payments to the Treasurer to be deposited in the State Treasury to the credit of the Childhood Lead Poisoning Prevention Fund."]
  -- CA:43555@RTC43555.199412238
  | .readCA_43555 =>
    ["Notwithstanding Section 43551, all amounts required to be paid to the state pursuant to Section 43051, 43053, 43054, and 43055 by the United States and its agencies and instrumentalities shall be paid to the board in the form of remittances payable to the State Board of Equalization of the State of California. The board shall transmit the payment to the Treasurer to be deposited into the State Treasury to the credit of the Federal Receipts Account, created pursuant to Section 25174.8 of the Health and Safety Code, and which may be expended by the department, upon appropriation by the Legislature, for those administrative purposes allowed by federal law."]
  -- CA:43603@RTC43603.19817563
  | .readCA_43603 =>
    ["Any person who knowingly or willfully files a false tax return with the board, and any person who refuses to permit the board or any of its representatives to make any inspection or examination for which provision is made in this part, or who fails to keep records as prescribed by the board, or who fails to preserve such records for the inspection of the board for such time as the board deems necessary, or who alters, cancels, or obliterates entries in such records for the purpose of falsifying the records is guilty of a misdemeanor and shall be punished by a fine of not less than one hundred dollars ($100) nor more than one thousand dollars ($1,000), or by imprisonment in the county jail for not less than one month nor more than six months, or by both such fine and imprisonment."]
  -- CA:43800@RTC43800.199412239
  | .readCA_43800 =>
    ["This part shall be known, and may be cited, as the Hazardous Spill Prevention Fee Law."]
  -- CA:43802@RTC43802.199412239
  | .readCA_43802 =>
    ["“Department” means the Department of Toxic Substances Control."]
  -- CA:43803@RTC43803.199412239
  | .readCA_43803 =>
    ["“Director” means the Director of Toxic Substances Control."]
  -- CA:43805@RTC43805.199412239
  | .readCA_43805 =>
    ["“Hazardous waste” has the same meaning as defined in Section 25117 of the Health and Safety Code."]
  -- CA:43808@RTC43808.199412239
  | .readCA_43808 =>
    ["All fees, interest, and penalties imposed and all amounts of fees required to be paid to the state pursuant to Section 43807 shall be paid to the board in the form of remittance payable to the State Board of Equalization of the State of California. The board shall transmit the payments to the Treasurer to be deposited in the State Treasury to the credit of the Hazardous Spill Prevention Account in the Railroad Accident Prevention and Response Fund."]
  -- CA:43810@RTC43810.199412239
  | .readCA_43810 =>
    ["Notwithstanding Section 55381, for purposes of the fee administered under Section 43807, “department” means the Department of Toxic Substances Control."]
  -- CA:44000@RTC44000.200349128
  | .readCA_44000 =>
    ["This part shall be known, and may be cited, as the Marine Invasive Species Fee Collection Law."]
  -- CA:44001@RTC44001.2021432156
  | .readCA_44001 =>
    ["For purposes of this part, “department” means the California Department of Tax and Fee Administration."]
  -- CA:44003@RTC44003.2021432157
  | .readCA_44003 =>
    ["The fee imposed on owners or operators of vessels pursuant to Section 71215 of the Public Resources Code shall be administered and collected by the department in accordance with this part and Part 30 (commencing with Section 55001) of Division 2."]
  -- CA:44007@RTC44007.2021432161
  | .readCA_44007 =>
    ["All fees, interest, and penalties imposed and all fees required to be paid to the state pursuant to Section 71215 of the Public Resources Code shall be paid in the form of remittances payable to the department. The department shall transmit the payments to the Treasurer to be deposited in the State Treasury to the credit of the Marine Invasive Species Control Fund."]
  -- CA:45001@RTC45001.199365642
  | .readCA_45001 =>
    ["This part shall be known, and may be cited, as the Integrated Waste Management Fee Law."]
  -- CA:45003@RTC45003.198713196
  | .readCA_45003 =>
    ["Except where the context otherwise requires, the definitions contained in this chapter shall govern the construction of this part."]
  -- CA:45005@RTC45005.198713196
  | .readCA_45005 =>
    ["Any action or proceeding commenced before this part takes effect, or any right accrued, is not affected by this part, but all procedures taken shall conform to this part as far as possible."]
  -- CA:45006@RTC45006.1994120075
  | .readCA_45006 =>
    ["“Person” includes any individual, firm, cooperative organization, fraternal organization, corporation, limited liability company, estate, trust, business trust receiver, trustee, syndicate, this state, any county, city and county, municipality, district, public agency, or subdivision of this state or any other group or combination acting as a unit."]
  -- CA:45007@RTC45007.202449988
  | .readCA_45007 =>
    ["“Board” or “department” means the California Department of Tax and Fee Administration."]
  -- CA:45009@RTC45009.199365644
  | .readCA_45009 =>
    ["“Fee payer” means any person who is liable for payment of the fee imposed pursuant to Section 48000 of the Public Resources Code."]
  -- CA:45852@RTC45852.198713196
  | .readCA_45852 =>
    ["The board may make such examinations of the books and records of any fee payer as it may deem necessary in carrying out this part."]
  -- CA:45855@RTC45855.201065424
  | .readCA_45855 =>
    ["Any information regarding solid wastes which is available to the board shall be made available to the Department of Resources Recycling and Recovery."]
  -- CA:45952@RTC45952.198713196
  | .readCA_45952 =>
    ["Any person who knowingly or willfully files a false return or report with the board, and any person who refuses to permit the board or any of its representatives to make any inspection or examination for which provision is made in this part, or who fails to keep any records as prescribed by the board, or who fails to preserve the records for the inspection of the board for such time as the board deems necessary, or who alters, cancels, or obliterates entries in the records for the purpose of falsifying the records is guilty of a misdemeanor and shall be punished by a fine of not less than one hundred dollars ($100) or more than one thousand dollars ($1,000), by imprisonment in the county jail for not less than one month or more than six months, or by both."]
  -- CA:45983@RTC45983.198713196
  | .readCA_45983 =>
    ["Notwithstanding Section 45982, the successors, receivers, trustees, executors, administrators, assignees, and guarantors, if directly interested, may be given information regarding the determination of any unpaid fee or the amount of fees, interest, or penalties required to be collected or assessed."]
  -- CA:45984@RTC45984.198713196
  | .readCA_45984 =>
    ["Nothing in this chapter limits or increases public access to information on any aspect of solid waste generation or disposal collected pursuant to other state or local laws, regulations, or ordinances."]
  -- CA:53000@RTC53000.20267401
  | .readCA_53000 =>
    ["This part shall be known, and may be cited, as the Private Detention Facility Tax Law."]
  -- CA:53003@RTC53003.20267401
  | .readCA_53003 =>
    ["The department shall administer and collect the taxes imposed by this part pursuant to the Fee Collection Procedures Law (Part 30 (commencing with Section 55001)). For purposes of this part, the references in the Fee Collection Procedures Law to “fee” shall include the taxes imposed by this part, and references to “feepayer” shall include a person required to pay the taxes imposed by this part."]
  -- CA:53007@RTC53007.20267401
  | .readCA_53007 =>
    ["A private detention facility operator subject to this part shall register with the department in a form and manner prescribed by the department, including but not limited to electronic media, and shall set forth the name under which it transacts or intends to transact business and any other information as the department may require. An application for registration shall be authenticated in a form or pursuant to methods as may be prescribed by the department."]
  -- CA:55001@RTC55001.20131772
  | .readCA_55001 =>
    ["This part shall be known and may be cited as the Fee Collection Procedures Law."]
  -- CA:55003@RTC55003.2021432168
  | .readCA_55003 =>
    ["“Department” means the California Department of Tax and Fee Administration."]
  -- CA:55004@RTC55004.19924071
  | .readCA_55004 =>
    ["“Feepayer” means any person liable for the payment of the fees collected pursuant to this part."]
  -- CA:55021@RTC55021.19924071
  | .readCA_55021 =>
    ["Every person who owes a fee which is subject to this part shall register with the board."]
  -- CA:55302@RTC55302.19924071
  | .readCA_55302 =>
    ["The board may make examinations of the books and records of any feepayer as it may deem necessary in carrying out this part."]
  -- CA:55362@RTC55362.19924071
  | .readCA_55362 =>
    ["Any person who knowingly or willfully files a false return or report with the board, and any person who refuses to permit the board or any of its authorized representatives to make any inspection or examination for which provision is made in this part, or who fails to keep any records prescribed by the board, or who fails to preserve the records for the inspection of the board for the time that the board deems necessary, or who alters, cancels, or obliterates entries in the records for the purpose of falsifying the records, is guilty of a misdemeanor and shall be punished by a fine of not less than one hundred dollars ($100) or more than one thousand dollars ($1,000), by imprisonment in the county jail for not less than one month or more than six months, or by both."]
  -- CA:1251@RTC1251.1939154
  | .readCA_1251 =>
    ["The board of supervisors shall furnish the assessor with the necessary office equipment, consisting of proper books, blanks, maps, office room, furniture, and stationery."]
  -- CA:1256@RTC1256.1993118719.5
  | .readCA_1256 =>
    ["At the request of the assessor, the board of supervisors shall authorize and direct the assessor to prepare, or to supervise the preparation of, maps and block-books as may be needed for the assessor’s office to meet the requirements of the state board with respect thereto. All costs incurred in connection therewith shall be a charge against the county general fund, payable in the same manner as other county charges. This procedure shall be in addition to any other procedure relating to matters as may otherwise be provided by law."]
  -- CA:1363@RTC1363.1939154
  | .readCA_1363 =>
    ["The board of supervisors shall then direct the district attorney to commence an action on the assessor’s bond for the amount of taxes lost through the assessor’s wilful failure or neglect."]
  -- CA:1364@RTC1364.1939154
  | .readCA_1364 =>
    ["On the trial of the action, the value of the property unassessed shall be shown and judgment entered for the amount of taxes that should have been collected on it. The amount thus recovered shall be distributed like money received on redemption."]
  -- CA:321@RTC321.1939154
  | .readCA_321 =>
    ["Land shall be legally described for tax purposes pursuant to this chapter."]
  -- CA:410@RTC410.1970973
  | .readCA_410 =>
    ["It is the intent of the Legislature in enacting this article to provide for a uniform system of assessment of all implements of husbandry in this state, regardless of where located."]
  -- CA:413@RTC413.1970973
  | .readCA_413 =>
    ["In assessing the implement of husbandry, the county assessor shall determine the value of the implement in accordance with standards and guides to the full cash value."]
  -- CA:448@RTC448.1967818
  | .readCA_448 =>
    ["The property statement shall show all information as of 12:01 a.m. on the lien date."]
  -- CA:456@RTC456.1974186
  | .readCA_456 =>
    ["If the assessor has not received from the owner of a tract of land a legal description or a description which geographically locates the property, he may require such a description from the owner or his agent, or, in case they cannot be found or are unknown, the person in possession. Such legal description may be by reference to the assessor’s map and parcel number."]
  -- CA:459.5@RTC459.5.1970531
  | .readCA_459_5 =>
    ["Sections 457, 458, and 459 are applicable when the owner, his agent, or person in possession neglects to furnish the assessor of any taxing agency, including a taxing agency having its own system for the levying and collection of taxes or assessments, with a requested description of any tract of land."]
  -- CA:464@RTC464.1966147
  | .readCA_464 =>
    ["All moneys recovered by the assessor under Section 463 shall be paid into the county treasury."]
  -- CA:501@RTC501.19711633
  | .readCA_501 =>
    ["If after written request by the assessor, any person fails to comply with any provision of law for furnishing information required by Sections 441 and 470, the assessor, based upon information in his possession, shall estimate the value of the property and, based upon this estimate, promptly assess the property."]
  -- CA:503@RTC503.1996108721
  | .readCA_503 =>
    ["If any taxpayer or the taxpayer’s agent through a fraudulent act or omission causes, or if any fraudulent collusion between the taxpayer or the taxpayer’s agent and the assessor or any of the assessor’s deputies causes, any taxable tangible property to escape assessment in whole or in part, or to be underassessed, the assessor shall assess the property in the lawful amount and add a penalty of 75 percent of the additional assessed value so assessed."]
  -- CA:505@RTC505.1966147
  | .readCA_505 =>
    ["The assessor shall make an assessment subject to penalty by entering on the local roll the assessment and penalty in such form and manner as prescribed by the board."]
  -- CA:531.3@RTC531.3.19691557
  | .readCA_531_3 =>
    ["If the assessor requires an assessee to describe personal property in such detail as shows the cost thereof but the assessee omits to report the cost of the property accurately, notwithstanding that this information is available to the assessee, to the extent that this omission on the part of the assessee causes the assessor not to assess the property or to assess it at a lower valuation than he would enter upon the roll were the cost reported to him accurately, that portion of the property as to which the cost is unreported, in whole or in part, shall be assessed as required by law. If the omission is willful or fraudulent, the penalty and interest provided in Sections 504 and 506 shall be added to the additional assessment; otherwise only the interest provided in Section 506 shall be so added."]
  -- CA:531.4@RTC531.4.19691557
  | .readCA_531_4 =>
    ["When an assessee files with the assessor a property statement or report on a form prescribed by the board with respect to property held or used in a profession, trade or business and the statement fails to report any taxable tangible property accurately, regardless of whether this information is available to the assessee, to the extent that this failure causes the assessor not to assess the property or to assess it at a lower valuation than he would enter on the roll if the property had been reported to him accurately, that portion of the property which is not reported accurately, in whole or in part, shall be assessed as required by law. If the failure to report the property accurately is willful or fraudulent, the penalty and interest provided in Sections 504 and 506 shall be added to the additional assessment; otherwise only the interest provided in Section 506 shall be added."]
  -- CA:531.5@RTC531.5.198126116
  | .readCA_531_5 =>
    ["If a business inventories exemption has been incorrectly allowed because of erroneous or incorrect information submitted by the taxpayer or his agent misclassifying as business inventories property not includible in “business inventories,” as that term is defined in Section 129, an escape assessment in the amount of the exemption shall be made on discovery of the error. Interest shall be added to the assessment in the amount and manner provided by Section 506. If the exemption was incorrectly allowed because of erroneous or incorrect information submitted by the taxpayer or his agent with knowledge that such information was erroneous or incorrect, the penalty provided in Section 504 shall be added to the assessment."]
  -- CA:535@RTC535.1939154
  | .readCA_535 =>
    ["This article does not apply to intangibles."]
  -- CA:504@RTC504.1996108722
  | .readCA_504 =>
    ["There shall be added to any assessment made pursuant to Section 502, except those assessments as are placed on the current roll prior to the time it is originally completed and published, a penalty of 25 percent of the additional assessed value so assessed."]
  -- CA:506@RTC506.198041114
  | .readCA_506 =>
    ["The tax rate applicable to any assessment made pursuant to this article shall be the tax rate to which the property would have been subject if it appeared upon the roll in the year when it should have been lawfully assessed. To the tax there shall be added interest at the rate of three-fourths of 1 percent per month from the date or dates the taxes would have become delinquent if they had been timely assessed to the date the additional assessment is added to the assessment roll."]
  -- CA:531.1@RTC531.1.201135112
  | .readCA_531_1 =>
    ["Upon the termination of an exemption pursuant to Section 271.5 or 276.3, upon receipt of a notice pursuant to Section 284, or upon indication from any audit or other source that an exemption has been incorrectly allowed, the assessor shall make a redetermination of eligibility for the exemption. If an exemption or any portion of an exemption has been terminated or has been incorrectly allowed, an escape assessment in the amount of the exemption, or that portion of the exemption that has been terminated or erroneously allowed, with interest as provided in Section 506, shall be made; except that where the exemption was terminated pursuant to Section 271.5 or 276.3 or where the exemption or a portion of the exemption was allowed as the result of an assessor’s error, the amount of interest shall be forgiven. If the exemption was incorrectly allowed because of erroneous or incorrect information submitted by the claimant with knowledge that the information was erroneous or incomplete, the penalty provided in Section 504 shall be added to the assessment."]
  -- US:7510
  | .readUS_7510 =>
    ["The privilege existing by provision of law on December 1, 1873 , or thereafter of purchasing supplies of goods imported from foreign countries for the use of the United States, duty free, shall be extended, under such regulations as the Secretary may prescribe, to all articles of domestic production which are subject to tax by the provisions of this title."]
  -- CA:30213@RTC30213.200389010
  | .readCA_30213 =>
    ["In the suit, a copy of the jeopardy determination certified by the board shall be prima facie evidence that the unlicensed person is indebted to the state in the amount of the tax, penalties, and interest computed as prescribed by Section 30223."]
  -- CA:30215@RTC30215.200389010
  | .readCA_30215 =>
    ["No action taken pursuant to this article relieves the unlicensed person in any way from the penal provisions of this part."]
  -- CA:60201.2@RTC60201.2.19977611
  | .readCA_60201_2 =>
    ["A supplier who sells taxable diesel fuel shall collect from the purchaser the diesel fuel tax imposed under Section 60050. At the election of the purchaser, the payment of the diesel fuel tax owed on every gallon of diesel fuel purchased from a supplier shall be remitted to the supplier on terms agreed upon between the purchaser and the supplier or on or before five working days before the last day of the calendar month following the monthly period to which it relates. This election shall be subject to a condition that the purchaser’s remittances of all amounts of tax due to the seller shall be paid by electronic funds transfer. The purchaser’s election may be terminated by the seller if the purchaser does not make timely payments to the seller as required by this section. This section shall not apply where the purchaser is required by a supplier to pay cash or cash equivalent for diesel fuel purchases."]
  -- CA:60364@RTC60364.199491217
  | .readCA_60364 =>
    ["In the suit, a copy of the jeopardy determination certified by the board shall be prima facie evidence that the unlicensed person is indebted to the state in the amount of the tax, penalties, and interest computed as prescribed by Section 60339."]
  -- CA:60366@RTC60366.199491217
  | .readCA_60366 =>
    ["No action taken pursuant to this article relieves the unlicensed person in any way from the penal provisions of this part."]
  -- CA:7730@RTC7730.2000105312
  | .readCA_7730 =>
    ["In the suit, a copy of the jeopardy determination certified by the secretary of the board or by the Controller, shall be prima facie evidence that the unlicensed supplier is indebted to the state in the amount of the tax, penalties, and interest computed as prescribed by Section 7706."]
  -- CA:7732@RTC7732.2000105312
  | .readCA_7732 =>
    ["No action taken pursuant to this article relieves the unlicensed supplier or a highway vehicle operator/fueler in any manner from the penal provisions of this part."]
end TaxLaw.SectionDecisionsEnactDrinkTaxesLaw
