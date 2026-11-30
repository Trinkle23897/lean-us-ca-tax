import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.SectionDecisionsEnactExciseReimbursementLaw
open Lean

inductive Code where
  | readCA_11576
  | readCA_30364
  | readCA_30404
  | readCA_30405
  | readCA_30406
  | readCA_32403
  | readCA_50141
  | readCA_50146
  | readCA_50147
  | readCA_50148
  | readCA_60506
  | readCA_60545
  | readCA_8149_5
  | readCA_8149
  | readCA_11521
  | readCA_38515
  | readCA_38561
  | readCA_38571
  | readCA_40145
  | readCA_41119
  | readCA_46451
  | readCA_60471
  | readCA_7959
  | readCA_9021
  | readCA_17202
  | readCA_17204_2
  | readCA_17222
  | readCA_17228
  | readCA_17240
  | readCA_17286
  | readCA_17287
  | readCA_24341
  | readCA_24343_8
  | readCA_24345_5
  | readCA_24345_6
  | readCA_24345_7
  | readCA_24370
  | readCA_24421
  | readCA_24441
  | readUS_226
  | readUS_280E
  | readCA_17858
  | readUS_701
  | readUS_754
  | readCA_17149_1
  | readCA_60001
  | readCA_60013
  | readCA_60014
  | readCA_60015
  | readCA_60017
  | readCA_60024
  | readCA_60029
  | readCA_60030
  | readCA_60035
  | readCA_60038
  | readCA_60040
  | readCA_60047
  | readCA_60053
  | readCA_60054
  | readCA_60055
  | readCA_60056
  | readCA_60057
  | readCA_60061
  | readCA_60106_2
  | readCA_60111
  | readCA_60128
  | readCA_60131
  | readCA_60141
  | readCA_60142
  | readCA_60172
  | readCA_60607
  | readCA_60609
  | readCA_60707
  | readCA_7301
  | readCA_7309
  | readCA_7310
  | readCA_7311
  | readCA_7321
  | readCA_7324
  | readCA_7330
  | readCA_7341
  | readCA_7365
  | readCA_7366
  | readCA_7367
  | readCA_7368
  | readCA_7369
  | readCA_7392
  | readCA_7393
  | readCA_7394
  | readCA_7397
  | readCA_7404
  | readCA_7451
  | readCA_7452
  | readCA_7492
  | readCA_8254
  | readCA_8507
  | readCA_8521
  | readCA_8601
  | readCA_8702
  | readCA_8712
  | readCA_8733
  | readCA_9258
  | readCA_9354_5
  | readCA_9504
  | readCA_9507
  | readUS_2515
  | readUS_139A
  | readUS_139H
  | readUS_139I
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .readCA_11576 => "11576"
  | .readCA_30364 => "30364"
  | .readCA_30404 => "30404"
  | .readCA_30405 => "30405"
  | .readCA_30406 => "30406"
  | .readCA_32403 => "32403"
  | .readCA_50141 => "50141"
  | .readCA_50146 => "50146"
  | .readCA_50147 => "50147"
  | .readCA_50148 => "50148"
  | .readCA_60506 => "60506"
  | .readCA_60545 => "60545"
  | .readCA_8149_5 => "8149.5"
  | .readCA_8149 => "8149"
  | .readCA_11521 => "11521"
  | .readCA_38515 => "38515"
  | .readCA_38561 => "38561"
  | .readCA_38571 => "38571"
  | .readCA_40145 => "40145"
  | .readCA_41119 => "41119"
  | .readCA_46451 => "46451"
  | .readCA_60471 => "60471"
  | .readCA_7959 => "7959"
  | .readCA_9021 => "9021"
  | .readCA_17202 => "17202"
  | .readCA_17204_2 => "17204.2"
  | .readCA_17222 => "17222"
  | .readCA_17228 => "17228"
  | .readCA_17240 => "17240"
  | .readCA_17286 => "17286"
  | .readCA_17287 => "17287"
  | .readCA_24341 => "24341"
  | .readCA_24343_8 => "24343.8"
  | .readCA_24345_5 => "24345.5"
  | .readCA_24345_6 => "24345.6"
  | .readCA_24345_7 => "24345.7"
  | .readCA_24370 => "24370"
  | .readCA_24421 => "24421"
  | .readCA_24441 => "24441"
  | .readUS_226 => "US:226"
  | .readUS_280E => "US:280E"
  | .readCA_17858 => "17858"
  | .readUS_701 => "US:701"
  | .readUS_754 => "US:754"
  | .readCA_17149_1 => "17149.1"
  | .readCA_60001 => "60001"
  | .readCA_60013 => "60013"
  | .readCA_60014 => "60014"
  | .readCA_60015 => "60015"
  | .readCA_60017 => "60017"
  | .readCA_60024 => "60024"
  | .readCA_60029 => "60029"
  | .readCA_60030 => "60030"
  | .readCA_60035 => "60035"
  | .readCA_60038 => "60038"
  | .readCA_60040 => "60040"
  | .readCA_60047 => "60047"
  | .readCA_60053 => "60053"
  | .readCA_60054 => "60054"
  | .readCA_60055 => "60055"
  | .readCA_60056 => "60056"
  | .readCA_60057 => "60057"
  | .readCA_60061 => "60061"
  | .readCA_60106_2 => "60106.2"
  | .readCA_60111 => "60111"
  | .readCA_60128 => "60128"
  | .readCA_60131 => "60131"
  | .readCA_60141 => "60141"
  | .readCA_60142 => "60142"
  | .readCA_60172 => "60172"
  | .readCA_60607 => "60607"
  | .readCA_60609 => "60609"
  | .readCA_60707 => "60707"
  | .readCA_7301 => "7301"
  | .readCA_7309 => "7309"
  | .readCA_7310 => "7310"
  | .readCA_7311 => "7311"
  | .readCA_7321 => "7321"
  | .readCA_7324 => "7324"
  | .readCA_7330 => "7330"
  | .readCA_7341 => "7341"
  | .readCA_7365 => "7365"
  | .readCA_7366 => "7366"
  | .readCA_7367 => "7367"
  | .readCA_7368 => "7368"
  | .readCA_7369 => "7369"
  | .readCA_7392 => "7392"
  | .readCA_7393 => "7393"
  | .readCA_7394 => "7394"
  | .readCA_7397 => "7397"
  | .readCA_7404 => "7404"
  | .readCA_7451 => "7451"
  | .readCA_7452 => "7452"
  | .readCA_7492 => "7492"
  | .readCA_8254 => "8254"
  | .readCA_8507 => "8507"
  | .readCA_8521 => "8521"
  | .readCA_8601 => "8601"
  | .readCA_8702 => "8702"
  | .readCA_8712 => "8712"
  | .readCA_8733 => "8733"
  | .readCA_9258 => "9258"
  | .readCA_9354_5 => "9354.5"
  | .readCA_9504 => "9504"
  | .readCA_9507 => "9507"
  | .readUS_2515 => "US:2515"
  | .readUS_139A => "US:139A"
  | .readUS_139H => "US:139H"
  | .readUS_139I => "US:139I"

def Code.words : Code → List String
  -- CA:11576@RTC11576.1996108742
  | .readCA_11576 =>
    ["In any judgment, interest shall be allowed at the adjusted annual rate established pursuant to Section 19521 upon the amount found to have been illegally collected from the date of payment of the amount to the date of allowance of credit on account of the judgment or to a date preceding the date of the refund warrant by not more than 30 days, the date to be determined by the board."]
  -- CA:30364@RTC30364.19591040
  | .readCA_30364 =>
    ["Failure to file a claim within the time prescribed in this article constitutes a waiver of all demands against the State on account of the overpayment."]
  -- CA:30404@RTC30404.19591040
  | .readCA_30404 =>
    ["If the board fails to mail notice of its action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the board of its action on the claim, consider the claim disallowed and bring an action against the board on the grounds set forth in the claim for the recovery of the whole or any part of the amount claimed as an overpayment."]
  -- CA:30405@RTC30405.19591040
  | .readCA_30405 =>
    ["Failure to bring a suit or an action within the time specified in this article constitutes a waiver of all demands against the State on account of an alleged overpayment."]
  -- CA:30406@RTC30406.1984102037
  | .readCA_30406 =>
    ["If judgment is rendered for the plaintiff, the amount of the judgment shall first be credited on any amounts due from the plaintiff under this part, and the balance of the judgment shall be refunded to the plaintiff. In any judgment, interest shall be allowed at the modified adjusted rate per annum established pursuant to Section 6591.5, upon the amount found to have been illegally collected from the date of payment of the amount to the date of allowance of credit on account of the judgment or to a date preceding the date of the refund warrant by not more than 30 days, the date to be determined by the board."]
  -- CA:32403@RTC32403.19551842
  | .readCA_32403 =>
    ["Failure to file a claim within the time prescribed in this article constitutes a waiver of all demands against the State on account of the overpayment."]
  -- CA:50141@RTC50141.198914426
  | .readCA_50141 =>
    ["The failure of a person to file a claim within the time prescribed in this article constitutes a waiver of all demands against the state on account of the overpayment."]
  -- CA:50146@RTC50146.198914426
  | .readCA_50146 =>
    ["If the board fails to mail a notice of action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the board, consider the claim disallowed and may bring an action against the board on the grounds set forth in the claim for the recovery of the whole, or any part of, the amount claimed as an overpayment."]
  -- CA:50147@RTC50147.198914426
  | .readCA_50147 =>
    ["A person’s failure to bring suit or action within the time specified in this article constitutes a waiver of all demands against the state on account of any alleged overpayments."]
  -- CA:50148@RTC50148.198914426
  | .readCA_50148 =>
    ["If a judgment made pursuant to Section 50145 is rendered for the plaintiff, the amount of the judgment shall first be credited on any fees due from the plaintiff, and the balance shall be refunded to the plaintiff."]
  -- CA:60506@RTC60506.199491217
  | .readCA_60506 =>
    ["In order to establish the validity of any claim, the board may, upon demand, examine the books and records of the claimant for that purpose. The failure of the claimant to accede to that demand constitutes a waiver of any right to the refund claimed on account of the transactions questioned."]
  -- CA:60545@RTC60545.199491217
  | .readCA_60545 =>
    ["Failure to bring suit or action within the time specified in this article constitutes a waiver of all demands against the state on account of any alleged overpayment."]
  -- CA:8149.5@RTC8149.5.1959508
  | .readCA_8149_5 =>
    ["Failure to bring suit or action within the time specified in this article constitutes a waiver of all demands against the State on account of any alleged claim."]
  -- CA:8149@RTC8149.1959508
  | .readCA_8149 =>
    ["If the board or the Controller fails to mail notice of action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice, consider the claim disallowed and bring an action against the Controller or the board on the grounds set forth in the claim for the recovery of the whole or any part of the amount claimed."]
  -- CA:11521@RTC11521.198749820
  | .readCA_11521 =>
    ["If any person liable for any amount under this part sells his or her business or quits the business, the person’s successors or assigns shall withhold a sufficient amount of the purchase price to cover the amount due until the former owner produces a receipt from the board showing that it has been paid or a certificate stating that no amount is due."]
  -- CA:38515@RTC38515.1976176
  | .readCA_38515 =>
    ["In any action brought under this part process may be served according to the Code of Civil Procedure and the Civil Code of this state or may be served upon any agent or clerk in this state employed by any timber owner place of business maintained by the timber owner in this state. In the latter case a copy of the process shall forthwith be sent by registered mail to the timber owner at his principal or home office."]
  -- CA:38561@RTC38561.198518615
  | .readCA_38561 =>
    ["If any person liable for any amount under this part sells out his or her business or quits the business, the person’s successors or assigns shall withhold sufficient of the purchase price to cover the amount until the former owner produces a receipt from the board showing that it has been paid or a certificate stating that no amount is due."]
  -- CA:38571@RTC38571.198518617
  | .readCA_38571 =>
    ["The board shall report to the Controller the amount of collections under this part, and the Controller shall keep a record thereof."]
  -- CA:40145@RTC40145.1974991
  | .readCA_40145 =>
    ["In any action brought under this part process may be served according to the Code of Civil Procedure and the Civil Code of this state."]
  -- CA:41119@RTC41119.2021432115
  | .readCA_41119 =>
    ["In any action brought under this part, process may be served according to the Code of Civil Procedure and the Civil Code of this state or may be served upon any agent or clerk in this state employed by a service supplier or seller in a place of business maintained by the service supplier or seller in this state. In the latter case a copy of the process shall forthwith be sent by registered mail to the service supplier or seller at its principal or home office."]
  -- CA:46451@RTC46451.19913006
  | .readCA_46451 =>
    ["If any person liable for any amount under this part sells out his or her business or stock of goods or quits the business, his or her successor or assigns shall withhold from the purchase price an amount sufficient to cover that amount until the former owner produces a receipt from the board showing that it has been paid or a certificate stating that no amount is due."]
  -- CA:60471@RTC60471.199491217
  | .readCA_60471 =>
    ["If any person liable for any amount under this part sells out his or her business or stock of goods or quits the business, his or her successor or assign shall withhold from the purchase price an amount sufficient to cover that amount until the former owner produces a receipt from the board showing that it has been paid or a certificate stating that no amount is due."]
  -- CA:7959@RTC7959.194137
  | .readCA_7959 =>
    ["Unless notice is given as provided by Section 7956, the purchaser or transferee becomes liable for all taxes and penalties under this part accrued against the vendor or transferor to the date of the sale or transfer, but only to the extent of the value of the property and business thereby acquired."]
  -- CA:9021@RTC9021.199491213
  | .readCA_9021 =>
    ["If any vendor liable for any amount under this part sells out his or her business or stock of goods or quits the business, his or her successor or assigns shall withhold from the purchase price an amount sufficient to cover that amount until the former owner produces a receipt from the board showing that it has been paid or a certificate stating that no amount is due."]
  -- CA:17202@RTC17202.19925547
  | .readCA_17202 =>
    ["There shall be allowed to an employer as an ordinary and necessary expense paid or incurred during the taxable year in carrying on any trade or business (as provided in Section 162(a) of the Internal Revenue Code), the expenses involved in carrying out a parking cash-out program, as defined by subdivision (f) of Section 65088.1 of the Government Code."]
  -- CA:17204.2@RTC17204.2.202523131
  | .readCA_17204_2 =>
    ["The amendments made by Section 11050 of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) to Section 165(d) of the Internal Revenue Code, relating to wagering losses, shall not apply."]
  -- CA:17222@RTC17222.1993318
  | .readCA_17222 =>
    ["No deduction shall be allowed for the tax deducted and withheld under Section 18662 and Section 13020 of the Unemployment Insurance Code either to the employer or to the recipient of the income in computing taxable income under this part."]
  -- CA:17228@RTC17228.20147921
  | .readCA_17228 =>
    ["For taxable years beginning on or after January 1, 2014, a deduction shall not be allowed for the amount of any fine or penalty paid or incurred by an owner of all or part of a professional sports franchise, where that fine or penalty is assessed or imposed by the professional sports league that includes that franchise."]
  -- CA:17240@RTC17240.201535913
  | .readCA_17240 =>
    ["The fee imposed by Section 9008 of the Patient Protection and Affordable Care Act (Public Law 111-148), shall be considered a tax described in Section 275(a)(6) of the Internal Revenue Code."]
  -- CA:17286@RTC17286.1983498143
  | .readCA_17286 =>
    ["In addition to the deduction denied under Section 162(c)(1) of the Internal Revenue Code, relating to payments made to officials or employees of a foreign government, no deduction shall be allowed for any payment that would be unlawful under the laws of the United States, if those laws were applicable to the payment and to the official or employee."]
  -- CA:17287@RTC17287.199998734
  | .readCA_17287 =>
    ["Section 269A of the Internal Revenue Code is modified by substituting “California Personal Income Tax” for “Federal income tax.”"]
  -- CA:24341@RTC24341.1984193127
  | .readCA_24341 =>
    ["“Net income” means the gross income, computed under Chapter 6 (commencing with Section 24271), less the deductions allowed under this article and Article 2 (commencing with Section 24401)."]
  -- CA:24343.8@RTC24343.8.20147922
  | .readCA_24343_8 =>
    ["For taxable years beginning on or after January 1, 2014, a deduction shall not be allowed for the amount of any fine or penalty paid or incurred by an owner of all or part of a professional sports franchise, where that fine or penalty is assessed or imposed by the professional sports league that includes that franchise."]
  -- CA:24345.5@RTC24345.5.201535931
  | .readCA_24345_5 =>
    ["A deduction shall not be allowed for the fee imposed by subsection (a) of Section 9008 of the Patient Protection and Affordable Care Act (Public Law 111-148)."]
  -- CA:24345.6@RTC24345.6.202523190
  | .readCA_24345_6 =>
    ["A deduction shall not be allowed for the excise tax imposed by Section 4501 of the Internal Revenue Code, relating to repurchase of corporate stock."]
  -- CA:24345.7@RTC24345.7.202523191
  | .readCA_24345_7 =>
    ["A deduction shall not be allowed for the excise tax imposed by Section 5000D of the Internal Revenue Code, relating to designated drugs during noncompliance periods."]
  -- CA:24370@RTC24370.19961064806
  | .readCA_24370 =>
    ["There shall also be allowed as a deduction, under Chapter 2 of this part, in the case of a mutual savings bank, the entire amount of interest paid to depositors possessing no proprietary interest in the institution or in its surplus, and interest on their deposits to members possessing a proprietary interest in the institution or in its surplus at a rate determined by the Commissioner of Financial Institutions to be the going rate of interest upon savings deposits in this state during the calendar year preceding the taxable year, such rate to be certified by the Commissioner of Financial Institutions to the Franchise Tax Board on or before the first day of March of each year."]
  -- CA:24421@RTC24421.1955938
  | .readCA_24421 =>
    ["In computing “net income” of taxpayers under this part, no deduction shall be allowed for the items specified in this article."]
  -- CA:24441@RTC24441.1977853
  | .readCA_24441 =>
    ["In computing net income no deduction shall be allowed for (a) abandonment fees paid in respect of property on which the open-space easement is terminated under Section 51061 or 51093 of the Government Code or (b) tax recoupment fees paid under Section 51142 of the Government Code."]
  -- US:226
  | .readUS_226 =>
    ["For deductions in respect of a decedent, see section 691."]
  -- US:280E
  | .readUS_280E =>
    ["No deduction or credit shall be allowed for any amount paid or incurred during the taxable year in carrying on any trade or business if such trade or business (or the activities which comprise such trade or business) consists of trafficking in controlled substances (within the meaning of schedule I and II of the Controlled Substances Act) which is prohibited by Federal law or the law of any State in which such trade or business is conducted."]
  -- CA:17858@RTC17858.1992129512
  | .readCA_17858 =>
    ["For purposes of this part and Part 11 (commencing with Section 23001), any election relating to the computation of depreciation shall be made by the partnership and each partner shall take into account his or her distributive share of the depreciation amount computed in accordance with that election."]
  -- US:701
  | .readUS_701 =>
    ["A partnership as such shall not be subject to the income tax imposed by this chapter. Persons carrying on business as partners shall be liable for income tax only in their separate or individual capacities."]
  -- US:754
  | .readUS_754 =>
    ["If a partnership files an election, in accordance with regulations prescribed by the Secretary, the basis of partnership property shall be adjusted, in the case of a distribution of property, in the manner provided in section 734 and, in the case of a transfer of a partnership interest, in the manner provided in section 743. Such an election shall apply with respect to all distributions of property by the partnership and to all transfers of interests in the partnership during the taxable year with respect to which such election was filed and all subsequent taxable years. Such election may be revoked by the partnership, subject to such limitations as may be provided by regulations prescribed by the Secretary."]
  -- CA:17149.1@RTC17149.1.202523122
  | .readCA_17149_1 =>
    ["Section 132(f)(8) of the Internal Revenue Code, relating to suspension of qualified bicycle commuting reimbursement exclusion, shall not apply."]
  -- CA:60001@RTC60001.199491217
  | .readCA_60001 =>
    ["This part is known and may be cited as the “Diesel Fuel Tax Law.”"]
  -- CA:60013@RTC60013.199491217
  | .readCA_60013 =>
    ["“Enterer” includes any person who is the importer of record (under federal customs law) with respect to diesel fuel. If the importer of record is acting as an agent, the person for whom the agent is acting is the enterer. If there is no importer of record of diesel fuel entered into this state, the owner of the diesel fuel at the time it is brought into this state is the enterer."]
  -- CA:60014@RTC60014.2024499118
  | .readCA_60014 =>
    ["“Board” or “department” means the California Department of Tax and Fee Administration."]
  -- CA:60015@RTC60015.200142938
  | .readCA_60015 =>
    ["“Diesel fuel registrant” includes any enterer, positionholder, refiner, throughputter, or terminal operator, that is licensed as a supplier pursuant to Section 60131."]
  -- CA:60017@RTC60017.199491217
  | .readCA_60017 =>
    ["“In this state” or “in the state” means within the exterior limits of the State of California and includes all territory within these limits owned by or ceded to the United States."]
  -- CA:60024@RTC60024.199491217
  | .readCA_60024 =>
    ["“Colorless marker” means material that does not reveal its presence until the diesel fuel into which it is introduced is subjected to a special test."]
  -- CA:60029@RTC60029.199491217
  | .readCA_60029 =>
    ["“Bulk transfer” means any transfer of diesel fuel by pipeline or vessel."]
  -- CA:60030@RTC60030.199491217
  | .readCA_60030 =>
    ["“Bulk transfer/terminal system” means the diesel fuel distribution system consisting of refineries, pipelines, vessels, and terminals. Diesel fuel in a refinery, pipeline, vessel, or terminal is in the bulk transfer/terminal system. Diesel fuel in the fuel tank of any engine, or in any railcar, trailer, truck, or other equipment suitable for ground transportation is not in the bulk transfer/terminal system."]
  -- CA:60035@RTC60035.199491217
  | .readCA_60035 =>
    ["“Throughputter” means any person that owns diesel fuel within the bulk transfer/terminal system (other than in a terminal) or is a position holder."]
  -- CA:60038@RTC60038.199491217
  | .readCA_60038 =>
    ["“Registered ultimate vendor” means a person that is licensed as an ultimate vendor pursuant to Section 60151."]
  -- CA:60040@RTC60040.199491217
  | .readCA_60040 =>
    ["“Exempt bus operator” includes any person that owns, operates, or controls an exempt bus operation."]
  -- CA:60047@RTC60047.200142943
  | .readCA_60047 =>
    ["“Pipeline” means a fuel distribution system that moves diesel fuel, in the bulk, through a pipe, from a refinery to a terminal, from a terminal to another terminal, from a vessel to a terminal, or from a refinery or terminal to a vessel."]
  -- CA:60053@RTC60053.199491217
  | .readCA_60053 =>
    ["Every refiner shall pay tax on the removal of diesel fuel from a refinery as provided in subdivision (a) of Section 60052."]
  -- CA:60054@RTC60054.199491217
  | .readCA_60054 =>
    ["Every position holder shall pay the tax on the removal of diesel fuel from a terminal as defined under Section 60051."]
  -- CA:60055@RTC60055.199491217
  | .readCA_60055 =>
    ["Any person that produces blended diesel fuel outside the bulk transfer/terminal system (the blender) shall pay tax as provided in subdivision (d) of Section 60052."]
  -- CA:60056@RTC60056.200142950
  | .readCA_60056 =>
    ["Every qualified highway vehicle operator is liable for the backup tax imposed under subdivision (a) of Section 60058."]
  -- CA:60057@RTC60057.200142951
  | .readCA_60057 =>
    ["Every highway vehicle operator/fueler is liable for the backup tax imposed under Section 60058."]
  -- CA:60061@RTC60061.199491217
  | .readCA_60061 =>
    ["Every enterer shall pay tax on diesel fuel imported into this state as provided in subdivision (b) of Section 60052."]
  -- CA:60106.2@RTC60106.2.200142957
  | .readCA_60106_2 =>
    ["If a purchaser gives a Section 60106 exemption certificate to a supplier that the diesel fuel purchased will be used in a manner or for a purpose entitling the supplier to regard the removal as exempt from the taxes as provided in paragraph (7) of subdivision (a) of Section 60100 and sells the diesel fuel or uses the diesel fuel in some other manner or for some other purpose, the purchaser shall be liable for payment of the tax under Chapter 2 (commencing with Section 60050) of this part. The tax, applicable penalties, and interest shall become due and payable and shall be ascertained and determined in the same manner as the backup tax under Section 60361.5."]
  -- CA:60111@RTC60111.199555577
  | .readCA_60111 =>
    ["“Interstate user” includes any person who uses diesel fuel in the operation of a qualified motor vehicle in this state and who operates the qualified motor vehicle within and without this state or the United States."]
  -- CA:60128@RTC60128.199491217
  | .readCA_60128 =>
    ["All of the administrative provisions of this part not inconsistent with this chapter shall be applicable to the administration of the tax imposed by Section 60115."]
  -- CA:60131@RTC60131.199491217
  | .readCA_60131 =>
    ["Every person, before becoming a supplier, shall apply to the board for a license authorizing the person to engage in business as a supplier. A supplier’s license shall be issued only to a person who is a supplier of diesel fuel within the meaning of the word “supplier” as defined in Section 60033. It is unlawful for any person to be a supplier without first securing a license."]
  -- CA:60141@RTC60141.199491217
  | .readCA_60141 =>
    ["Every person before becoming an exempt bus operator, shall apply for a license authorizing the person to engage in business as an exempt bus operator. A license shall be issued only to a person who is an exempt bus operator as defined in Section 60040. It is unlawful for any person to be an exempt bus operator without first securing a license."]
  -- CA:60142@RTC60142.199491217
  | .readCA_60142 =>
    ["Application shall be made on forms to be prescribed, prepared, and furnished by the board."]
  -- CA:60172@RTC60172.199491217
  | .readCA_60172 =>
    ["Prior to refusal specified in Section 60171, the board shall grant the applicant a hearing and shall give him or her at least 10 days’ written notice of the time and place thereof."]
  -- CA:60607@RTC60607.199491217
  | .readCA_60607 =>
    ["As this state is the source of petroleum products for other states, if the examination or investigation necessitates collaboration or conference with motor vehicle fuel tax officials of other states, at places inside or outside this state, the collaboration or conference is declared to be a necessary function in the administration of this part."]
  -- CA:60609@RTC60609.199762028
  | .readCA_60609 =>
    ["It is unlawful for the board or any person having an administrative duty under this part to make known in any manner whatever the business affairs, operations, or information obtained by an investigation of records and equipment of any person visited or examined in the discharge of official duty, or the amount or source of income, profits, losses, expenditures, or any particular thereof set forth or disclosed in any return, or to permit any return or copy thereof or any book containing any abstract or particulars thereof to be seen or examined by any person except to another government, state agency, or federal agency as specified in Section 60608. Information respecting the tax due from a person may be furnished, however, to any person owning or having an interest in a qualified motor vehicle or property subject to the lien of the tax. The Governor may, by general or special order, authorize examination by other state officers, by tax officers of another state, by the federal government, if a reciprocal arrangement exists, or by any other person of the records maintained by the board under this part. The information so obtained pursuant to the order of the Governor shall not be made public except to the extent and in the manner that the order may authorize that it be made public. Successors, receivers, trustees, executors, administrators, assignees, and guarantors, if directly interested, may be given information as to the items included in the measure and amounts of any unpaid tax or amounts of tax required to be collected, interest, and penalties."]
  -- CA:60707@RTC60707.199491217
  | .readCA_60707 =>
    ["Notwithstanding any other provision of this part, any person who willfully evades or attempts in any manner to evade or defeat the payment of the tax imposed by this part is guilty of a felony when the amount of tax liability aggregates twenty-five thousand dollars ($25,000) or more in any 12-consecutive-month period. Each offense shall be punished by a fine of not less than five thousand dollars ($5,000) and not more than twenty thousand dollars ($20,000), or imprisonment for 16 months, or two, or three years, or both the fine and imprisonment in the discretion of the court."]
  -- CA:7301@RTC7301.200010532
  | .readCA_7301 =>
    ["This part is known and may be cited as the “Motor Vehicle Fuel Tax Law.”"]
  -- CA:7309@RTC7309.200010532
  | .readCA_7309 =>
    ["“Bulk transfer” means any transfer of motor vehicle fuel by pipeline or vessel."]
  -- CA:7310@RTC7310.200010532
  | .readCA_7310 =>
    ["“Bulk transfer/terminal system” means the motor vehicle fuel distribution system consisting of refineries, pipelines, vessels, and terminals. Motor vehicle fuel in a refinery, pipeline, vessel, or terminal is in the bulk transfer/terminal system. Motor vehicle fuel in the fuel tank of any engine, or in any railcar, trailer, truck, or other equipment suitable for ground transportation is not in the bulk transfer/terminal system."]
  -- CA:7311@RTC7311.200010532
  | .readCA_7311 =>
    ["“Enterer” includes any person who is the importer of record (under federal customs law) with respect to motor vehicle fuel. If the importer of record is acting as an agent, the person for whom the agent is acting is the enterer. If there is no importer of record of motor vehicle fuel entered into this state, the owner of the motor vehicle fuel at the time it is brought into this state is the enterer."]
  -- CA:7321@RTC7321.200010532
  | .readCA_7321 =>
    ["“In this state” or “in the state” means within the exterior limits of the State of California and includes all territory within these limits owned by or ceded to the United States of America."]
  -- CA:7324@RTC7324.200010532
  | .readCA_7324 =>
    ["“Licensed supplier” includes any enterer, position holder, refiner, terminal operator, or throughputter that is licensed as a supplier pursuant to Section 7451."]
  -- CA:7330@RTC7330.200142914
  | .readCA_7330 =>
    ["“Pipeline” means a fuel distribution system that moves motor vehicle fuel, in bulk, through a pipe, from a refinery to a terminal, from a terminal to another terminal, from a vessel to a terminal, or from a refinery or terminal to a vessel."]
  -- CA:7341@RTC7341.200010532
  | .readCA_7341 =>
    ["“Throughputter” means any person that owns motor vehicle fuel within the bulk transfer/terminal system (other than in a terminal) or is a position holder."]
  -- CA:7365@RTC7365.200010534
  | .readCA_7365 =>
    ["Any person that produces blended motor vehicle fuel outside the bulk transfer/terminal system (the blender) shall pay tax as provided in subdivision (d) of Section 7363."]
  -- CA:7366@RTC7366.200010534
  | .readCA_7366 =>
    ["Every enterer shall pay tax on motor vehicle fuel imported into this state as provided in subdivision (b) of Section 7363."]
  -- CA:7367@RTC7367.200010534
  | .readCA_7367 =>
    ["Every highway vehicle operator/fueler is liable for the backup tax imposed under Section 7364."]
  -- CA:7368@RTC7368.200010534
  | .readCA_7368 =>
    ["Every position holder shall pay the tax on the removal of motor vehicle fuel from a terminal as provided in Section 7362."]
  -- CA:7369@RTC7369.200010534
  | .readCA_7369 =>
    ["Every refiner shall pay tax on the removal of motor vehicle fuel from a refinery as provided in subdivision (a) of Section 7363."]
  -- CA:7392@RTC7392.200010536
  | .readCA_7392 =>
    ["For the privilege of using or selling aircraft jet fuel a tax is imposed upon every aircraft jet fuel dealer at the rate of two cents ($0.02) for each gallon of that fuel sold to an aircraft jet fuel user or used by the dealer as an aircraft jet fuel user."]
  -- CA:7393@RTC7393.200010536
  | .readCA_7393 =>
    ["The aircraft jet fuel dealer shall make a return of the tax due under Section 7392 as required of suppliers under Section 7651. All of the provisions of this part relating to the collection of the tax shall be applicable to the collection of the tax imposed by Section 7392."]
  -- CA:7394@RTC7394.200010536
  | .readCA_7394 =>
    ["If a person certifies in writing to an aircraft jet fuel dealer that the sale or use of aircraft jet fuel purchased by him or her is not subject to the tax imposed by Section 7392 and the person uses the fuel as an aircraft jet fuel user, the person shall be liable for payment of the tax imposed by Section 7392 as if he or she were an aircraft jet fuel dealer making taxable sales of aircraft jet fuel at the time of that use and the number of gallons of fuel so used shall be deemed the number of gallons sold by him or her."]
  -- CA:7397@RTC7397.200010536
  | .readCA_7397 =>
    ["All of the administrative provisions of this part not inconsistent with this chapter shall be applicable to the administration of the tax imposed by Section 7392."]
  -- CA:7404@RTC7404.200142922
  | .readCA_7404 =>
    ["If a purchaser gives an exemption certificate for motor vehicle fuel pursuant to this chapter to the effect that the motor vehicle fuel purchased will be used in an exempt manner, and sells the motor vehicle fuel or uses the motor vehicle fuel in some other manner or for some other purpose, the purchaser will be liable for payment of the tax under Chapter 2 (commencing with Section 7360) of this part. The tax, applicable penalties, and interest shall become due and payable and shall be ascertained and determined in the same manner as the backup tax under Section 7727."]
  -- CA:7451@RTC7451.2000105310
  | .readCA_7451 =>
    ["Every person before becoming a supplier shall apply to the board for a license authorizing the person to engage in business as a supplier on forms prescribed by the board. A supplier’s license shall be issued only to a person who is a supplier of motor vehicle fuel as defined in Section 7338. It is unlawful for any person to be a supplier without first securing a license."]
  -- CA:7452@RTC7452.2000105310
  | .readCA_7452 =>
    ["Applications shall be made on forms to be prescribed, prepared, and furnished by the board."]
  -- CA:7492@RTC7492.2000105310
  | .readCA_7492 =>
    ["Before the refusal, the board shall grant the applicant a hearing and shall give him or her at least 10 days’ written notice of the time and place thereof."]
  -- CA:8254@RTC8254.1941843
  | .readCA_8254 =>
    ["As this State is the source of petroleum products for other States, if such examination or investigation necessitates collaboration or conference with motor vehicle fuel tax officials of other States, at places inside or outside this State, such collaboration or conference is declared to be a necessary function in the administration of this part."]
  -- CA:8507@RTC8507.19978781
  | .readCA_8507 =>
    ["The State Board of Equalization shall adopt the necessary rules and regulations to administer the tax."]
  -- CA:8521@RTC8521.19978781
  | .readCA_8521 =>
    ["The bonds may be sold as the commission determines by resolution, and the bonds may be sold at a price below par, whether by negotiated or public sale."]
  -- CA:8601@RTC8601.194138
  | .readCA_8601 =>
    ["This part is known and may be cited as the “Use Fuel Tax Law.”"]
  -- CA:8702@RTC8702.194138
  | .readCA_8702 =>
    ["Applications for permits shall be made to the board upon forms prescribed by the board."]
  -- CA:8712@RTC8712.19531814
  | .readCA_8712 =>
    ["Applications for permits shall be made to the board upon forms prescribed by the board."]
  -- CA:8733@RTC8733.19531814
  | .readCA_8733 =>
    ["The tax required to be collected by the vendor constitutes a debt owed by the vendor to this State."]
  -- CA:9258@RTC9258.1975807
  | .readCA_9258 =>
    ["On or after January 1, 1976, any person who equips a vehicle with a system using liquefied petroleum gas, compressed natural gas or liquid natural gas to propel the vehicle, or who transfers any vehicle so equipped shall notify the board within 10 days after so equipping or transferring the vehicle."]
  -- CA:9354.5@RTC9354.5.199555535
  | .readCA_9354_5 =>
    ["Notwithstanding any other provision of this part, any person who violates this part with intent to defeat or evade the determination of an amount due required by law to be made is guilty of a felony when the amount of tax liability aggregates twenty-five thousand dollars ($25,000) or more in any 12-consecutive-month period. The determination shall be approved by the executive director or his or her designee. Each offense shall be punished by a fine of not less than five thousand dollars ($5,000) and not more than twenty thousand dollars ($20,000), or imprisonment for 16 months, two years, or three years, or by both the fine and imprisonment in the discretion of the court."]
  -- CA:9504@RTC9504.198154114
  | .readCA_9504 =>
    ["The State Board of Equalization shall adopt the necessary rules and regulations to administer the tax."]
  -- CA:9507@RTC9507.198154114
  | .readCA_9507 =>
    ["The net revenues received by counties and cities from taxes imposed under this part shall be expended only for the purposes authorized by Article XIX of the California Constitution."]
  -- US:2515
  | .readUS_2515 =>
    ["In the case of any taxable gift which is a direct skip (within the meaning of chapter 13), the amount of such gift shall be increased by the amount of any tax imposed on the transferor under chapter 13 with respect to such gift."]
  -- US:139A
  | .readUS_139A =>
    ["Gross income shall not include any special subsidy payment received under section 1860D–22 of the Social Security Act."]
  -- US:139H
  | .readUS_139H =>
    ["Gross income shall not include any interest received from the Federal Government in connection with an action to recover property seized by the Internal Revenue Service pursuant to section 5317(c)(2) of title 31 , United States Code, by reason of a claimed violation of section 5324 of such title."]
  -- US:139I
  | .readUS_139I =>
    ["In the case of an assistance eligible individual (as defined in subsection (a)(3) of section 9501 of the American Rescue Plan Act of 2021), gross income does not include any premium assistance provided under subsection (a)(1) of such section."]
end TaxLaw.SectionDecisionsEnactExciseReimbursementLaw
