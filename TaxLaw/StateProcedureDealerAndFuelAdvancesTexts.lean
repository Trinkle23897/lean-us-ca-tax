import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.StateProcedureDealerAndFuelAdvancesLaw
open Lean

inductive Code where
  | ca6470
  | ca6471
  | ca6471x4
  | ca6471x6
  | ca6472
  | ca6473
  | ca6474
  | ca6476
  | ca6477
  | ca6478
  | ca6479
  | ca7659
  | ca7659x1
  | ca7659x2
  | ca7659x3
  | ca7659x4
  | ca7659x5
  | ca7659x6
  | ca7659x7
  | ca7659x8
  | ca30190
  | ca32260
  | ca40067
  | ca41060
  | ca43170
  | ca45160
  | ca46160
  | ca50112x7
  | ca55050
  | ca60250
  | ca7659x9
  | ca8760
  | ca6479x3
  | ca6479x31
  | ca6479x4
  | ca6479x5
  | ca6701
  | ca38501
  | ca8951
  | ca43102
  | ca45102
  | ca46401
  | ca50108x2
  | ca55022
  | ca6480x7
  | ca32102
  | ca60401
  | ca7486
  | ca32103
  | ca6815
  | ca38565
  | ca8956
  | ca7487
  | ca60406
  | ca30142
  | ca30143
  | ca32104
  | ca30146
  | ca32106
  | ca30144
  | ca32107
  | ca30140
  | ca30140x1
  | ca30141
  | ca30147
  | ca30148
  | ca30149
  | ca30151
  | ca30155
  | ca30156
  | ca30157
  | ca30158
  | ca30159
  | ca32101
  | ca32109
  | ca32110
  | ca32111
  | ca30242
  | ca30241
  | ca32311
  | ca38432
  | ca38431
  | ca43350
  | ca45351
  | ca46301
  | ca50120x1
  | ca55101
  | ca60331
  | ca60330
  | ca7699
  | ca7698
  | ca8827
  | ca8826
  | ca6537
  | ca6536
  | ca30174
  | ca30243
  | ca32312
  | ca38433
  | ca43351
  | ca45352
  | ca46302
  | ca50120x2
  | ca55102
  | ca60332
  | ca7700
  | ca8828
  | ca6538
  | ca30175
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .ca6470 => "6470"
  | .ca6471 => "6471"
  | .ca6471x4 => "6471.4"
  | .ca6471x6 => "6471.6"
  | .ca6472 => "6472"
  | .ca6473 => "6473"
  | .ca6474 => "6474"
  | .ca6476 => "6476"
  | .ca6477 => "6477"
  | .ca6478 => "6478"
  | .ca6479 => "6479"
  | .ca7659 => "7659"
  | .ca7659x1 => "7659.1"
  | .ca7659x2 => "7659.2"
  | .ca7659x3 => "7659.3"
  | .ca7659x4 => "7659.4"
  | .ca7659x5 => "7659.5"
  | .ca7659x6 => "7659.6"
  | .ca7659x7 => "7659.7"
  | .ca7659x8 => "7659.8"
  | .ca30190 => "30190"
  | .ca32260 => "32260"
  | .ca40067 => "40067"
  | .ca41060 => "41060"
  | .ca43170 => "43170"
  | .ca45160 => "45160"
  | .ca46160 => "46160"
  | .ca50112x7 => "50112.7"
  | .ca55050 => "55050"
  | .ca60250 => "60250"
  | .ca7659x9 => "7659.9"
  | .ca8760 => "8760"
  | .ca6479x3 => "6479.3"
  | .ca6479x31 => "6479.31"
  | .ca6479x4 => "6479.4"
  | .ca6479x5 => "6479.5"
  | .ca6701 => "6701"
  | .ca38501 => "38501"
  | .ca8951 => "8951"
  | .ca43102 => "43102"
  | .ca45102 => "45102"
  | .ca46401 => "46401"
  | .ca50108x2 => "50108.2"
  | .ca55022 => "55022"
  | .ca6480x7 => "6480.7"
  | .ca32102 => "32102"
  | .ca60401 => "60401"
  | .ca7486 => "7486"
  | .ca32103 => "32103"
  | .ca6815 => "6815"
  | .ca38565 => "38565"
  | .ca8956 => "8956"
  | .ca7487 => "7487"
  | .ca60406 => "60406"
  | .ca30142 => "30142"
  | .ca30143 => "30143"
  | .ca32104 => "32104"
  | .ca30146 => "30146"
  | .ca32106 => "32106"
  | .ca30144 => "30144"
  | .ca32107 => "32107"
  | .ca30140 => "30140"
  | .ca30140x1 => "30140.1"
  | .ca30141 => "30141"
  | .ca30147 => "30147"
  | .ca30148 => "30148"
  | .ca30149 => "30149"
  | .ca30151 => "30151"
  | .ca30155 => "30155"
  | .ca30156 => "30156"
  | .ca30157 => "30157"
  | .ca30158 => "30158"
  | .ca30159 => "30159"
  | .ca32101 => "32101"
  | .ca32109 => "32109"
  | .ca32110 => "32110"
  | .ca32111 => "32111"
  | .ca30242 => "30242"
  | .ca30241 => "30241"
  | .ca32311 => "32311"
  | .ca38432 => "38432"
  | .ca38431 => "38431"
  | .ca43350 => "43350"
  | .ca45351 => "45351"
  | .ca46301 => "46301"
  | .ca50120x1 => "50120.1"
  | .ca55101 => "55101"
  | .ca60331 => "60331"
  | .ca60330 => "60330"
  | .ca7699 => "7699"
  | .ca7698 => "7698"
  | .ca8827 => "8827"
  | .ca8826 => "8826"
  | .ca6537 => "6537"
  | .ca6536 => "6536"
  | .ca30174 => "30174"
  | .ca30243 => "30243"
  | .ca32312 => "32312"
  | .ca38433 => "38433"
  | .ca43351 => "43351"
  | .ca45352 => "45352"
  | .ca46302 => "46302"
  | .ca50120x2 => "50120.2"
  | .ca55102 => "55102"
  | .ca60332 => "60332"
  | .ca7700 => "7700"
  | .ca8828 => "8828"
  | .ca6538 => "6538"
  | .ca30175 => "30175"

def Code.words : Code → List String
  -- CA:6470@RTC6470.196924
  | .ca6470 =>
    ["The provisions of this article do not apply to persons filing returns for other than quarterly periods. The provisions of this article apply to taxes imposed under ordinances adopted pursuant to Part 1.5 (commencing with Section 7200), Part 1.6 (commencing with Section 7251), or Article 2 (commencing with Section 37021) of Part 17 of this division in the same manner and to the same extent that the provisions of this article apply to taxes imposed under this part."]
  -- CA:6471@RTC6471.2000135151
  | .ca6471 =>
    ["(a) Upon written notification by the board, any person whose estimated measure of tax liability under this part averages seventeen thousand dollars ($17,000) or more per month, as determined by the board, shall, without regard to the measure of tax in any one month, make prepayments as prescribed in this section.",
    "(1) In the first, third, and fourth calendar quarters, the person shall prepay not less than 90 percent of the amount of state and local tax liability for each of the first two monthly periods of each quarterly period.",
    "(2) In the second calendar quarter, the person shall make a first prepayment of 90 percent of the amount of state and local tax liability for the first monthly period of the quarterly period and a second prepayment of either of the following:",
    "(A) Ninety percent of the amount of state and local tax liability for the second monthly period of the quarterly period, plus 90 percent of the amount of state and local tax liability for the first 15 days of the third monthly period of the quarterly period.",
    "(B) Ninety percent of the amount of state and local tax liability for the second monthly period of the quarterly period, plus 50 percent of 90 percent of the amount of state and local tax liability for the second monthly period of the quarterly period.",
    "(b) Persons engaged in their present business during all of the corresponding quarterly period of the preceding year, or persons who are successors to a business that was in operation during all of that quarterly period, may satisfy the above monthly prepayment requirements for the first, third, and fourth calendar quarters by payment of an amount equal to one-third of the measure of tax liability reported on the return or returns filed for that quarterly period of the preceding year multiplied by the state and local tax rate in effect during the month for which the prepayment is made.",
    "These persons may satisfy their prepayment requirements for the second calendar quarter by making a first prepayment of an amount equal to one-third of the measure of tax liability reported, and a second prepayment of an amount equal to one-half of the measure of tax liability reported, on the return or returns filed for that quarterly period of the preceding year multiplied by the state and local tax rate in effect during the month for which the prepayment is made.",
    "Prepayments shall be made during the quarterly periods designated by the board and during each succeeding quarterly period until further notified in writing by the board."]
  -- CA:6471.4@RTC6471.4.20014291
  | .ca6471x4 =>
    ["Any person required to make prepayment pursuant to Article 1.5 (commencing with Section 6480) may not be required to make additional prepayment pursuant to this article, provided that more than 75 percent of the gross receipts of that person are from the retail sale of motor vehicle fuel, diesel fuel, aircraft jet fuel, or any combination of those fuels."]
  -- CA:6471.6@RTC6471.6.20244991
  | .ca6471x6 =>
    ["The department, in its discretion, may relieve any person from the requirement to make prepayments pursuant to Section 6471 if both of the following apply:",
    "(a) The person is a dealer required to pay any sales or use tax, as applicable, to the Department of Motor Vehicles pursuant to Section 6295.",
    "(b) During the prior calendar year, more than 75 percent of the gross receipts of that person are from retail sales of motor vehicles required to be registered under the Vehicle Code, except for a recreational vehicle that is either truck-mounted, permanently towable on the highways without a permit, or a park trailer, as those terms are defined in Section 18010 of the Health and Safety Code."]
  -- CA:6472@RTC6472.2000135152
  | .ca6472 =>
    ["Except in the case of persons required to remit amounts due in accordance with Article 1.2 (commencing with Section 6479.3), for purposes of Section 6471, a prepayment shall be accompanied by a report of the amount of the prepayment in a form prescribed by the board and shall be made to the board as follows:",
    "(a) In the first, third, and fourth calendar quarters, on or before the 24th day next following the end of each of the first two monthly periods of each quarterly period.",
    "(b) In the second calendar quarter, as follows:",
    "(1) The first prepayment on or before the 24th day next following the end of the first monthly period of the quarterly period.",
    "(2) The second prepayment on or before the 24th day of the third monthly period of the quarterly period for the second monthly period and the first 15 days of the third monthly period of the quarterly period."]
  -- CA:6473@RTC6473.19665
  | .ca6473 =>
    ["The amount of the prepayment shall constitute a credit against the amount of the taxes due and payable for the quarterly period in which the prepayment became due."]
  -- CA:6474@RTC6474.1985106125
  | .ca6474 =>
    ["In determining whether a person’s estimated measure of tax liability averages seventeen thousand dollars ($17,000) or more per month for purposes of Section 6471.5, the board may consider tax returns filed pursuant to this part as well as any information in the board’s possession or which may come into its possession."]
  -- CA:6476@RTC6476.19665
  | .ca6476 =>
    ["Any person required to make a prepayment pursuant to Section 6471 who fails to make a timely prepayment but makes such prepayment before the last day of the monthly period following the quarterly period in which the prepayment became due, shall also pay a penalty of 6 percent of the amount of prepayment."]
  -- CA:6477@RTC6477.19994843
  | .ca6477 =>
    ["Any person required to make a prepayment pursuant to Section 6471 or Section 6471.5 who fails to make a prepayment before the last day of the monthly period following the quarterly period in which the prepayment became due and who files a timely return and payment for the quarterly period in which the prepayment became due shall pay a penalty of 6 percent of the amount equal to 90 percent of the tax liability, as prescribed in those sections, for each of the periods during that quarterly period for which a required prepayment was not made."]
  -- CA:6478@RTC6478.20073422
  | .ca6478 =>
    ["(a) If a failure to make a prepayment as described in Section 6477 is due to negligence or intentional disregard of this part or authorized rules and regulations, the penalty shall be 10 percent instead of 6 percent.",
    "(b) If any part of a deficiency in prepayment is due to negligence or intentional disregard of this part or authorized rules and regulations, a penalty of 10 percent of the deficiency shall be paid.",
    "(c) The provisions of this section shall not apply to amounts subject to the provisions of Sections 6484, 6485, 6511, 6514, and 6591.",
    "(d) The 10 percent negligence penalty shall become due and payable and shall be ascertained and determined in the same manner as the deficiency determination under Article 2 (commencing with Section 6481) of this chapter. The provisions of Article 5 (commencing with Section 6561) of this chapter shall be applicable with respect to the finality of the determination and the right to petition for redetermination."]
  -- CA:6479@RTC6479.1974610
  | .ca6479 =>
    ["Notification by the board, provided for in Section 6471, may be served personally or by mail in the manner prescribed in Section 6486 for service of notice of a deficiency determination."]
  -- CA:7659@RTC7659.2000105312
  | .ca7659 =>
    ["The provisions of this article apply to suppliers required to file a supplier’s return pursuant to Section 7651."]
  -- CA:7659.1@RTC7659.1.2000105312
  | .ca7659x1 =>
    ["Upon written notification by the board, any person whose estimated tax liability under this part averages nine hundred thousand dollars ($900,000) or more per month, as determined by the board, shall, without regard to the tax in any one month, make a prepayment as prescribed in this section. The prepayment requirement may be satisfied by making a prepayment of an amount not less than 95 percent of the tax liability for the month to which the prepayment applies or a prepayment not less than 95 percent of the amount of the tax liability reported for the previous month. Prepayments shall be made for the monthly periods designated by the board and during each succeeding monthly period until further notification by the board in writing."]
  -- CA:7659.2@RTC7659.2.200125112
  | .ca7659x2 =>
    ["Except in the case of a person required to remit amounts due in accordance with Article 2.5 (commencing with Section 7659.9), for purposes of Section 7659.1, each prepayment shall be accompanied by a report of the amount of that prepayment in a form prescribed by the board and shall be filed with the board on or before the 15th day following each monthly period together with a remittance payable to the Controller of the amount due."]
  -- CA:7659.3@RTC7659.3.2000105312
  | .ca7659x3 =>
    ["The amount of the prepayment shall constitute a credit against the amount of the taxes due and payable for the monthly period for which the prepayment was made and for each succeeding monthly prepayment or period until the credit is fully utilized."]
  -- CA:7659.4@RTC7659.4.2000105312
  | .ca7659x4 =>
    ["In determining whether a person’s estimated tax liability averages nine hundred thousand dollars ($900,000) or more per month, the board may consider tax returns filed pursuant to this part as well as any information in the board’s possession or which may come into its possession."]
  -- CA:7659.5@RTC7659.5.2000105312
  | .ca7659x5 =>
    ["Any person required to make a prepayment pursuant to Section 7659.1 who fails to make a timely prepayment but makes that prepayment before the last day of the month following the monthly period for which the prepayment was due, shall also pay a penalty of 6 percent of the amount of prepayment."]
  -- CA:7659.6@RTC7659.6.2000105312
  | .ca7659x6 =>
    ["Any person required to make a prepayment pursuant to Section 7659.1 who fails to make a prepayment before the last day of the month following the monthly period for which the prepayment became due and who files a timely return and payment for the monthly period for which the prepayment became due shall pay a penalty of 6 percent of the amount equal to 95 percent of the tax liability for the monthly period for which the required prepayment was not made."]
  -- CA:7659.7@RTC7659.7.200734234
  | .ca7659x7 =>
    ["(a) If the failure to make a prepayment as described in Section 7659.6 is due to negligence or intentional disregard of this part or authorized rules and regulations, the penalty shall be 10 percent, instead of 6 percent.",
    "(b) If any part of a deficiency in prepayment is due to negligence or intentional disregard of this part or authorized rules and regulations, a penalty of 10 percent of the deficiency shall be paid.",
    "(c) The provisions of this section shall not apply to amounts subject to the provisions of Sections 7655, 7660, 7662, 7672, 7673, and 7726.",
    "(d) The 10-percent negligence penalty shall become due and payable and shall be ascertained and determined in the same manner as the deficiency determination under Article 4 (commencing with Section 7670) of this chapter. The provisions of Article 6 (commencing with Section 7710) of this chapter shall be applicable with respect to the finality of the determination and the right of the supplier to petition for redetermination."]
  -- CA:7659.8@RTC7659.8.2000105312
  | .ca7659x8 =>
    ["Notification by the board, provided for in Section 7659.1, may be served personally or by mail in the manner prescribed in Section 7671 for service of notice of a deficiency determination."]
  -- CA:30190@RTC30190.200551910
  | .ca30190 =>
    ["(a) Any person whose estimated tax liability under this part averages twenty thousand dollars ($20,000) or more per month, as determined by the board pursuant to methods of calculation prescribed by the board, shall remit amounts due by an electronic funds transfer under procedures prescribed by the board.",
    "(b) Any person whose estimated tax liability under this part averages less than twenty thousand dollars ($20,000) per month may elect to remit amounts due by electronic funds transfer with the approval of the board.",
    "(c) Any person remitting amounts due pursuant to subdivision (a) or (b) shall perform electronic funds transfer in compliance with the due dates set forth in Article 1 (commencing with Section 30181). Payment is deemed complete on the date the electronic funds transfer is initiated, if settlement to the state’s demand account occurs on or before the banking day following the date the transfer is initiated. If settlement to the state’s demand account does not occur on or before the banking day following the date the transfer is initiated, payment is deemed to occur on the date settlement occurs.",
    "(d) Any person remitting taxes by electronic funds transfer shall, on or before the due date of the remittance, file a return for the preceding reporting period in the form and manner prescribed by the board. Any person who fails to timely file the required return shall pay a penalty of 10 percent of the amount of taxes with respect to the period for which the return is required.",
    "(e) Any person required to remit taxes pursuant to this article who remits those taxes by means other than appropriate electronic funds transfer shall pay a penalty of 10 percent of the taxes incorrectly remitted.",
    "(f) Any person who fails to pay any tax to the state or any amount of tax required to be collected and paid to the state, except amounts of determinations made by the board under Article 3 (commencing with Section 30173) or Article 2 (commencing with Section 30201) or Article 3 (commencing with Section 30221), within the time required shall pay a penalty of 10 percent of the tax or amount of tax, in addition to the tax or amount of tax, plus interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the tax became due and payable to the state until the date of payment.",
    "(g) In determining whether a person’s estimated tax liability averages twenty thousand dollars ($20,000) or more per month, the board may consider tax returns filed pursuant to this part and any other information in the board’s possession.",
    "(h) The penalties imposed by subdivisions (d), (e), and (f) shall be limited to a maximum of 10 percent of the taxes due for any one return. Any person remitting taxes by electronic funds transfer shall be subject to the penalties under this section and not Section 30281.",
    "(i) The board shall promulgate regulations pursuant to Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code for purposes of implementing this section."]
  -- CA:32260@RTC32260.200551912
  | .ca32260 =>
    ["(a) Any person whose estimated tax liability under this part averages twenty thousand dollars ($20,000) or more per month, as determined by the board pursuant to methods of calculation prescribed by the board, shall remit amounts due by an electronic funds transfer under procedures prescribed by the board.",
    "(b) Any person whose estimated tax liability under this part averages less than twenty thousand dollars ($20,000) per month may elect to remit amounts due by electronic funds transfer with the approval of the board.",
    "(c) Any person remitting amounts due pursuant to subdivision (a) or (b) shall perform electronic funds transfer in compliance with the due dates set forth in Article 1 (commencing with Section 32251). Payment is deemed complete on the date the electronic funds transfer is initiated if settlement to the state’s demand account occurs on or before the banking day following the date the transfer is initiated. If settlement to the state’s demand account does not occur on or before the banking day following the date the transfer is initiated, payment is deemed to occur on the date settlement occurs.",
    "(d) Any person remitting taxes by electronic funds transfer shall, on or before the due date of the remittance, file a return for the preceding reporting period in the form and manner prescribed by the board. Any person who fails to timely file the required return shall pay a penalty of 10 percent of the amount of taxes, with respect to the period for which the return is required.",
    "(e) Any person required to remit taxes pursuant to this article who remits those taxes by means other than appropriate electronic funds transfer shall pay a penalty of 10 percent of the taxes incorrectly remitted.",
    "(f) Any person who fails to pay any tax to the state or any amount of tax required to be collected and paid to the state, except amounts of determinations made by the board under Article 2 (commencing with Section 32271) or Article 3 (commencing with Section 32291), within the time required shall pay a penalty of 10 percent of the tax or amount of tax, in addition to the tax or amount of tax, plus interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the tax became due and payable to the state until the date of payment.",
    "(g) In determining whether a person’s estimated tax liability averages twenty thousand dollars ($20,000) or more per month, the board may consider tax returns filed pursuant to this part and any other information in the board’s possession.",
    "(h) The penalties imposed by subdivisions (d), (e), and (f) shall be limited to a maximum of 10 percent of the taxes due for any one return. Any person remitting taxes by electronic funds transfer shall be subject to the penalties under this section and not Section 32252.",
    "(i) The board shall promulgate regulations pursuant to Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code for purposes of implementing this section."]
  -- CA:40067@RTC40067.200551915
  | .ca40067 =>
    ["(a) Any person whose estimated surcharge liability under this part averages twenty thousand dollars ($20,000) or more per month, as determined by the board pursuant to methods of calculation prescribed by the board, shall remit amounts due by an electronic funds transfer under procedures prescribed by the board.",
    "(b) Any person whose estimated surcharge liability under this part averages less than twenty thousand dollars ($20,000) per month may elect to remit amounts due by electronic funds transfer with the approval of the board.",
    "(c) Any person remitting amounts due pursuant to subdivision (a) or (b) shall perform electronic funds transfer in compliance with the due dates set forth in Article 1 (commencing with Section 40051) and Article 2 (commencing with Section 40061). Payment is deemed complete on the date the electronic funds transfer is initiated if settlement to the state’s demand account occurs on or before the banking day following the date the transfer is initiated. If settlement to the state’s demand account does not occur on or before the banking day following the date the transfer is initiated, payment is deemed to occur on the date settlement occurs.",
    "(d) Any person remitting surcharges by electronic funds transfer shall, on or before the due date of the remittance, file a return for the preceding reporting period in the form and manner prescribed by the board. Any person who fails to timely file the required return shall pay a penalty of 10 percent of the amount of the surcharge with respect to the period for which the return is required.",
    "(e) Any person required to remit surcharges pursuant to this article who remits those surcharges by means other than appropriate electronic funds transfer shall pay a penalty of 10 percent of the surcharges incorrectly remitted.",
    "(f) Any person who fails to pay any surcharge to the state or any amount of surcharge required to be collected and paid to the state, except amounts of determinations made by the board under Article 3 (commencing with Section 40071) or Article 4 (commencing with Section 40081), within the time required shall pay a penalty of 10 percent of the surcharge or amount of surcharge, in addition to the surcharge or amount of surcharge, plus interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the surcharge or the amount of surcharge required to be collected became due and payable to the state until the date of payment.",
    "(g) In determining whether a person’s estimated surcharge liability averages twenty thousand dollars ($20,000) or more per month, the board may consider returns filed pursuant to this part and any other information in the board’s possession.",
    "(h) The penalties imposed by subdivisions (d), (e), and (f) shall be limited to a maximum of 10 percent of the surcharge due for any one return. Any person remitting surcharges by electronic funds transfer shall be subject to the penalties under this section and not Section 40101.",
    "(i) The board shall promulgate regulations pursuant to Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code for purposes of implementing this section."]
  -- CA:41060@RTC41060.202143274
  | .ca41060 =>
    ["(a) Any service supplier whose estimated surcharge liability under this part averages twenty thousand dollars ($20,000) or more per month, as determined by the department pursuant to methods of calculation prescribed by the department, shall remit amounts due by an electronic funds transfer under procedures prescribed by the department.",
    "(b) Any service supplier whose estimated surcharge liability under this part averages less than twenty thousand dollars ($20,000) per month may elect to remit amounts due by electronic funds transfer with the approval of the department.",
    "(c) Any service supplier remitting amounts due pursuant to subdivision (a) or (b) shall perform electronic funds transfer in compliance with the due dates set forth in Article 1 (commencing with Section 41050). Payment is deemed complete on the date the electronic funds transfer is initiated if settlement to the state’s demand account occurs on or before the banking day following the date the transfer is initiated. If settlement to the state’s demand account does not occur on or before the banking day following the date the transfer is initiated, payment is deemed to occur on the date settlement occurs.",
    "(d) Any person remitting surcharges by electronic funds transfer shall, on or before the due date of the remittance, file a return for the preceding reporting period in the form and manner prescribed by the department. Any person who fails to timely file the required return shall pay a penalty of 10 percent of the amount of the surcharges with respect to the period for which the return is required.",
    "(e) Any person required to remit surcharges pursuant to this article who remits those surcharges by means other than appropriate electronic funds transfer shall pay a penalty of 10 percent of the surcharges incorrectly remitted.",
    "(f) Any person who fails to pay any surcharge to the state or any amount of surcharge required to be collected and paid to the state, except amounts of determinations made by the department under Article 3 (commencing with Section 41070) or Article 4 (commencing with Section 41080), within the time required shall pay a penalty of 10 percent of the surcharge or amount of surcharge, in addition to the surcharge or amount of surcharge, plus interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the surcharge or the amount of surcharge required to be collected became due and payable to the state until the date of payment.",
    "(g) In determining whether a service supplier’s estimated surcharge liability averages twenty thousand dollars ($20,000) or more per month, the department may consider returns filed pursuant to this part and any other information in the department’s possession.",
    "(h) The penalties imposed by subdivisions (d), (e), and (f) shall be limited to a maximum of 10 percent of the surcharges due for any one return. Any person remitting surcharges by electronic funds transfer shall be subject to the penalties under this section and not Section 41095.",
    "(i) The department shall promulgate regulations pursuant to Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code for purposes of implementing this section."]
  -- CA:43170@RTC43170.20266211
  | .ca43170 =>
    ["(a) Any person whose estimated tax liability under this part averages twenty thousand dollars ($20,000) or more per month, as determined by the California Department of Tax and Fee Administration pursuant to methods of calculation prescribed by the California Department of Tax and Fee Administration, shall remit amounts due by an electronic funds transfer under procedures prescribed by the California Department of Tax and Fee Administration.",
    "(b) Any person whose estimated tax liability under this part averages less than twenty thousand dollars ($20,000) per month may elect to remit amounts due by electronic funds transfer with the approval of the California Department of Tax and Fee Administration.",
    "(c) Any person remitting amounts due pursuant to subdivision (a) or (b) shall perform electronic funds transfer in compliance with the due dates set forth in Article 1 (commencing with Section 43151). Payment is deemed complete on the date the electronic funds transfer is initiated if settlement to the state’s demand account occurs on or before the banking day following the date the transfer is initiated. If settlement to the state’s demand account does not occur on or before the banking day following the date the transfer is initiated, payment is deemed to occur on the date settlement occurs.",
    "(d) Any person remitting taxes by electronic funds transfer shall, on or before the due date of the remittance, file a return for the preceding reporting period in the form and manner prescribed by the California Department of Tax and Fee Administration. Any person who fails to timely file the required return shall pay a penalty of 10 percent of the amount of taxes, exclusive of previously remitted installments, with respect to the period for which the return is required.",
    "(e) Any person required to remit taxes pursuant to this article who remits those taxes by means other than appropriate electronic funds transfer shall pay a penalty of 10 percent of the taxes incorrectly remitted.",
    "(f) Any person who fails to pay any tax to the state or any amount of tax, installment, or prepayment required to be collected and paid to the state, except amounts of determinations made by the California Department of Tax and Fee Administration under Article 2 (commencing with Section 43201), within the time required shall pay a penalty of 10 percent of the tax or amount of tax, in addition to the tax or amount of tax, plus interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the tax or amount of tax required to be collected became due and payable to the state until the date of payment.",
    "(g) In determining whether a person’s estimated tax liability averages twenty thousand dollars ($20,000) or more per month, the California Department of Tax and Fee Administration may consider tax returns filed pursuant to this part and any other information in the California Department of Tax and Fee Administration’s possession.",
    "(h) (1) The penalties imposed by subdivisions (d), (e), and (f) shall be limited to a maximum of 10 percent of the taxes due for any one return, installment, or prepayment. Any person remitting taxes by electronic funds transfer shall be subject to the penalties under this section and not Section 43155.",
    "(2) Notwithstanding paragraph (1), any person remitting fees imposed pursuant to Section 25205.5 or former Section 25205.5.2 of the Health and Safety Code by electronic funds transfer is subject to the penalties imposed by this section and the penalties imposed by Section 43155.01.",
    "(i) The California Department of Tax and Fee Administration shall promulgate regulations pursuant to Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code for purposes of implementing this section."]
  -- CA:45160@RTC45160.200551918
  | .ca45160 =>
    ["(a) Any person whose estimated fee liability under this part averages twenty thousand dollars ($20,000) or more per month, as determined by the board pursuant to methods of calculation prescribed by the board, shall remit amounts due by an electronic funds transfer under procedures prescribed by the board.",
    "(b) Any person whose estimated fee liability under this part averages less than twenty thousand dollars ($20,000) per month may elect to remit amounts due by electronic funds transfer with the approval of the board.",
    "(c) Any person remitting amounts due pursuant to subdivision (a) or (b) shall perform electronic funds transfer in compliance with the due dates set forth in Article 1 (commencing with Section 45151). Payment is deemed complete on the date the electronic funds transfer is initiated if settlement to the state’s demand account occurs on or before the banking day following the date the transfer is initiated. If settlement to the state’s demand account does not occur on or before the banking day following the date the transfer is initiated, payment is deemed to occur on the date settlement occurs.",
    "(d) Any person remitting fees by electronic funds transfer shall, on or before the due date of the remittance, file a return for the preceding reporting period in the form and manner prescribed by the board. Any person who fails to timely file the required return shall pay a penalty of 10 percent of the amount of fees with respect to the period for which the return is required.",
    "(e) Any person required to remit fees pursuant to this article who remits those fees by means other than appropriate electronic funds transfer shall pay a penalty of 10 percent of the fees incorrectly remitted.",
    "(f) Any person who fails to pay any fee to the state or any amount of fee required to be collected and paid to the state, except amounts of determinations made by the board under Article 2 (commencing with Section 45201), within the time required shall pay a penalty of 10 percent of the fee or amount of fee, in addition to the fee or amount of fee, plus interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the fee became due and payable to the state until the date of payment.",
    "(g) In determining whether a person’s estimated fee liability averages twenty thousand dollars ($20,000) or more per month, the board may consider returns filed pursuant to this part and any other information in the board’s possession.",
    "(h) The penalties imposed by subdivisions (d), (e), and (f) shall be limited to a maximum of 10 percent of the fees due for any one return. Any person remitting fees by electronic funds transfer shall be subject to the penalties under this section and not Section 45153.",
    "(i) The board shall promulgate regulations pursuant to Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code for purposes of implementing this section."]
  -- CA:46160@RTC46160.200551919
  | .ca46160 =>
    ["(a) Any person whose estimated fee liability under this part averages twenty thousand dollars ($20,000) or more per month, as determined by the board pursuant to methods of calculation prescribed by the board, shall remit amounts due by an electronic funds transfer under procedures prescribed by the board.",
    "(b) Any person whose estimated fee liability under this part averages less than twenty thousand dollars ($20,000) per month may elect to remit amounts due by electronic funds transfer with the approval of the board.",
    "(c) Any person remitting amounts due pursuant to subdivision (a) or (b) shall perform electronic funds transfer in compliance with the due dates set forth in Article 1 (commencing with Section 46151). Payment is deemed complete on the date the electronic funds transfer is initiated if settlement to the state’s demand account occurs on or before the banking day following the date the transfer is initiated. If settlement to the state’s demand account does not occur on or before the banking day following the date the transfer is initiated, payment is deemed to occur on the date settlement occurs.",
    "(d) Any person remitting fees by electronic funds transfer shall, on or before the due date of the remittance, file a return for the preceding reporting period in the form and manner prescribed by the board. Any person who fails to timely file the required return shall pay a penalty of 10 percent of the amount of fees with respect to the period for which the return is required.",
    "(e) Any person required to remit fees pursuant to this article who remits those fees by means other than appropriate electronic funds transfer shall pay a penalty of 10 percent of the fees incorrectly remitted.",
    "(f) Any person who fails to pay any fee to the state or any amount of fee required to be collected and paid to the state, except amounts of determinations made by the board under Article 2 (commencing with Section 46201) or Article 3, (commencing with Section 46251), within the time required shall pay a penalty of 10 percent of the fee or amount of fee, in addition to the fee or amount of fee, plus interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the fee or the amount of fee required to be collected became due and payable to the state until the date of payment.",
    "(g) In determining whether a person’s estimated fee liability averages twenty thousand dollars ($20,000) or more per month, the board may consider returns filed pursuant to this part and any other information in the board’s possession.",
    "(h) The penalties imposed by subdivisions (d), (e), and (f) shall be limited to a maximum of 10 percent of the fees due for any one return. Any person remitting fees by electronic funds transfer shall be subject to the penalties under this section and not Section 46154.",
    "(i) The board shall promulgate regulations pursuant to Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code for purposes of implementing this section."]
  -- CA:50112.7@RTC50112.7.200551920
  | .ca50112x7 =>
    ["(a) Any person whose estimated fee liability under this part averages twenty thousand dollars ($20,000) or more per month, as determined by the board pursuant to methods of calculation prescribed by the board, shall remit amounts due by an electronic funds transfer under procedures prescribed by the board.",
    "(b) Any person whose estimated fee liability under this part averages less than twenty thousand dollars ($20,000) per month may elect to remit amounts due by electronic funds transfer with the approval of the board.",
    "(c) Any person remitting amounts due pursuant to subdivision (a) or (b) shall perform electronic funds transfer in compliance with the due dates set forth in Article 1 (commencing with Section 50109). Payment is deemed complete on the date the electronic funds transfer is initiated, if settlement to the state’s demand account occurs on or before the banking day following the date the transfer is initiated. If settlement to the state’s demand account does not occur on or before the banking day following the date the transfer is initiated, payment is deemed to occur on the date settlement occurs.",
    "(d) Any person remitting fees by electronic funds transfer shall, on or before the due date of the remittance, file a return for the preceding reporting period in the form and manner prescribed by the board. Any person who fails to timely file the required return shall pay a penalty of 10 percent of the amount of fees, with respect to the period for which the return is required.",
    "(e) Any person required to remit fees pursuant to this article who remits those fees by means other than appropriate electronic funds transfer shall pay a penalty of 10 percent of the fees incorrectly remitted.",
    "(f) Any person who fails to pay any fee to the state or any amount of fee required to be paid to the state, except amounts of determinations made by the board under Article 2 (commencing with Section 50113) within the time required shall pay a penalty of 10 percent of the fee or amount of fee, in addition to the fee or amount of fee, plus interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the fee or the amount of fee required to be paid became due and payable to the state until the date of payment.",
    "(g) In determining whether a person’s estimated fee liability averages twenty thousand dollars ($20,000) or more per month, the board may consider returns filed pursuant to this part and any other information in the board’s possession.",
    "(h) The penalties imposed by subdivisions (d), (e), and (f) shall be limited to a maximum of 10 percent of the fees due for any one return. Any person remitting fees by electronic funds transfer shall be subject to the penalties under this section and not Section 50112.",
    "(i) The board shall promulgate regulations pursuant to Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code for purposes of implementing this section."]
  -- CA:55050@RTC55050.200551921
  | .ca55050 =>
    ["(a) Any person whose estimated fee liability under this part averages twenty thousand dollars ($20,000) or more per month, as determined by the board pursuant to methods of calculation prescribed by the board, shall remit amounts due by an electronic funds transfer under procedures prescribed by the board.",
    "(b) Any person whose estimated fee liability under this part averages less than twenty thousand dollars ($20,000) per month may elect to remit amounts due by electronic funds transfer with the approval of the board.",
    "(c) Any person remitting amounts due pursuant to subdivision (a) or (b) shall perform electronic funds transfer in compliance with the due dates prescribed for the payment of the fee. Payment is deemed complete on the date the electronic funds transfer is initiated if settlement to the state’s demand account occurs on or before the banking day following the date the transfer is initiated. If settlement to the state’s demand account does not occur on or before the banking day following the date the transfer is initiated, payment is deemed to occur on the date settlement occurs.",
    "(d) Any person remitting fees by electronic funds transfer shall, on or before the due date of the remittance, file a return for the preceding reporting period in the form and manner prescribed by the board. Any person who fails to timely file the required return shall pay a penalty of 10 percent of the amount of fees, exclusive of prepayments, with respect to the period for which the return is required.",
    "(e) Any person required to remit fees pursuant to this article who remits those fees by means other than appropriate electronic funds transfer shall pay a penalty of 10 percent of the fees incorrectly remitted.",
    "(f) Any person who fails to pay any fee to the state or any amount of fee required to be collected and paid to the state, except amounts of determinations made by the board under Article 2 (commencing with Section 55061) within the time required shall pay a penalty of 10 percent of the fee or amount of fee, in addition to the fee or amount of fee, plus interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the fee or the amount of fee required to be collected became due and payable to the state until the date of payment.",
    "(g) In determining whether a person’s estimated fee liability averages twenty thousand dollars ($20,000) or more per month, the board may consider returns filed pursuant to this part and any other information in the board’s possession.",
    "(h) The penalties imposed by subdivisions (d), (e), and (f) shall be limited to a maximum of 10 percent of the fees due, exclusive of prepayments, for any one return. Any person remitting fees by electronic funds transfer shall be subject to the penalties under this section and not Section 55042.",
    "(i) The board shall promulgate regulations pursuant to Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code for purposes of implementing this section."]
  -- CA:60250@RTC60250.200551923
  | .ca60250 =>
    ["(a) Any person whose estimated tax liability under this part averages twenty thousand dollars ($20,000) or more per month, as determined by the board pursuant to methods of calculation prescribed by the board, shall remit amounts due by an electronic funds transfer under procedures prescribed by the board.",
    "(b) Any person whose estimated tax liability under this part averages less than twenty thousand dollars ($20,000) per month may elect to remit amounts due by electronic funds transfer with the approval of the board.",
    "(c) Any person remitting amounts due pursuant to subdivision (a) or (b) shall perform electronic funds transfer in compliance with the due dates set forth in Article 1 (commencing with Section 60201). Payment is deemed complete on the date the electronic funds transfer is initiated if settlement to the state’s demand account occurs on or before the banking day following the date the transfer is initiated. If settlement to the state’s demand account does not occur on or before the banking day following the date the transfer is initiated, payment is deemed to occur on the date settlement occurs.",
    "(d) Any person remitting taxes by electronic funds transfer shall, on or before the due date of the remittance, file a return for the preceding reporting period in the form and manner prescribed by the board. Any person who fails to timely file the required return shall pay a penalty of 10 percent of the amount of taxes with respect to the period for which the return is required.",
    "(e) Any person required to remit taxes pursuant to this article who remits those taxes by means other than appropriate electronic funds transfer shall pay a penalty of 10 percent of the taxes incorrectly remitted.",
    "(f) Any person who fails to pay any tax to the state or any amount of tax required to be collected and paid to the state, except amounts of determinations made by the board under Article 2 (commencing with Section 60301) or Article 3 (commencing with Section 60310), within the time required shall pay a penalty of 10 percent of the tax or amount of tax, in addition to the tax or amount of tax, plus interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the tax became due and payable to the state until the date of payment.",
    "(g) In determining whether a person’s estimated tax liability averages twenty thousand dollars ($20,000) or more per month, the board may consider tax returns filed pursuant to this part and any other information in the board’s possession.",
    "(h) The penalties imposed by subdivisions (d), (e), and (f) shall be limited to a maximum of 10 percent of the taxes due for any one return. Any person remitting taxes by electronic funds transfer shall be subject to the penalties under this section and not Section 60207.",
    "(i) The board shall promulgate regulations pursuant to Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code for purposes of implementing this section."]
  -- CA:7659.9@RTC7659.9.20055192
  | .ca7659x9 =>
    ["(a) Any person whose estimated tax liability under this part averages twenty thousand dollars ($20,000) or more per month, as determined by the board pursuant to methods of calculation prescribed by the board, shall remit amounts due by an electronic funds transfer under procedures prescribed by the board.",
    "(b) Any person whose estimated tax liability under this part averages less than twenty thousand dollars ($20,000) per month may elect to remit amounts due by electronic funds transfer with the approval of the board.",
    "(c) Any person remitting amounts due pursuant to subdivision (a) or (b) shall perform an electronic funds transfer in compliance with the due dates set forth in Article 1 (commencing with Section 7651) and Article 1.1 (commencing with Section 7659). Payment is deemed complete on the date the electronic funds transfer is initiated, if settlement to the state’s demand account occurs on or before the banking day following the date the transfer is initiated. If settlement to the state’s demand account does not occur on or before the banking day following the date the transfer is initiated, payment is deemed to occur on the date settlement occurs.",
    "(d) Any person remitting taxes by electronic funds transfer shall, on or before the due date of the remittance, file a return for the preceding reporting period in the form and manner prescribed by the board. Any person who fails to timely file the required return shall pay a penalty of 10 percent of the amount of taxes, exclusive of prepayments, with respect to the period for which the return is required.",
    "(e) (1) Except as provided in paragraph (2), any person required to remit taxes pursuant to this article who remits those taxes by means other than appropriate electronic funds transfer shall pay a penalty of 10 percent of the taxes incorrectly remitted.",
    "(2) A person required to remit prepayments pursuant to this article who remits a prepayment by means other than an appropriate electronic funds transfer shall pay a penalty of 6 percent of the prepayment incorrectly remitted.",
    "(f) Except as provided by Sections 7659.5 and 7659.6, any person who fails to pay any tax to the state or any amount of tax required to be paid to the state, except amounts of determinations made by the board under Article 2 (commencing with Section 7660) or Article 2.5 (commencing with Section 7670), within the time required shall pay a penalty of 10 percent of the tax or amount of tax, in addition to the tax or amount of tax, plus interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the tax or the amount of tax required to be paid became due and payable to the state until the date of payment.",
    "(g) In determining whether a person’s estimated tax liability averages twenty thousand dollars ($20,000) or more per month, the board may consider tax returns filed pursuant to this part and any other information in the board’s possession.",
    "(h) Except as provided in subdivision (i), the penalties imposed by subdivisions (d), (e), and (f) shall be limited to a maximum of 10 percent of the taxes due, exclusive of prepayments, for any one return. Any person remitting taxes by electronic funds transfer shall be subject to the penalties under this section and not Section 7655.",
    "(i) The penalties imposed with respect to paragraph (2) of subdivision (e) and Sections 7659.5 and 7659.6 shall be limited to a maximum of 6 percent of the prepayment amount.",
    "(j) The board shall promulgate regulations pursuant to Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code for purposes of implementing this section."]
  -- CA:8760@RTC8760.20055193
  | .ca8760 =>
    ["(a) Any person whose estimated tax liability under this part averages twenty thousand dollars ($20,000) or more per month, as determined by the board pursuant to methods of calculation prescribed by the board, shall remit amounts due by an electronic funds transfer under procedures prescribed by the board.",
    "(b) Any person whose estimated tax liability under this part averages less than twenty thousand dollars ($20,000) per month may elect to remit amounts due by electronic funds transfer with the approval of the board.",
    "(c) Any person remitting amounts due pursuant to subdivision (a) or (b) shall perform electronic funds transfer in compliance with the due dates set forth in Article 1 (commencing with Section 8751). Payment is deemed complete on the date the electronic funds transfer is initiated, if settlement to the state’s demand account occurs on or before the banking day following the date the transfer is initiated. If settlement to the state’s demand account does not occur on or before the banking day following the date the transfer is initiated, payment is deemed to occur on the date settlement occurs.",
    "(d) Any person remitting taxes by electronic funds transfer shall, on or before the due date of the remittance, file a return for the preceding reporting period in the form and manner prescribed by the board. Any person who fails to timely file the required return shall pay a penalty of 10 percent of the amount of taxes with respect to the period for which the return is required.",
    "(e) Any person required to remit taxes pursuant to this article who remits those taxes by means other than appropriate electronic funds transfer shall pay a penalty of 10 percent of the taxes incorrectly remitted.",
    "(f) Any person who fails to pay any tax to the state or any amount of tax required to be collected and paid to the state, except amounts of determinations made by the board under Article 2 (commencing with Section 8776) or Article 3 (commencing with Section 8801), within the time required shall pay a penalty of 10 percent of the tax or amount of tax, in addition to the tax or amount of tax, plus interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the tax became due and payable to the state until the date of payment.",
    "(g) In determining whether a person’s estimated tax liability averages twenty thousand dollars ($20,000) or more per month, the board may consider tax returns filed pursuant to this part and any other information in the board’s possession.",
    "(h) The penalties imposed by subdivisions (d), (e), and (f) shall be limited to a maximum of 10 percent of the taxes due for any one return. Any person remitting taxes by electronic funds transfer shall be subject to the penalties under this section and not Section 8876.",
    "(i) The board shall promulgate regulations pursuant to Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code for purposes of implementing this section."]
  -- CA:6479.3@RTC6479.3.20225613
  | .ca6479x3 =>
    ["(a) Except as provided in subdivision (k), any person whose estimated tax liability under this part averages ten thousand dollars ($10,000) or more per month, as determined by the department pursuant to methods of calculation prescribed by the department, shall remit amounts due by an electronic funds transfer under procedures prescribed by the department. Any person who collects use tax on a voluntary basis is not required to remit amounts due by electronic funds transfer.",
    "(b) Any person whose estimated tax liability under this part averages less than ten thousand dollars ($10,000) per month or any person who voluntarily collects use tax may elect to remit amounts due by electronic funds transfer with the approval of the department.",
    "(c) Any person remitting amounts due pursuant to subdivision (a) or (b) shall perform electronic funds transfer in compliance with the due dates set forth in Article 1 (commencing with Section 6451) and Article 1.1 (commencing with Section 6470). Payment is deemed complete on the date the electronic funds transfer is initiated, if settlement to the state’s demand account occurs on or before the banking day following the date the transfer is initiated. If settlement to the state’s demand account does not occur on or before the banking day following the date the transfer is initiated, payment is deemed to occur on the date settlement occurs.",
    "(d) Any person remitting taxes by electronic funds transfer shall, on or before the due date of the remittance, file a return for the preceding reporting period in the form and manner prescribed by the department. Any person who fails to timely file the required return shall pay a penalty of 10 percent of the amount of taxes, exclusive of prepayments, with respect to the period for which the return is required.",
    "(e) (1) Except as provided in paragraph (2), any person required to remit taxes pursuant to this article who remits those taxes by means other than appropriate electronic funds transfer shall pay a penalty of 10 percent of the taxes incorrectly remitted.",
    "(2) A person required to remit prepayments pursuant to this article who remits a prepayment by means other than an appropriate electronic funds transfer shall pay a penalty of 6 percent of the prepayment amount incorrectly remitted.",
    "(f) Except as provided in Sections 6476 and 6477, any person who fails to pay any tax to the state or any amount of tax required to be collected and paid to the state, except amounts of determinations made by the department under Article 2 (commencing with Section 6481) or Article 3 (commencing with Section 6511), within the time required shall pay a penalty of 10 percent of the tax or amount of tax, in addition to the tax or amount of tax, plus interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the tax or the amount of tax required to be collected became due and payable to the state until the date of payment.",
    "(g) In determining whether a person’s estimated tax liability averages ten thousand dollars ($10,000) or more per month, the department may consider tax returns filed pursuant to this part and any other information in the department’s possession.",
    "(h) Except as provided in subdivision (i), the penalties imposed by subdivisions (d), (e), and (f) shall be limited to a maximum of 10 percent of the taxes due, exclusive of prepayments, for any one return. Any person remitting taxes by electronic funds transfer shall be subject to the penalties under this section and not Section 6591.",
    "(i) The penalties imposed with respect to paragraph (2) of subdivision (e) and Sections 6476 and 6477 shall be limited to a maximum of 6 percent of the prepayment amount.",
    "(j) The department shall promulgate regulations pursuant to Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code for purposes of implementing this section.",
    "(k) (1) On and after January 1, 2022, a person licensed to engage in commercial cannabis activity under Division 10 (commencing with Section 26000) of the Business and Professions Code, may remit amounts due by a means other than electronic funds transfer, if the department deems it necessary to facilitate collection of amounts due.",
    "(2) A person licensed to engage in commercial cannabis activity under Division 10 (commencing with Section 26000) of the Business and Professions Code that failed to remit amounts due by means of electronic funds transfer on and after January 1, 2022, and before January 1, 2023, is not subject to or is relieved of any of the penalties imposed by this section for that failure."]
  -- CA:6479.31@RTC6479.31.20009235
  | .ca6479x31 =>
    ["(a) Any return, declaration, statement, or other document required to be made under this part that is filed using electronic media shall be filed and authenticated pursuant to any method or form the board may prescribe.",
    "(b) Notwithstanding any other law, any return, declaration, statement, or other document otherwise required to be signed that is filed by the taxpayer using electronic media in a form as required by the board shall be deemed to be a signed, valid original document, including upon reproduction to paper form by the board.",
    "(c) Electronic media includes, but is not limited to, computer modem, magnetic media, optical disk, facsimile machine, or telephone.",
    "(d) Payment is deemed timely for electronically filed returns if the transmission is completed on or before the due date of the return."]
  -- CA:6479.4@RTC6479.4.19914734
  | .ca6479x4 =>
    ["If the board finds that a person’s failure to make payment by an appropriate electronic funds transfer in accordance with board procedures is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and in the absence of willful neglect, that person shall be relieved of the penalty provided in subdivision (e) of Section 6479.3."]
  -- CA:6479.5@RTC6479.5.19914734
  | .ca6479x5 =>
    ["(a) “Electronic funds transfer” means any transfer of funds, other than a transaction originated by check, draft, or similar paper instrument, that is initiated through an electronic terminal, telephonic instrument, or computer or magnetic tape, so as to order, instruct, or authorize a financial institution to debit or credit an account. Electronic funds transfers shall be accomplished by an automated clearinghouse debit, an automated clearinghouse credit, or by Federal Reserve Wire Transfer (Fedwire).",
    "(b) “Automated clearinghouse” means any federal reserve bank, or an organization established in agreement with the National Automated Clearing House Association, that operates as a clearinghouse for transmitting or receiving entries between banks or bank accounts and which authorizes an electronic transfer of funds between these banks or bank accounts.",
    "(c) “Automated clearinghouse debit” means a transaction in which the state, through its designated depository bank, originates an automated clearinghouse transaction debiting the person’s bank account and crediting the state’s bank account for the amount of tax. Banking costs incurred for the automated clearinghouse debit transaction shall be paid by the state.",
    "(d) “Automated clearinghouse credit” means an automated clearinghouse transaction in which the person through his or her own bank, originates an entry crediting the state’s bank account and debiting his or her own bank account. Banking costs incurred for the automated clearinghouse credit transaction charged to the state shall be paid by the person originating the credit.",
    "(e) “Fedwire transfer” means any transaction originated by a person and utilizing the national electronic payment system to transfer funds through the federal reserve banks, when that person debits his or her own bank account and credits the state’s bank account. Electronic funds transfers pursuant to Section 6479.3 may be made by Fedwire only if payment cannot, for good cause, be made according to subdivision (a), and the use of Fedwire is preapproved by the board. Banking costs incurred for the Fedwire transaction charged to the person and to the state shall be paid by the person originating the transaction."]
  -- CA:6701@RTC6701.202449914
  | .ca6701 =>
    ["The department, whenever it deems it necessary to ensure compliance with this part, may require any person subject thereto, to place with it any security that the department may determine. Any security in the form of cash, government bonds, or insured deposits in banks or savings and loan institutions shall be held by the department in trust to be used solely in the manner provided by this section and Section 6815. The amount of the security shall be fixed by the department but, except as noted below, shall not be greater than twice the estimated average liability of persons filing returns for quarterly periods or three times the estimated average liability of persons required to file returns for monthly periods, determined in the manner that the department deems proper, or fifty thousand dollars ($50,000), whichever amount is the lesser. In case of a person who, pursuant to Section 6070 of this part, has been given notice of hearing to show cause why their permit or permits should not be revoked, or a person whose permit or permits has been revoked or suspended, the amount of the security shall not be greater than three times the average liability of persons filing returns for quarterly periods or five times the average liability of persons required to file returns for monthly periods, or fifty thousand dollars ($50,000), whichever amount is the lesser. The limitations herein provided apply regardless of the type of security placed with the department. The amount of the security may be increased or decreased by the department subject to the limitations herein provided. Security held by the department shall be released after a three-year period in which the person has filed all returns and paid all tax to the state or any amount of tax required to be collected and paid to the state within the time required. The department may sell the security at public auction if it becomes necessary to do so in order to recover any tax or any amount required to be collected, interest, or penalty due. Notice of the sale may be served upon the person who placed the security in the manner prescribed for service of a notice of a deficiency determination. Upon any sale, any surplus above the amounts due shall be returned to the person who placed the security."]
  -- CA:38501@RTC38501.202449962
  | .ca38501 =>
    ["The department, whenever it deems it necessary to ensure compliance with this part, may require any person subject thereto, to place with it such security as the department may determine. Any security in the form of cash, government bonds, or insured deposits in banks or savings and loan institutions shall be held by the department in trust to be used solely in the manner provided by this section and Section 38565. The amount of the security shall be fixed by the department but, except as noted below, shall not be greater than twice the estimated average liability of persons filing returns for quarterly periods or three times the estimated average liability of persons required to file returns for monthly periods, determined in such manner as the department deems proper, or ten thousand dollars ($10,000), whichever amount is the lesser. The limitations herein provided apply regardless of the type of security placed with the department. The amount of the security may be increased or decreased by the department subject to the limitations herein provided. The department may sell the security at public auction if it becomes necessary to do so in order to recover any tax or any amount required to be collected, interest, or penalty due. Notice of the sale may be served upon the person who placed the security in the manner prescribed for service of a notice of a deficiency determination. Security in the form of a bearer bond issued by the United States or the State of California which has a prevailing market price may, however, be sold by the department at private sale at a price not lower than the prevailing market price thereof. Upon any sale any surplus above the amounts due shall be returned to the person who placed the security."]
  -- CA:8951@RTC8951.202449930
  | .ca8951 =>
    ["The department, whenever it deems it necessary to ensure compliance with this part or any rule or regulation adopted under this part, may require any user or vendor to deposit with it any security that it may determine. Any security in the form of cash, government bonds, or insured deposits in banks and savings and loan institutions shall be held by the department in trust to be used solely in the manner provided for by this section and Section 8956. The department may sell the security at public sale if it becomes necessary in order to recover any amount due under this part. Notice of the sale may be served upon the person who deposited the security in the manner prescribed for service of notice of a deficiency determination. Upon any sale, any surplus above the amount due shall be returned to the person who deposited the security."]
  -- CA:43102@RTC43102.199490314
  | .ca43102 =>
    ["The board, whenever it deems it necessary to ensure compliance with this part, may require any person subject to this part to place with it any security that the board determines to be reasonable, taking into account the circumstances of that person. Any security in the form of cash, government bonds, or insured deposits in banks or savings and loan institutions shall be held by the board in trust to be used solely in the manner provided by this section. The board may sell the security at public auction if it becomes necessary to do so in order to recover any tax or any amount required to be collected, including any interest or penalty due. Notice of the sale shall be served upon the person who placed the security personally or by mail. If service is made by mail, service shall be addressed to the person at his or her address as it appears in the records of the board. Service shall be made at least 30 days prior to the sale in the case of personal service, and at least 40 days prior to the sale in the case of service by mail. Upon any sale, any surplus above the amounts due shall be returned to the person who placed the security."]
  -- CA:45102@RTC45102.199490316
  | .ca45102 =>
    ["The board, whenever it deems it necessary to ensure compliance with this part, may require any person subject to this part to place with it any security that the board determines to be reasonable, taking into account the circumstances of that person. Any security in the form of cash, government bonds, or insured deposits in banks or savings and loan institutions shall be held by the board in trust to be used solely in the manner provided by this section. The board may sell the security at public auction if it becomes necessary to do so in order to recover any fee or any amount required to be collected, including any interest or penalty due. Notice of the sale shall be served upon the person who placed the security personally or by mail.",
    "If service is made by mail, the notice shall be addressed to the person at his or her address as it appears in the records of the board. Service shall be made at least 30 days prior to the sale in the case of personal service, and at least 40 days prior to the sale in the case of service by mail. Upon any sale, any surplus above the amounts due shall be returned to the person who placed the security."]
  -- CA:46401@RTC46401.19913006
  | .ca46401 =>
    ["(a) The board, whenever it determines it to be necessary to ensure compliance with this part, may require any person subject to this part to place with it such security as the board may determine to be reasonable, taking into account the circumstances of that person. Any security in the form of cash, government bonds, or insured deposits in banks or savings and loan institutions shall be held by the board in trust to be used solely in the manner provided by this section. The board may sell the security at public auction if it becomes necessary to do so in order to recover any fee or any amount required to be collected, including any interest or penalty due. Notice of the sale shall be served upon the person who placed the security personally or by mail.",
    "(b) If service is made by mail, service shall be addressed to the person at his or her address as it appears in the records of the board. Service shall be made at least 30 days prior to the sale in the case of personal service, and at least 40 days prior to the sale in the case of service by mail. Security in the form of a bearer bond issued by the United States or the State of California which has a prevailing market price may, however, be sold by the board at private sale at a price not lower than the prevailing market price thereof. Upon any sale, any surplus above the amounts due shall be returned to the person who placed the security."]
  -- CA:50108.2@RTC50108.2.199490317
  | .ca50108x2 =>
    ["(a) The board, whenever it determines it to be necessary to ensure compliance with this part, may require any person subject to this part to place with it any security that the board determines to be reasonable, taking into account the circumstances of that person. Any security in the form of cash, government bonds, or insured deposits in banks or savings and loan institutions shall be held by the board in trust to be used solely in the manner provided by this section. The board may sell the security at a public auction if it becomes necessary to do so in order to recover any fee or any amount required to be collected, including any interest or penalty due.",
    "(b) Notice of the sale authorized in subdivision (a) shall be served upon the person who placed the security personally or by mail. If service is made by mail, the notice shall be addressed to the person at his or her address as it appears in the records of the board. Service shall be made at least 30 days prior to the sale in the case of personal service, and at least 40 days prior to the sale in the case of service by mail. Upon any sale, any surplus above the amounts due shall be returned to the person who placed the security."]
  -- CA:55022@RTC55022.199490318
  | .ca55022 =>
    ["The board, whenever it deems necessary to ensure compliance with this part, may require any person subject to this part to place with it any security that the board determines to be reasonable, taking into account the circumstances of that person. The board may sell the security at public auction if it becomes necessary to do so in order to recover any fee or any amount required to be collected, including any interest or penalty due. Notice of the sale shall be served upon the person who placed the security personally or by mail.",
    "If service is made by mail, the notice shall be addressed to the person at his or her address as it appears in the records of the board. Service shall be made at least 30 days prior to the sale in the case of personal service, and at least 40 days prior to the sale in the case of service by mail. Upon any sale, any surplus above the amounts due shall be returned to the person who placed the security."]
  -- CA:6480.7@RTC6480.7.20014299
  | .ca6480x7 =>
    ["(a) The board may require any supplier or wholesaler subject to this article to place with the board any security that the board determines is necessary to ensure compliance with this article. The amount of the security shall be fixed by the board but shall not be greater than three times the estimated average liability of suppliers or wholesalers required to file returns for monthly periods, determined in any manner that the board deems proper, or five hundred thousand dollars ($500,000), whichever amount is less. These amounts apply regardless of the type of security placed with the board. The amount of the security may be increased or decreased by the board subject to the maximum amounts. The security required pursuant to this section is in addition to the bond or bonds required pursuant to Section 7486.",
    "(b) The board may sell the security at public auction if it becomes necessary to so do in order to recover any tax or any amount required to be collected or penalty due. Notice of the sale may be served upon the person who placed the security personally or by mail. If service is by mail, service shall be made in the manner prescribed for service of a notice of a deficiency determination and shall be addressed to the person at his or her address as it appears in the records of the board. However, security in the form of a bearer bond issued by the United States or the State of California which has a prevailing market price may be sold by the board at a private sale at a price not lower than the prevailing market price thereof. Upon any sale, any surplus above the amounts due shall be returned to the supplier or wholesaler who placed the security."]
  -- CA:32102@RTC32102.1996108745
  | .ca32102 =>
    ["The board, whenever it deems it necessary to ensure compliance with this part, may require any person subject thereto, to place with it that security as the board may determine, in the form and amount as the board prescribes. Any security in the form of cash, insured deposits in banks and savings and loan institutions, or a bond or bonds duly executed by an admitted surety insurer, payable to the state, conditioned upon faithful performance of all the requirements of this part, and expressly providing for the payment of all license taxes, penalties, and other obligations of the person arising out of this part, shall be held in trust to be used solely in the manner provided by this section."]
  -- CA:60401@RTC60401.200362293
  | .ca60401 =>
    ["The board, whenever it deems it necessary to ensure compliance with this part or any rule or regulation adopted under this part, may require any person to deposit with it any security as it may determine appropriate. The amount of the security shall be fixed by the board but shall not be more than three times the estimated average monthly tax liability of the person. The total amount of security shall not be in excess of one million dollars ($1,000,000) where the person has established to the satisfaction of the board that this security, together with property to which the lien imposed by Section 60445 attaches, is sufficient security to ensure payment of taxes equivalent to three times the estimated average monthly tax liability of the person. The amount of the security may be increased or decreased by the board at any time. Any security in the form of cash or insured deposits in banks and savings and loan institutions shall be held by the board in trust to be used solely in the manner provided for in this section and Section 60406. Any security in the form of a bond or bonds shall be duly executed by an admitted surety insurer, payable to the state, conditioned upon faithful performance of all the requirements of this part, and expressly providing for the payment of all taxes, penalties, and other obligations of the person arising out of this part. Security held by the board shall be released after a three-year period in which the person has filed all returns and paid all tax to the state or any amount of tax required to be collected and paid to the state within the time required."]
  -- CA:7486@RTC7486.200142926
  | .ca7486 =>
    ["The board, whenever it deems it necessary to ensure compliance with this part or any rule or regulation adopted under this part, may require any person to deposit with it any security as it may determine appropriate. The amount of the security shall be fixed by the board but shall not be more than three times the estimated average monthly tax liability of the person. The total amount of security shall not be in excess of one million dollars ($1,000,000) where the person has established to the satisfaction of the board that this security, together with property to which the lien imposed by Section 7872 attaches, is sufficient security to ensure payment of taxes equivalent to three times the estimated average monthly tax liability of the person. The amount of the security may be increased or decreased by the board at any time. Any security in the form of cash or insured deposits in banks and savings and loan institutions shall be held by the board in trust to be used solely in the manner provided for in this section and Section 7487. Any security in the form of a bond or bonds shall be duly executed by an admitted surety insurer, payable to the state, conditioned upon faithful performance of all the requirements of this part, and expressly providing for the payment of all taxes, penalties, and other obligations of the person arising out of this part. Security held by the board shall be released after a three-year period in which the person has filed all returns and paid all tax to the state or any amount of tax required to be collected and paid to the state within the time required."]
  -- CA:32103@RTC32103.1993111313
  | .ca32103 =>
    ["Subject to the limitations provided in this article, the board shall fix the total amount of the security required of any taxpayer and may increase or reduce the amount at any time. In fixing the total amount, the board may set an amount which is not less than five hundred dollars ($500) and not more than twice the taxpayer’s estimated monthly tax for taxpayers reporting monthly, or not more than twice the taxpayer’s estimated tax for the tax reporting period for taxpayers reporting for periods longer than one month ascertained in any manner as the board may deem proper."]
  -- CA:6815@RTC6815.19665
  | .ca6815 =>
    ["If at the time a business is discontinued the board holds security pursuant to Section 6701 in the form of cash, government bonds, or insured deposits in banks or savings and loan institutions, such security when applied to the account of the taxpayer shall be deemed to be a payment on account of any liability of the taxpayer to the board on the date the business is discontinued."]
  -- CA:38565@RTC38565.198518615
  | .ca38565 =>
    ["If at the time a business is discontinued the board holds security pursuant to Section 38501 in the form of cash, government bonds, or insured deposits in banks or savings and loan institutions, this security when applied to the account of the taxpayer shall be deemed to be a payment on account of any liability of the taxpayer to the board on the date the business is discontinued."]
  -- CA:8956@RTC8956.199491211
  | .ca8956 =>
    ["If, at the time a person ceases to be a user or vendor under this part, the board holds security pursuant to Section 8951 in the form of cash, government bonds, or insured deposits in banks or savings and loan institutions, the security when applied to the account of the taxpayer shall be deemed to be a payment on account of any liability of the taxpayer to the board on the date the person ceases to be a user or vendor under this part."]
  -- CA:7487@RTC7487.200142928
  | .ca7487 =>
    ["If, at the time a person ceases to operate under this part, the board holds a security pursuant to Section 7486 in the form of cash, or insured deposits in banks or savings and loan institutions, the security when applied to the account of the taxpayer shall be deemed to be a payment on account of any liability of the taxpayer to the Controller on the date the person ceases to operate under this part."]
  -- CA:60406@RTC60406.199491217
  | .ca60406 =>
    ["If, at the time a person ceases to operate under this part, the board holds a security pursuant to Section 60401 in the form of cash, or insured deposits in banks or savings and loan institutions, the security when applied to the account of the taxpayer shall be deemed to be a payment on account of any liability of the taxpayer to the board on the date the person ceases to operate under this part."]
  -- CA:30142@RTC30142.200650115
  | .ca30142 =>
    ["(a) The board shall fix the amount of the security required of any distributor and may increase or reduce the amount at any time. A minimum security in the amount of one thousand dollars ($1,000) shall be furnished by every distributor that is required to be licensed.",
    "(b) Except as provided in subdivision (d), if a distributor desires to defer payments for stamps or meter register settings, as provided in Article 2 (commencing with Section 30166) of Chapter 3.5, the board shall require a security as follows:",
    "(1) If a distributor elects, under Section 30168, to make payments on a monthly basis, the board shall require a security equal to not less than 70 percent of the amount and no more than twice the amount, as fixed by the board, of the distributor’s purchases of stamps and meter register settings for which payment may be deferred.",
    "(2) If a distributor elects, under Section 30168, to make payments on a twice-monthly basis, the board shall require a security equal to not less than 50 percent of the amount and no more than twice the amount, as fixed by the board, of the distributor’s purchases of stamps and meter register settings for which payment may be deferred.",
    "(3) If a distributor elects, under Section 30168, to make payments on a weekly basis, the board shall require a security equal to not less than 25 percent of the amount and no more than twice the amount, as fixed by the board, of the distributor’s purchases of stamps and meter register settings for which payment may be deferred.",
    "(c) The security required by the board pursuant to subdivision (b) may be in the form of any of the following, in the amount required by paragraph (1) or (2) of subdivision (b):",
    "(1) Cash, or a cash equivalent.",
    "(2) A surety bond.",
    "(d) Upon authorization by the board, no additional security shall be required for a distributor that desires to defer payments for stamps or meter register settings, as provided in Article 2 (commencing with Section 30166) of Chapter 3.5, if the distributor’s average monthly purchase of stamps or meter register settings for the previous 12 months does not exceed seventy-two thousand (72,000) stamps or meter register settings and if the distributor meets all of the following:",
    "(1) Has been licensed under this part for a minimum of five years.",
    "(2) Has not been delinquent in the filing of any reports or returns required under this part for the preceding three consecutive years.",
    "(3) Has not been delinquent in the payment of any tax under this part, or for any other tax or fee administered or collected by the board, for the preceding three consecutive years.",
    "(4) Provides to the board and updates, as necessary, an electronic mail address for the purpose of receiving payment information, including, but not limited to, amounts owing for stamps and meter register settings purchased.",
    "(5) Any other criteria the board may require."]
  -- CA:30143@RTC30143.19591040
  | .ca30143 =>
    ["Every bond shall contain a provision substantially to the effect that when the surety exercises his right to withdraw as surety the withdrawal shall be effective on the first day of the calendar month after receipt of the notice by the board if the notice is received on or before the fifteenth day of the month, otherwise the withdrawal shall be effective on the first day of the second calendar month after receipt of the notice by the board."]
  -- CA:32104@RTC32104.19551842
  | .ca32104 =>
    ["Every bond shall contain a provision substantially that when the surety exercises his right to withdraw as surety the withdrawal shall be effective on the first day of the calendar month after receipt of the notice by the board if the notice is received on or before the fifteenth day of the month, otherwise the withdrawal shall be effective on the first day of the second calendar month after receipt of the notice by the board."]
  -- CA:30146@RTC30146.19591040
  | .ca30146 =>
    ["Upon receipt of a certificate of the board setting forth the amount of a distributor’s delinquencies, the State Treasurer shall pay to the board the amount so certified from the money deposited with him by the distributor or from the amounts received from the sale of bonds or other obligations deposited with the Treasurer by the distributor. Securities deposited with the State Treasurer which have a prevailing market price may be sold by him for the purposes of this section at private sale at a price not lower than the prevailing market price thereof."]
  -- CA:32106@RTC32106.19551842
  | .ca32106 =>
    ["Upon receipt of a certificate of the board setting forth the amount of a taxpayer’s delinquencies, the State Treasurer shall pay to the board the amount so certified from the money deposited with him by the taxpayer or from the amounts received from the sale of bonds or other obligations deposited with the Treasurer by the taxpayer. Securities deposited with the State Treasurer which have a prevailing market price may be sold by him for the purposes of this section at private sale at a price not lower than the prevailing market price thereof."]
  -- CA:30144@RTC30144.199311137
  | .ca30144 =>
    ["The license of any distributor may be suspended without prior notice upon cancellation of his or her bond, or if the bond becomes void or unenforceable for any reason, or if the distributor fails to pay any amounts due under this part. The license shall be reinstated if the distributor files a valid bond, provides other security as defined in Section 30141 or pays the delinquent amounts, as the case may be. Upon the petition of any distributor whose license has been suspended under this section, a hearing shall be afforded him or her after five days’ notice of the time and place of hearing."]
  -- CA:32107@RTC32107.19551842
  | .ca32107 =>
    ["Whenever a taxpayer’s bond is canceled, or becomes void or unenforceable for any reason, or whenever a taxpayer fails to pay any taxes or penalties due under this part, the board shall give written notice thereof to the Department of Alcoholic Beverage Control."]
  -- CA:30140@RTC30140.198963418
  | .ca30140 =>
    ["Every person desiring to engage in the sale of cigarettes or tobacco products as a distributor (including a common carrier or authorized person mentioned in Section 30104), except a person who desires merely to sell or accept orders for cigarettes or tobacco products which are to be transported from a point outside this state to a consumer within this state, shall file with the board an application, in such form as the board may prescribe, for a distributor’s license. A distributor shall apply for and obtain a license for each place of business at which he or she engages in the business of distributing cigarettes or tobacco products."]
  -- CA:30140.1@RTC30140.1.198963419
  | .ca30140x1 =>
    ["(a) The board may adopt rules and regulations which provide for the issuance of a license to a person who is not engaged in business in this state.",
    "(b) A holder of a license shall collect the tax imposed by this part, give receipts for the collected tax, and pay the tax to the board in the same manner as licensees engaged in business in this state."]
  -- CA:30141@RTC30141.199311135
  | .ca30141 =>
    ["Every applicant for a license as a distributor shall file with the board, security in the amount and form as the board prescribes. Any security in the form of cash, insured deposits in banks or savings and loan institutions, or a bond or bonds duly executed by an admitted surety insurer, payable to the state, conditioned upon faithful performance of all the requirements of this part and expressly providing for the payment of all taxes, penalties, and other obligations of the person arising out of this part shall be held by the board in trust to be used solely in the manner provided in this section."]
  -- CA:30147@RTC30147.19591040
  | .ca30147 =>
    ["Upon receipt of a completed application and such bonds or other security as may be required by the board under this part, the board shall issue to the applicant a license as a distributor. A separate license shall be issued for each place of business of the distributor within the State. A license is valid only for engaging in business as a distributor at the place designated thereon, and it shall at all times be conspicuously displayed at the place for which issued. The license is not transferable and is valid until canceled, suspended, or revoked."]
  -- CA:30148@RTC30148.19591040
  | .ca30148 =>
    ["Whenever any distributor fails to comply with any provision of this part or any rule or regulations of the board prescribed and adopted under this part, the board upon hearing, after giving the distributor at least 10 days’ notice in writing specifying the time and place of hearing and requiring him to show cause why his license should not be revoked, may revoke the license held by him. The notice may be served personally or by mail in the manner prescribed for service of notice of a deficiency determination. The board shall not issue a new license to a distributor whose license has been revoked unless it is satisfied that he will comply with the provisions of this part and the rules and regulations of the board."]
  -- CA:30149@RTC30149.19591040
  | .ca30149 =>
    ["Any person required to obtain a license as a distributor under this chapter who engages in business as a distributor without a license or after a license has been canceled, suspended, or revoked, and each officer of any corporation which so engages in business, is guilty of a misdemeanor."]
  -- CA:30151@RTC30151.1982454165
  | .ca30151 =>
    ["Every distributor, except one to whom a license is issued under Article 1 (commencing with Section 30140), required under Section 30108 to collect the tax imposed under this part from a purchaser shall register with the board and give the names and addresses of all agents operating in this state, the location of all distribution or sales houses or offices or other places of business in this state, and such other information as the board may require."]
  -- CA:30155@RTC30155.199490312
  | .ca30155 =>
    ["Every person desiring to engage in the sale of cigarettes or tobacco products as a wholesaler shall file with the board an application, in that form as the board may prescribe, for a wholesaler’s license. A wholesaler shall apply for and obtain a license for each place of business at which he or she engages in the business of selling cigarettes or tobacco products as a wholesaler."]
  -- CA:30156@RTC30156.19681187
  | .ca30156 =>
    ["No fee shall be charged nor shall a bond be required of any person for the issuance to him of a wholesaler’s license."]
  -- CA:30157@RTC30157.19681187
  | .ca30157 =>
    ["Upon receipt of a completed application, the board shall issue to the applicant a license as a wholesaler. A separate license shall be issued for each place of business of the wholesaler within the state. A license is valid only for engaging in business as a wholesaler at the place designated thereon, and it shall at all times be conspicuously displayed at the place for which issued. The license is not transferable and is valid until canceled, suspended, or revoked."]
  -- CA:30158@RTC30158.1970547
  | .ca30158 =>
    ["Whenever any wholesaler fails to comply with any provision of this part or any rule or regulation of the board prescribed and adopted under this part, the board upon hearing, after giving the wholesaler at least 10 days’ notice in writing specifying the time and place of hearing and requiring him to show cause why his license should not be revoked or suspended, may revoke or suspend the license held by him. The notice may be served personally or by mail in the manner prescribed for service of notice of a deficiency determination. The board shall not issue a license to a wholesaler whose license has been revoked or suspended unless it is satisfied that he will comply with the provisions of this part and the rules and regulations of the board."]
  -- CA:30159@RTC30159.19681187
  | .ca30159 =>
    ["Any person required to obtain a license as a wholesaler under this part who engages in business as a wholesaler without a license or after a license has been canceled, suspended, or revoked, and each officer of any corporation which so engages in business, is guilty of a misdemeanor."]
  -- CA:32101@RTC32101.20051573
  | .ca32101 =>
    ["The issuance of any manufacturer’s, winegrower’s, wine blender’s, distilled spirits manufacturer’s agent’s, rectifier’s, wholesaler’s, importer’s, customs broker’s license, or wine direct shipper permit under Division 9 (commencing with Section 23000) of the Business and Professions Code shall constitute the registration of the person to whom the license or permit is issued as a taxpayer under this part. Upon the issuance of any of these licenses the Department of Alcoholic Beverage Control shall furnish a copy thereof to the board."]
  -- CA:32109@RTC32109.19551842
  | .ca32109 =>
    ["Any common carrier, except railroad and steamship companies, before engaging in the business of transporting shipments of alcoholic beverages into this State, shall register with the board and make application to the board for an interstate alcoholic beverage transporter’s permit which, upon issuance, shall be valid until revoked by the board."]
  -- CA:32110@RTC32110.1970547
  | .ca32110 =>
    ["Before commencing to transport wine or beer into this state pursuant to the provisions of Section 23661.5 of the Business and Professions Code, the wine or beer manufacturer or producer shall register with the board and make application to the board for a manufacturer’s interstate alcoholic beverage transporter’s permit, which, upon issuance, shall be valid until revoked by the board."]
  -- CA:32111@RTC32111.1973563
  | .ca32111 =>
    ["Before commencing to transport distilled spirits into this state pursuant to the provisions of Section 23661 of the Business and Professions Code, the distilled spirits manufacturer shall register with the board and make application to the board for a manufacturer’s interstate alcoholic beverage transporter’s permit, which, upon issuance, shall be valid until revoked by the board."]
  -- CA:30242@RTC30242.19591040
  | .ca30242 =>
    ["If the amount of the tax, interest, and penalty specified in the jeopardy determination is not paid within 10 days after service upon the person of notice of the determination, the determination becomes final, unless a petition for redetermination is filed within the 10 days, and the delinquency penalty and interest provided in Article 6 of this chapter shall attach to the amount specified."]
  -- CA:30241@RTC30241.19591040
  | .ca30241 =>
    ["If the board believes that the collection of any amount of tax required to be paid by any person under this part will be jeopardized by delay, it shall thereupon make a determination of the amount of tax, noting that fact upon the determination. The amount determined is immediately due and payable."]
  -- CA:32311@RTC32311.200092327
  | .ca32311 =>
    ["If the board believes that the collection of any amount of tax will be jeopardized by delay, it shall thereupon make a determination of the amount of tax due, noting that fact upon the determination, and the amount of tax shall be immediately due and payable. If the amount of the tax, interest, and penalty specified in the jeopardy determination is not paid, or a petition for redetermination is not filed, within 10 days after the service upon the taxpayer of notice of the determination, the determination becomes final, and the delinquency penalty and interest provided in Section 32252 shall attach to the amount of tax specified therein."]
  -- CA:38432@RTC38432.198749827
  | .ca38432 =>
    ["If the amount specified in the determination is not paid within 10 days after service of notice thereof upon the person against whom the determination is made, the amount becomes final at the expiration of the 10 days, and the delinquency penalty and the interest provided in Section 38451 shall attach to the amount of the tax or the amount of the tax required to be collected, unless a petition for redetermination is filed within the 10 days."]
  -- CA:38431@RTC38431.1976176
  | .ca38431 =>
    ["If the board believes that the collection of any tax or any amount of tax required to be collected and paid to the state or of any determination will be jeopardized by delay, it shall thereupon make a determination of the tax or amount of tax required to be collected, noting that fact upon the determination. The amount determined is immediately due and payable."]
  -- CA:43350@RTC43350.20247261
  | .ca43350 =>
    ["If the California Department of Tax and Fee Administration believes that the collection of any amount of tax will be jeopardized by delay, it shall thereupon make a determination of the amount of tax due, noting that fact upon the determination, and the amount of tax shall be immediately due and payable. If the amount of the tax, interest, and penalty specified in the jeopardy determination is not paid, or a petition for redetermination is not filed, within 10 days after the service upon the taxpayer of notice of the determination, the determination becomes final, and the delinquency penalty and interest provided in Section 43155 or 43155.01 shall attach to the amount of tax specified therein."]
  -- CA:45351@RTC45351.20045278
  | .ca45351 =>
    ["If the board finds and determines that the collection of any amount of fee will be jeopardized by delay, it shall thereupon make a determination of the amount of fee due, noting that fact upon the determination, and the amount of the fee shall be immediately due and payable. If the amount of the fee, interest, and penalty specified in the jeopardy determination is not paid, or a petition for redetermination is not filed, within 10 days after the service upon the taxpayer of notice of the determination, the determination becomes final, and the delinquency penalty and interest provided in Section 45153 shall attach to the amount of fee specified therein."]
  -- CA:46301@RTC46301.200452710
  | .ca46301 =>
    ["If the board believes that the collection of any amount of fee will be jeopardized by delay, it shall thereupon make a determination of the amount of fee due, noting that fact upon the determination, and the amount of fee shall be immediately due and payable. If the amount of the fee, interest, and penalty specified in the jeopardy determination is not paid, or a petition for redetermination is not filed, within 10 days after the service upon the taxpayer of notice of the determination, the determination becomes final, and the delinquency penalty and interest provided in Section 46154 shall attach to the amount of fee specified therein."]
  -- CA:50120.1@RTC50120.1.200452711
  | .ca50120x1 =>
    ["If the board determines that the collection of any amount of fee will be jeopardized by delay, it shall thereupon make a determination of the amount of fee due, noting that fact upon the determination, and the amount of the fee shall be immediately due and payable. If the amount of the fee, interest, and penalty specified in the jeopardy determination is not paid, or a petition for redetermination is not filed, within 10 days after the service upon the feepayer of a notice of the determination, the determination becomes final, and the delinquency penalty and interest provided in Section 50112 shall attach to the amount of fee specified in the jeopardy determination."]
  -- CA:55101@RTC55101.200452713
  | .ca55101 =>
    ["If the board believes that the collection of any amount of the fee will be jeopardized by delay, it shall thereupon make a determination of the amount of the fee due, noting that fact upon the determination, and the amount of the fee shall be immediately due and payable. If the amount of the fee, interest, and penalty specified in the jeopardy determination is not paid, or a petition for redetermination is not filed, within 10 days after the service upon the feepayer of notice of determination, the determination becomes final, and the delinquency penalty and interest provided in Section 55042 shall be attached to the amount of the fee specified therein."]
  -- CA:60331@RTC60331.199491217
  | .ca60331 =>
    ["If the amount of the tax, interest, and penalty specified in the jeopardy determination is not paid within 10 days after service upon the person of notice of the determination, the determination becomes final, unless a petition for redetermination is filed within 10 days, and the delinquency penalty and interest provided in Article 5 (commencing with Section 60350) shall attach to the amount specified."]
  -- CA:60330@RTC60330.199491217
  | .ca60330 =>
    ["If the board believes that the collection of any amount of tax imposed under this part will be jeopardized by delay, it shall thereupon make a determination of the amount of tax, noting that fact upon the determination. The amount determined is immediately due and payable."]
  -- CA:7699@RTC7699.2000105312
  | .ca7699 =>
    ["If the amount of the tax, interest, and penalty specified in the jeopardy determination is not paid within 10 days after service upon the supplier of notice of the determination, the determination becomes final, unless a petition for redetermination is filed within the 10 days, and the delinquency penalty and interest provided in Article 6 (commencing with Section 7710) shall attach to the amount specified."]
  -- CA:7698@RTC7698.2000105312
  | .ca7698 =>
    ["If the board believes that the collection of any amount of tax imposed under this part will be jeopardized by delay, it shall thereupon make a determination of the amount of tax, noting that fact upon the determination. The amount determined is immediately due and payable."]
  -- CA:8827@RTC8827.194138
  | .ca8827 =>
    ["If the amount of the tax, interest, and penalty specified in the jeopardy determination is not paid within 10 days after service upon the user of notice of the determination, the determination becomes final, unless a petition for redetermination is filed within the 10 days, and the delinquency penalty and interest provided in Article 6 of this chapter shall attach to the amount specified."]
  -- CA:8826@RTC8826.194138
  | .ca8826 =>
    ["If the board believes that the collection of any amount of excise tax imposed under this part will be jeopardized by delay, it shall thereupon make a determination of the amount of tax, noting that fact upon the determination. The amount determined is immediately due and payable."]
  -- CA:6537@RTC6537.194136
  | .ca6537 =>
    ["If the amount specified in the determination is not paid within 10 days after service of notice thereof upon the person against whom the determination is made, the amount becomes final at the expiration of the 10 days, unless a petition for redetermination is filed within the 10 days, and the delinquency penalty and the interest provided in Section 6591 shall attach to the amount of the tax or the amount of the tax required to be collected."]
  -- CA:6536@RTC6536.19849306
  | .ca6536 =>
    ["If the board believes that the collection of any tax or any amount of tax required to be collected and paid to the state or of any determination or other amount required to be paid to the state will be jeopardized by delay, it shall thereupon make a determination of the tax or amount of tax required to be collected or other amount, noting that fact upon the determination. The amount determined is immediately due and payable."]
  -- CA:30174@RTC30174.1961884
  | .ca30174 =>
    ["If the amount specified in the determination made under this article is not paid within 10 days after service of the notice upon the distributor, the determination becomes final unless a petition for redetermination is filed with the board within the 10-day period. The determination is due and payable when it becomes final and the amounts determined, exclusive of interest and penalties, shall bear interest at the rate prescribed by Section 30171."]
  -- CA:30243@RTC30243.202449939
  | .ca30243 =>
    ["The person against whom a jeopardy determination is made may petition for the redetermination thereof pursuant to Article 5 of this chapter. They shall, however, file the petition for redetermination with the department within 10 days after the service upon them of notice of the determination. The person shall at the time of filing the petition for redetermination deposit with the department such security as it may deem necessary to insure compliance with this part. The security may be sold by the department at public sale if it becomes necessary in order to recover any amount due under this part. Notice of the sale may be served upon the person who deposited the security in the same manner as prescribed for service of notice by Section 30206. Upon any such sale, the surplus, if any, above the amount due under this part shall be returned to the person who deposited the security."]
  -- CA:32312@RTC32312.202449951
  | .ca32312 =>
    ["The taxpayer against whom a jeopardy determination is made may file a petition for the redetermination thereof, pursuant to Article 4 of this chapter, with the board within 10 days after the service upon them of notice of the determination, but they shall within the 10-day period deposit with the board such security as it deems necessary to insure compliance with the provisions of this part. The security may be sold by the board at public sale if it becomes necessary in order to recover any amount due under this part. Notice of the sale may be served upon the person who deposited the security in the same manner as prescribed for service of notice by Section 32271. Upon any such sale, the surplus, if any, above the amount due under this division shall be returned to the person who deposited the security."]
  -- CA:38433@RTC38433.1976176
  | .ca38433 =>
    ["The person against whom a jeopardy determination is made may petition for the redetermination thereof pursuant to Article 5 of this chapter. He shall, however, file the petition for redetermination with the board within 10 days after the service upon him of notice of the determination. The person shall also within the 10-day period deposit with the board such security as it may deem necessary to insure compliance with this part. The security may be sold by the board in the manner prescribed by Section 38501."]
  -- CA:43351@RTC43351.202449985
  | .ca43351 =>
    ["The taxpayer against whom a jeopardy determination is made may file a petition for the redetermination thereof, pursuant to Article 4 (commencing with Section 43301), with the California Department of Tax and Fee Administration within 10 days after the service upon the taxpayer of notice of the determination, but they shall, within the 10-day period, deposit with the California Department of Tax and Fee Administration such security as it deems necessary to insure compliance with the provisions of this part. The security may be sold by the California Department of Tax and Fee Administration at public sale if it becomes necessary in order to recover any amount due under this part. Notice of the sale may be served upon the person who deposited the security in the same manner as prescribed for service of notice by Section 43201 or 43201.01. Upon any such sale, the surplus, if any, above the amount due under this part shall be returned to the person who deposited the security."]
  -- CA:45352@RTC45352.202449993
  | .ca45352 =>
    ["The fee payer against whom a jeopardy determination is made may file a petition for the redetermination thereof, pursuant to Article 3 (commencing with Section 45301), with the California Department of Tax and Fee Administration within 10 days after the service upon the fee payer of notice of the determination, and they shall, within the 10-day period, deposit with the California Department of Tax and Fee Administration that security which the California Department of Tax and Fee Administration deems necessary to insure compliance with this part. The security may be sold by the California Department of Tax and Fee Administration at public sale if it becomes necessary in order to recover any amount due under this part. Notice of the sale may be served upon the person who deposited the security in the same manner as prescribed for service of notice by Section 45201. After that sale, the surplus, if any, above the amount due under this part shall be returned to the person who deposited the security."]
  -- CA:46302@RTC46302.2024499101
  | .ca46302 =>
    ["The feepayer against whom a jeopardy determination is made may file a petition for the redetermination thereof, pursuant to Article 5 (commencing with Section 46351), with the department within 10 days after the service upon the feepayer of notice of the determination, but they shall, within the 10-day period, deposit with the department such security as it determines to be necessary to ensure compliance with this part. The security may be sold by the department at public sale if it becomes necessary in order to recover any amount due under this part. Notice of the sale may be served upon the person who deposited the security in the same manner as prescribed for service of notice by Section 46202. Upon any such sale, the surplus, if any, above the amount due under this part shall be returned to the person who deposited the security."]
  -- CA:50120.2@RTC50120.2.2024499109
  | .ca50120x2 =>
    ["The fee payer against whom a jeopardy determination is made may file a petition for the redetermination thereof, pursuant to Article 3 (commencing with Section 50114), with the department within 10 days after the service upon the fee payer of notice of the determination, and they shall, within the 10-day period, deposit with the department that security which the department determines to be necessary to ensure compliance with this part. The security may be sold by the department at a public sale if it becomes necessary in order to recover any amount due under this part. Notice of the sale may be served upon the person who deposited the security in the same manner as prescribed for service of notice by subdivision (d) of Section 50113. After that sale, the surplus, if any, above the amount due under this part shall be returned to the person who deposited the security."]
  -- CA:55102@RTC55102.2024499116
  | .ca55102 =>
    ["The feepayer against whom a jeopardy determination is made may file a petition for redetermination thereof, pursuant to Article 3 (commencing with Section 55081), with the department within 10 days after the service upon the feepayer of notice of the determination, but they shall, within the 10-day period, deposit with the department any security that it deems necessary to ensure compliance with the provisions of this part. The security may be sold by the department at public sale if it becomes necessary to do so in order to recover any amount due under this part. Notice of the sale may be served upon the person who deposited the security in the same manner as prescribed for service of notice by Section 55061. Upon any such sale, the surplus, if any, above the amount due under this part shall be returned to the person who deposited the security."]
  -- CA:60332@RTC60332.199491217
  | .ca60332 =>
    ["The person against whom a jeopardy determination is made may petition for the redetermination thereof pursuant to Article 5 (commencing with Section 60350). That person shall, however, file the petition for redetermination with the board within 10 days after the service upon that person of notice of the determination. At the time of filing the petition for redetermination, the person shall deposit with the board that security as the board may deem necessary to ensure compliance with this part."]
  -- CA:7700@RTC7700.2000105312
  | .ca7700 =>
    ["The supplier against whom a jeopardy determination is made may petition for the redetermination thereof pursuant to Article 6 (commencing with Section 7710). He or she shall, however, file the petition for redetermination with the board within 10 days after the service upon him or her of notice of the determination. At the time of filing the petition for redetermination, the supplier shall deposit with the board such security as it may deem necessary to ensure compliance with this part."]
  -- CA:8828@RTC8828.1945752
  | .ca8828 =>
    ["The user against whom a jeopardy determination is made may petition for the redetermination thereof pursuant to Article 5 of this chapter. He shall, however, file the petition for redetermination with the board within 10 days after the service upon him of notice of the determination. The user shall at the time of filing the petition for redetermination deposit with the board such security as it may deem necessary to insure compliance with this part. The security may be sold by the board in the manner prescribed by Section 8951."]
  -- CA:6538@RTC6538.194136
  | .ca6538 =>
    ["The person against whom a jeopardy determination is made may petition for the redetermination thereof pursuant to Article 5 of this chapter. He shall, however, file the petition for redetermination with the board within 10 days after the service upon him of notice of the determination. The person shall also within the 10-day period deposit with the board such security as it may deem necessary to insure compliance with this part. The security may be sold by the board in the manner prescribed by Section 6701."]
  -- CA:30175@RTC30175.1982454166
  | .ca30175 =>
    ["The distributor against whom a determination is made under this article may petition for the redetermination thereof pursuant to Article 5 (commencing with Section 30241) of Chapter 4. He or she shall, however, file the petition for redetermination within the time prescribed by Section 30174 and shall, at the time of filing the petition, deposit with the board such security as it may deem necessary to insure compliance with this part. The security may be sold in the same manner as prescribed by Section 30243."]
end TaxLaw.StateProcedureDealerAndFuelAdvancesLaw
