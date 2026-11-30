import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.StateProcedureRegionalRecordAccessLaw
open Lean

inductive Code where
  | ca7056
  | ca42110
  | ca7056x5
  | ca42106
  | ca60204
  | ca7652x5
  | ca60204x5
  | ca7652x7
  | ca60204x6
  | ca7652x8
  | ca60107
  | ca7403x2
  | ca8302
  | ca60605
  | ca60043
  | ca60205x5
  | ca60603
  | ca60201x3
  | ca7658x5
  | ca30181
  | ca7338
  | ca60033
  | ca60181
  | ca7506
  | ca60151
  | ca60161
  | ca60171
  | ca7491
  | ca7361
  | ca60050x1
  | ca7653
  | ca60201x1
  | ca7361x1
  | ca7361x2
  | ca60050x2
  | ca60052
  | ca7363
  | ca7370
  | ca7371
  | ca60059
  | ca60060
  | ca7372
  | ca60063
  | ca7373
  | ca60064
  | ca60022
  | ca60023
  | ca7337
  | ca60048
  | ca7320
  | ca60034
  | ca60058
  | ca7364
  | ca60100
  | ca7401
  | ca7402
  | ca7403
  | ca60039
  | ca8101x6
  | ca8655
  | ca8655x5
  | ca60101
  | ca60102
  | ca60105
  | ca60106x3
  | ca7405
  | ca60503x2
  | ca7726
  | ca60361
  | ca7727
  | ca60361x5
  | ca8401
  | ca60701
  | ca60702
  | ca8404
  | ca60705
  | ca7152
  | ca8402
  | ca7360
  | ca60050
  | ca60115
  | ca60202
  | ca60116
  | ca60122
  | ca8708
  | ca9401
  | ca9407
  | ca9420
  | ca9430
  | ca8651x7
  | ca8604
  | ca8657
  | ca8605
  | ca8652
  | ca8654
  | ca7389
  | ca8651
  | ca8651x4
  | ca8651x5
  | ca8651x6
  | ca8651x8
  | ca8651x9
  | ca8608
  | ca8752
  | ca8610
  | ca8732
  | ca8732x1
  | ca8716
  | ca9302
  | ca19902
  | ca19912
  | ca19900
  | ca19910
  | ca19904
  | ca19914
  | ca19906
  | ca19916
  | ca10878
  | ca19280
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .ca7056 => "7056"
  | .ca42110 => "42110"
  | .ca7056x5 => "7056.5"
  | .ca42106 => "42106"
  | .ca60204 => "60204"
  | .ca7652x5 => "7652.5"
  | .ca60204x5 => "60204.5"
  | .ca7652x7 => "7652.7"
  | .ca60204x6 => "60204.6"
  | .ca7652x8 => "7652.8"
  | .ca60107 => "60107"
  | .ca7403x2 => "7403.2"
  | .ca8302 => "8302"
  | .ca60605 => "60605"
  | .ca60043 => "60043"
  | .ca60205x5 => "60205.5"
  | .ca60603 => "60603"
  | .ca60201x3 => "60201.3"
  | .ca7658x5 => "7658.5"
  | .ca30181 => "30181"
  | .ca7338 => "7338"
  | .ca60033 => "60033"
  | .ca60181 => "60181"
  | .ca7506 => "7506"
  | .ca60151 => "60151"
  | .ca60161 => "60161"
  | .ca60171 => "60171"
  | .ca7491 => "7491"
  | .ca7361 => "7361"
  | .ca60050x1 => "60050.1"
  | .ca7653 => "7653"
  | .ca60201x1 => "60201.1"
  | .ca7361x1 => "7361.1"
  | .ca7361x2 => "7361.2"
  | .ca60050x2 => "60050.2"
  | .ca60052 => "60052"
  | .ca7363 => "7363"
  | .ca7370 => "7370"
  | .ca7371 => "7371"
  | .ca60059 => "60059"
  | .ca60060 => "60060"
  | .ca7372 => "7372"
  | .ca60063 => "60063"
  | .ca7373 => "7373"
  | .ca60064 => "60064"
  | .ca60022 => "60022"
  | .ca60023 => "60023"
  | .ca7337 => "7337"
  | .ca60048 => "60048"
  | .ca7320 => "7320"
  | .ca60034 => "60034"
  | .ca60058 => "60058"
  | .ca7364 => "7364"
  | .ca60100 => "60100"
  | .ca7401 => "7401"
  | .ca7402 => "7402"
  | .ca7403 => "7403"
  | .ca60039 => "60039"
  | .ca8101x6 => "8101.6"
  | .ca8655 => "8655"
  | .ca8655x5 => "8655.5"
  | .ca60101 => "60101"
  | .ca60102 => "60102"
  | .ca60105 => "60105"
  | .ca60106x3 => "60106.3"
  | .ca7405 => "7405"
  | .ca60503x2 => "60503.2"
  | .ca7726 => "7726"
  | .ca60361 => "60361"
  | .ca7727 => "7727"
  | .ca60361x5 => "60361.5"
  | .ca8401 => "8401"
  | .ca60701 => "60701"
  | .ca60702 => "60702"
  | .ca8404 => "8404"
  | .ca60705 => "60705"
  | .ca7152 => "7152"
  | .ca8402 => "8402"
  | .ca7360 => "7360"
  | .ca60050 => "60050"
  | .ca60115 => "60115"
  | .ca60202 => "60202"
  | .ca60116 => "60116"
  | .ca60122 => "60122"
  | .ca8708 => "8708"
  | .ca9401 => "9401"
  | .ca9407 => "9407"
  | .ca9420 => "9420"
  | .ca9430 => "9430"
  | .ca8651x7 => "8651.7"
  | .ca8604 => "8604"
  | .ca8657 => "8657"
  | .ca8605 => "8605"
  | .ca8652 => "8652"
  | .ca8654 => "8654"
  | .ca7389 => "7389"
  | .ca8651 => "8651"
  | .ca8651x4 => "8651.4"
  | .ca8651x5 => "8651.5"
  | .ca8651x6 => "8651.6"
  | .ca8651x8 => "8651.8"
  | .ca8651x9 => "8651.9"
  | .ca8608 => "8608"
  | .ca8752 => "8752"
  | .ca8610 => "8610"
  | .ca8732 => "8732"
  | .ca8732x1 => "8732.1"
  | .ca8716 => "8716"
  | .ca9302 => "9302"
  | .ca19902 => "19902"
  | .ca19912 => "19912"
  | .ca19900 => "19900"
  | .ca19910 => "19910"
  | .ca19904 => "19904"
  | .ca19914 => "19914"
  | .ca19906 => "19906"
  | .ca19916 => "19916"
  | .ca10878 => "10878"
  | .ca19280 => "19280"

def Code.words : Code → List String
  -- CA:7056@RTC7056.19977022
  | .ca7056 =>
    ["(a) (1) Excepting the information set forth on permits issued under Article 2 (commencing with Section 6066) of Chapter 2, the information set forth on certificates of registration issued pursuant to Section 6226, and the terms of any settlement made pursuant to Section 19442 (as amended by Chapter 138 of the Statutes of 1994), it is unlawful for the board, any person having an administrative duty under this part or any person who obtains access to information contained in, or derived from, sales or transactions and use tax records of the board pursuant to subdivision (b), to make known in any manner whatever the business affairs, operations, or any other information pertaining to any retailer or any other person required to report to the board or pay a tax pursuant to this part, or the amount or source of income, profits, losses, expenditures, or any particular thereof, set forth or disclosed in any return, or to permit any return or copy thereof or any book containing any abstract or particulars thereof to be seen or examined by any person.",
    "(2) It is also unlawful for any person, other than an officer or employee of a county, city and county, city, or district, who obtains access to information contained in, or derived from, sales or transactions and use tax records of the board pursuant to subdivision (b), to retain that information after that person’s contract with the county, city and county, city, or district has expired.",
    "(3) Notwithstanding paragraphs (1) and (2), the Governor may, by general or special order, authorize examination by other state officers, by tax officers of another state, by the federal government, if a reciprocal arrangement exists, by the tax officials of Mexico, if a reciprocal agreement exists, or by any other person of the records maintained by the board under this part. The information so obtained pursuant to the order of the Governor shall not be made public except to the extent and in the manner that the order may authorize that it be made public.",
    "(b) When requested by resolution of the legislative body of any county, city and county, city, or district, the board shall permit any duly authorized officer or employee of the county, city and county, city, or district, or other person designated by that resolution, to examine all of the sales or transactions and use tax records of the board pertaining to the ascertainment of those sales or transactions and use taxes to be collected for the county, city and county, city, or district by the board pursuant to contract entered into between the board and the county, city and county, city, or district under the Bradley-Burns Uniform Local Sales and Use Tax Law (Part 1.5 (commencing with Section 7200)) or the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)). Except as otherwise provided herein, this subdivision shall not be construed to allow any officer, employee, or other person authorized or designated by a county, city and county, city, or district to examine any sales or transactions and use tax records of any taxpayer. The costs that are incurred by the board in complying with a request made pursuant to this subdivision shall be deducted by the board from those revenues collected by the board on behalf of the county, city and county, city, or district making the request.",
    "(1) The resolution shall certify that any person designated by the resolution, other than an officer or employee, meets all of the following conditions:",
    "(A) Has an existing contract with the county, city and county, city, or district to examine those sales and use tax records.",
    "(B) Is required by that contract to disclose information contained in, or derived from, those sales or transactions and use tax records only to an officer or employee of the county, city and county, city, or district who is authorized by the resolution to examine the information.",
    "(C) Is prohibited by that contract from performing consulting services for a retailer during the term of that contract.",
    "(D) Is prohibited by that contract from retaining the information contained in, or derived from, those sales or transactions and use tax records, after that contract has expired.",
    "(2) Information obtained by examination of board records as permitted in this subdivision shall be used only for purposes related to the collection of local sales or transactions and use taxes by the board pursuant to the contract, or for purposes related to other governmental functions of the county, city and county, city, or district set forth in the resolution.",
    "(c) If the board believes that any information obtained pursuant to subdivision (b) has been disclosed to any person not authorized or designated by the resolution of the legislative body of the county, city and county, city, or district, or has been used for purposes not permitted by subdivision (b), then notwithstanding subdivision (b), the board may impose conditions on access to its sales and use tax records which the board considers reasonable, in order to protect the confidentiality of those records.",
    "(d) Predecessors, successors, receivers, trustees, executors, administrators, assignees, and guarantors, if directly interested, may be given information as to the items included in the measure and amounts of any unpaid tax or amounts of tax required to be collected, interest, and penalties.",
    "(e) For purposes of this section, “reciprocal agreement” means a formal agreement to exchange information between national taxing officials of Mexico and taxing authorities of the State Board of Equalization, the Franchise Tax Board, and the Employment Development Department. Furthermore, the reciprocal agreement shall be limited to the exchange of information which is essential for tax administration purposes only. Taxing authorities of the State of California shall be granted tax information only on California residents. Taxing authorities of Mexico shall be granted tax information only on Mexican nationals."]
  -- CA:42110@RTC42110.202017915
  | .ca42110 =>
    ["(a) Notwithstanding Section 55381, it is unlawful for any person, other than an officer or employee of a county, city and county, city, or district, who obtains access to information contained in, or derived from, local charge records of the department pursuant to subdivision (b), to retain that information after that person’s contract with the county, city and county, city, or district has expired.",
    "(b) (1) When requested by resolution of the legislative body of any county, city and county, city, or district, the department shall permit any duly authorized officer or employee of the county, city and county, city, or district, or other person designated by that resolution, to examine all of the local charge records of the department pertaining to the ascertainment of those local charges to be collected for the county, city and county, city, or district by the department pursuant to contract entered into between the department and the county, city and county, city, or district pursuant to this part. Except as otherwise provided in this section, this subdivision does not allow any officer, employee, or other person authorized or designated by a county, city and county, city, or district to examine any sales or transactions and use tax records of any taxpayer. The costs that are incurred by the department in complying with a request made pursuant to this subdivision shall be deducted by the department from those revenues collected by the department on behalf of the county, city and county, city, or district making the request.",
    "(2) The resolution of the legislative body of the county, city and county, city, or district shall certify that any person designated by the resolution, other than an officer or employee, meets all of the following conditions:",
    "(A) Has an existing contract with the county, city and county, city, or district to examine those local charge records.",
    "(B) Is required by that contract to disclose information contained in, or derived from, those local charge records only to an officer or employee of the county, city and county, city, or district who is authorized by the resolution to examine the information.",
    "(C) Is prohibited by that contract from performing consulting services for a seller during the term of that contract.",
    "(D) Is prohibited by that contract from retaining the information contained in, or derived from, those local charge records, after that contract has expired.",
    "(3) Information obtained by examination of department records pursuant to this subdivision shall be used only for purposes related to the collection of the local charges by the department pursuant to the contract, or for purposes related to other governmental functions of the county, city and county, city, or district set forth in the resolution.",
    "(c) If the department believes that any information obtained pursuant to subdivision (b) has been disclosed to any person not authorized or designated by the resolution of the legislative body of the county, city and county, city, or district, or has been used for purposes not permitted by subdivision (b), the department may impose conditions on access to its local charge records that the department considers reasonable, in order to protect the confidentiality of those records.",
    "(d) Predecessors, successors, receivers, trustees, executors, administrators, assignees, and guarantors, if directly interested, may be given information as to the items included in the measure and amounts of any unpaid local charges or amounts of local charges required to be collected, interest, and penalties."]
  -- CA:7056.5@RTC7056.5.19986232
  | .ca7056x5 =>
    ["(a) Except as otherwise provided by this article or other express provision of law, the information furnished or secured pursuant to this part shall be used solely for the purpose of administering the tax laws or other laws administered by the person or agency obtaining it. Any willful unauthorized inspection or unwarranted disclosure or use of the information by the person or agency, or the employees and officers thereof, is a misdemeanor. For purposes of this section, “inspection” means any examination of confidential information furnished or secured pursuant to this part.",
    "(b) The board shall notify a taxpayer of any known incidents of willful unauthorized inspection or unwarranted disclosure or use of the taxpayer’s confidential tax records, but only if criminal charges have been filed for the willful unauthorized inspection or unwarranted disclosure."]
  -- CA:42106@RTC42106.202017912
  | .ca42106 =>
    ["(a) For purposes of this section:",
    "(1) “Quarterly local charges” means the total amount of local charges transmitted by the department to a city, county, or city and county for a calendar quarter.",
    "(2) “Refund” means the amount of local charges deducted by the department from a city’s, county’s, or city and county’s quarterly local charges in order to pay the city’s, county’s, or city and county’s share of a local charge refund due to one taxpayer.",
    "(3) “Offset portion” means that portion of the refund that exceeds the greater of fifty thousand dollars ($50,000) or 20 percent of the city’s, county’s, or city and county’s quarterly local charges.",
    "(b) Except as provided in subdivision (c), if the department has deducted a refund from a city’s, county’s, or city and county’s quarterly local charges which includes an offset portion, then the following provisions apply:",
    "(1) Within three months after the department has deducted an offset portion, the city, county, or city and county may request the department to transmit the offset portion to the city, county, or city and county.",
    "(2) As promptly as feasible after the department receives the city’s, county’s, or city and county’s request, the department shall transmit to the city, county, or city and county the offset portion as part of the department’s periodic transmittal of local charges.",
    "(3) The department shall thereafter deduct a pro rata share of the offset portion from future transmittals of local charges to the city, county, or city and county over a period to be determined by the department, but not less than two calendar quarters and not more than eight calendar quarters, until the entire amount of the offset portion has been deducted.",
    "(c) The department shall not transmit the offset portion of the refund to the city, county, or city and county if that transmittal would reduce or delay either the department’s payment of the refund to the taxpayer or the department’s periodic transmittals of local charges to other cities, counties, or city and county."]
  -- CA:60204@RTC60204.200245938
  | .ca60204 =>
    ["(a) Each terminal operator shall prepare and file with the board a report in the form as prescribed by the board, which may include, but not be limited to, electronic media showing, for the calendar month, or that monthly period ended during the calendar month as the board may authorize, the following:",
    "(1) The name and license number of each person that is a positionholder at each terminal it operates.",
    "(2) The amount of diesel fuel received at each terminal it operates.",
    "(3) The identity of each positionholder with respect to the rack removals of diesel fuel from each terminal it operates and the volume and dates of the removals.",
    "(4) The amount of diesel fuel stored at each terminal it operates.",
    "(5) The destination (by state) of all diesel fuel removed at a terminal rack of each terminal it operates, to the extent that information has been provided to the terminal operator.",
    "(6) Any other information required by the board for the proper administration of this part.",
    "The terminal operator shall file the report on or before the last day of the month following the monthly period to which it relates. To facilitate the administration of this part, the board may require the filing of the reports for other than monthly periods. Reports shall be authenticated in a form or pursuant to methods as may be prescribed by the board.",
    "(b) Upon written approval of the board, a terminal operator may satisfy the requirements of subdivision (a) above by executing and providing to the board a consent and authorization for the Internal Revenue Service to provide to the board under Section 6103 of the Internal Revenue Code, the return filed by the terminal operator under Section 48.4101-2 of Title 26 of the Code of Federal Regulations. The board may, in its sole discretion, rescind its approval and require a terminal operator to file reports as specified in subdivision (a)."]
  -- CA:7652.5@RTC7652.5.20024593
  | .ca7652x5 =>
    ["(a) Each terminal operator shall prepare and file with the board a report in the form as prescribed by the board, which may include, but not be limited to, electronic media showing, for the calendar month, or that monthly period ended during the calendar month as the board may authorize, the following:",
    "(1) The name and license number of each person that is a position holder at each terminal it operates;",
    "(2) The amount of motor vehicle fuel received at each terminal it operates;",
    "(3) The identity of each position holder with respect to the rack removals of motor vehicle fuel from each terminal it operates and the volume and dates of the removals;",
    "(4) The amount of motor vehicle fuel stored at each terminal it operates;",
    "(5) The destination (by state) of all motor vehicle fuel removed at a terminal rack of each terminal it operates, to the extent that information has been provided to the terminal operator; and",
    "(6) Any other information required by the board for the proper administration of this part.",
    "The terminal operator shall file the report on or before the last day of the month following the monthly period to which it relates. To facilitate the administration of this part, the board may require the filing of the reports for other than monthly periods. Reports shall be authenticated in a form or pursuant to methods as may be prescribed by the board.",
    "(b) Upon written approval of the board, a terminal operator may satisfy the requirements of subdivision (a) above by executing and providing to the board a consent and authorization for the Internal Revenue Service to provide to the board under Section 6103 of the Internal Revenue Code, the return filed by the terminal operator under Section 48.4101-2 of Title 26 of the Code of Federal Regulations. The board may, in its sole discretion, rescind its approval and require a terminal operator to file reports as specified in subdivision (a)."]
  -- CA:60204.5@RTC60204.5.200142965
  | .ca60204x5 =>
    ["(a) Each pipeline operator and vessel operator shall prepare and file with the board a report in the form as prescribed by the board, which may include, but not be limited to, electronic media showing, for the calendar month, or that monthly period ended during the calendar month as the board may authorize, all of the following:",
    "(1) The amount of diesel fuel delivered to each terminal or refinery.",
    "(2) The location of the terminal or refinery where the diesel fuel was delivered.",
    "(3) The date of delivery.",
    "(4) Any other information required by the board for the proper administration of this part. The pipeline operator and vessel operator shall file the report on or before the last day of the month following the monthly period to which it relates. To facilitate the administration of this part, the board may require the filing of the reports for other than monthly periods. Reports shall be authenticated in a form or pursuant to methods as may be prescribed by the board.",
    "(b) Upon written approval of the board, a pipeline operator and vessel operator may satisfy the requirements of subdivision (a) by executing and providing to the board a consent and authorization for the Internal Revenue Service to provide to the board under Section 6103 of the Internal Revenue Code, the return filed by the pipeline operator and vessel operator under Section 48.4101-2 of Title 26 of the Code of Federal Regulations. The board may, in its sole discretion, rescind its approval and require a pipeline operator and vessel operator to file reports as specified in subdivision (a)."]
  -- CA:7652.7@RTC7652.7.20024594
  | .ca7652x7 =>
    ["(a) Each pipeline operator and vessel operator shall prepare and file with the board a report in the form as prescribed by the board, which may include, but not be limited to, electronic media showing, for the calendar month, or that monthly period ended during the calendar month as the board may authorize, all of the following:",
    "(1) The amount of motor vehicle fuel delivered to each terminal or refinery.",
    "(2) The location of the terminal or refinery where the motor vehicle fuel was delivered.",
    "(3) The date of delivery.",
    "(4) Any other information required by the board for the proper administration of this part.",
    "The pipeline operator and vessel operator shall file the report on or before the last day of the month following the monthly period to which it relates. To facilitate the administration of this part, the board may require the filing of the reports for other than monthly periods. Reports shall be authenticated in a form or pursuant to methods as may be prescribed by the board.",
    "(b) Upon written approval of the board, a pipeline operator and vessel operator may satisfy the requirements of subdivision (a) by executing and providing to the board a consent and authorization for the Internal Revenue Service to provide to the board under Section 6103 of the Internal Revenue Code, the return filed by the pipeline operator and vessel operator under Section 48.4101-2 of Title 26 of the Code of Federal Regulations. The board may, in its sole discretion, rescind its approval and require a pipeline operator and vessel operator to file reports as specified in subdivision (a)."]
  -- CA:60204.6@RTC60204.6.20083069
  | .ca60204x6 =>
    ["Each train operator shall prepare and file with the board a report in the form as prescribed by the board, which may include, but not be limited to, electronic media showing, for the calendar month, or that monthly period ended during the calendar month as the board may authorize, all of the following:",
    "(a) The amount of diesel fuel delivered into, out of, or within this state.",
    "(b) The location where the diesel fuel was delivered.",
    "(c) The date of delivery.",
    "(d) Any other information required by the board for the proper administration of this part. The train operator shall file the report on or before the last day of the month following the monthly period to which it relates. To facilitate the administration of this part, the board may require the filing of the reports for other than monthly periods. Reports shall be authenticated in a form or pursuant to methods as may be prescribed by the board."]
  -- CA:7652.8@RTC7652.8.20083067
  | .ca7652x8 =>
    ["Each train operator shall prepare and file with the board a report in the form as prescribed by the board, which may include, but not be limited to, electronic media showing, for the calendar month, or that monthly period ended during the calendar month as the board may authorize, all of the following:",
    "(a) The amount of motor vehicle fuel, alcohol, and aircraft jet fuel delivered into, out of, or within this state.",
    "(b) The location where the motor vehicle fuel, alcohol, or aircraft jet fuel was delivered.",
    "(c) The date of delivery.",
    "(d) Any other information required by the board for the proper administration of this part. The train operator shall file the report on or before the last day of the month following the monthly period to which it relates. To facilitate the administration of this part, the board may require the filing of the reports for other than monthly periods. Reports shall be authenticated in a form or pursuant to methods as may be prescribed by the board."]
  -- CA:60107@RTC60107.200245935
  | .ca60107 =>
    ["(a) For the privilege of purchasing diesel fuel exempt from taxes under paragraph (7) of subdivision (a) of Section 60100, each train operator must make a report to the board showing:",
    "(1) The name and permit number of the supplier from whom it purchased undyed diesel fuel and the number of gallons of undyed diesel fuel purchased that is exempt from the tax.",
    "(2) Any other information required by the board.",
    "(b) Each train operator shall prepare and file with the board a report in the form as prescribed by the board, which may include, but not be limited to, electronic media showing the information in subdivision (a) during each quarterly reporting period. The report shall be filed with the board on or before the last day of the calendar month following the close of the quarterly period to which it relates. To facilitate the administration of this part, the board may require the filing of these reports for other than quarterly periods. Reports shall be authenticated in a form or pursuant to methods as may be prescribed by the board.",
    "(c) The board may revoke the train operator’s permit provided for in Section 60106.1 due to the filing of inaccurate or improper reports.",
    "(d) All of the administrative provisions of this part relating to a supplier shall be applicable to a train operator."]
  -- CA:7403.2@RTC7403.2.20024591
  | .ca7403x2 =>
    ["(a) For the privilege of purchasing motor vehicle fuel exempt from taxes under paragraph (11) of subdivision (a) of Section 7401, each train operator must make a report to the board showing:",
    "(1) The name and license number of the supplier from whom it purchased motor vehicle fuel and the number of gallons of motor vehicle fuel purchased that is exempt from the tax.",
    "(2) Any other information required by the board.",
    "(b) Each train operator shall prepare and file with the board a report in the form as prescribed by the board, which may include, but not be limited to, electronic media showing the information in subdivision (a) during each quarterly reporting period. The report shall be filed with the board on or before the last day of the month following the close of the quarterly period to which it relates. To facilitate the administration of this part, the board may require the filing of these reports for other than quarterly periods. Reports shall be authenticated in a form or pursuant to methods as may be prescribed by the board.",
    "(c) All of the administrative provisions of this part relating to a supplier shall be applicable to a train operator.",
    "(d) The board may revoke the train operator’s license provided for in Section 7403.1 due to the filing of inaccurate or improper reports."]
  -- CA:8302@RTC8302.2000105343
  | .ca8302 =>
    ["(a) Each terminal operator shall keep the following information with respect to each rack removal of motor vehicle fuel at each terminal it operates:",
    "(1) The bill of lading or other shipping document.",
    "(2) The volume and date of the removal.",
    "(3) The identity of the person, such as a common carrier, that physically received the fuel.",
    "(4) The identity of the position holder or position holder’s customer.",
    "(5) Any other information required by the Internal Revenue Service pursuant to Section 48.4101-1 of Title 26 of the Code of Federal Regulations.",
    "(b) The terminal operator shall maintain the information described in this section at the terminal from which the removal occurred for at least three months after the removal to which it relates. Thereafter, the terminal operator shall retain the information at a location controlled by the terminal operator for at least four more years."]
  -- CA:60605@RTC60605.200142977
  | .ca60605 =>
    ["(a) Each terminal operator shall keep the following information with respect to each rack removal of diesel fuel at each terminal it operates:",
    "(1) The bill of lading or other shipping document.",
    "(2) The record of whether the diesel fuel was dyed in accordance with the United States Environmental Protection Agency or Internal Revenue Service requirements.",
    "(3) The volume and date of the removal.",
    "(4) The identity of the position holder or position holder’s customer.",
    "(5) The identity of the person, such as a common carrier, that physically received the fuel.",
    "(6) Any other information required by the Internal Revenue Service pursuant to Section 48.4101-1 of Title 26 of the Code of Federal Regulations.",
    "(b) The terminal operator shall maintain the information described in this section at the terminal from which the removal occurred for at least three months after the removal to which it relates. Thereafter, the terminal operator shall retain the information at a location controlled by the terminal operator for at least four more years."]
  -- CA:60043@RTC60043.200551922
  | .ca60043 =>
    ["(a) “Government entity” means this state and its political subdivisions except for a political subdivision that is only an exempt bus operator.",
    "(b) Sections 60146 and 60205.5 do not apply to a government entity if both of the following apply:",
    "(1) The diesel fuel is purchased tax-paid from a supplier or retail vendor.",
    "(2) The tax-paid diesel fuel is used solely for the operation of a diesel-powered highway vehicle within this state."]
  -- CA:60205.5@RTC60205.5.200245940
  | .ca60205x5 =>
    ["(a) Each government entity shall prepare and file with the board a return in the form as prescribed by the board, which may include, but not be limited to, electronic media showing the total number of gallons of dyed diesel fuel and undyed diesel fuel used in a diesel-powered highway vehicle during each calendar month, or the monthly period ending during the calendar month covered by the return, and any other information as the board deems necessary for the proper administration of this part. The person shall file the return on or before the last day of the calendar month following the monthly period to which it relates, together with a remittance payable to the board for the amount of tax due for that period. To facilitate the administration of this part, the board may require the filing of the returns for other than monthly periods. Returns shall be authenticated in a form or pursuant to methods as may be prescribed by the board.",
    "(b) A government entity that has paid diesel fuel tax to a retail vendor that sold the diesel fuel to the government entity shall be allowed a credit on its tax return for the tax paid to the retail vendor."]
  -- CA:60603@RTC60603.200551924
  | .ca60603 =>
    ["(a) Officers or employees of the state, upon presenting appropriate credentials and a written notice to the owner, operator, or agent in charge, are authorized to enter any place and to conduct inspections in accordance with paragraphs (1) to (6), inclusive.",
    "(1) Inspections shall be performed in a reasonable manner and at times that are reasonable under the circumstances, taking into consideration the normal business hours of the place to be entered.",
    "(2) Inspections may be at any place at which taxable diesel fuel is or may be produced or stored or at any inspection site where evidence of activities involving evasion may be discovered. These places may include, but are not limited to, any terminal, any diesel fuel storage facility that is not a terminal, any retail diesel fuel facility, or any designated inspection site.",
    "(3) A designated inspection site is any state highway inspection station, weigh station, agricultural inspection station, mobile station, or other location designated by the state or the Internal Revenue Service to be used as a diesel fuel inspection site. A designated inspection site shall be identified as a diesel fuel inspection site.",
    "(4) Officers or employees may physically inspect, examine, or otherwise search any tank, reservoir, or other container that can or may be used for the production, storage, or transportation of diesel fuel, diesel fuel dyes, or diesel fuel markers. Inspection may also be made of any equipment used for, or in connection with, production, storage, or transportation of diesel fuel, diesel fuel dyes, or diesel fuel markers. This includes any equipment used for the dyeing or marking of diesel fuel. This includes the books and records kept to determine tax liability.",
    "(5) Officers or employees may detain any vehicle, train, or vessel for the purpose of inspecting its fuel tanks and storage tanks. Detainment will be either on the premises under inspection or at a designated inspection site. Detainment may continue for a reasonable period of time as is necessary to determine the amount and composition of the diesel fuel.",
    "(6) Officers or employees may take and remove samples of diesel fuel in reasonable quantities as necessary to determine its composition.",
    "(b) Any person that refuses to allow an inspection may be fined one thousand dollars ($1,000) for each refusal. This penalty is in addition to any other penalty or tax that may be imposed upon that person or any other person liable for tax or penalty."]
  -- CA:60201.3@RTC60201.3.200636440
  | .ca60201x3 =>
    ["(a) A supplier is relieved from liability for diesel fuel tax insofar as the sales of the diesel fuel are represented by accounts which have been found worthless and charged off for income tax purposes. If the supplier has previously paid the amount of the tax, he or she may, under the rules and regulations prescribed by the board, take a credit in that amount. If those accounts are thereafter in whole or in part collected by the supplier, the gallons of diesel fuel represented by the amounts collected shall be included in the first return filed after that collection and the amount of the tax thereon shall be paid with the return. The board may, at its option, require the supplier to submit periodic reports listing accounts delinquent for a 90-day period or more.",
    "(b) Any customer of a supplier who has failed to pay for diesel fuel purchased and for which the supplier has been allowed a credit under subdivision (a) is liable to the state for the diesel fuel tax as an unlicensed supplier and the tax, applicable penalties, and interest become immediately due and payable under the unlicensed persons provisions contained in Article 6 (commencing with Section 60360) of Chapter 6. The notice of determination issued under Section 60361 shall be given to the customer within three years of the last day of the calendar month following the reporting period for which the supplier took a credit for the tax previously paid on the customer’s account or within three years after the date a refund of the tax was paid."]
  -- CA:7658.5@RTC7658.5.2000105312
  | .ca7658x5 =>
    ["Every payment on a delinquent tax shall be applied as follows:",
    "(a) First, to any interest due on the tax.",
    "(b) Second, to any penalty imposed by this part.",
    "(c) The balance, if any, to the tax itself."]
  -- CA:30181@RTC30181.202143220
  | .ca30181 =>
    ["(a) If any tax imposed upon cigarettes under this part is not paid through the use of stamps or meter impressions, the tax shall be due and payable monthly on or before the 25th day of the month following the calendar month in which a distribution of cigarettes occurs, or in the case of a sale of cigarettes on the facilities of a common carrier for which the tax is imposed pursuant to Section 30104, the tax shall be due and payable monthly on or before the 25th day of the month following the calendar month in which a sale of cigarettes on the facilities of the carrier occurs.",
    "(b) Each distributor of tobacco products shall file a return using electronic media in the form, as prescribed by the department respecting the distributions of tobacco products and their wholesale cost during the preceding month, and any other information as the department may require to carry out this part. The return shall be filed with the department on or before the 25th day of the calendar month following the close of the monthly period for which it relates, together with a remittance payable to the department, of the amount of tax, if any, due under Article 2 (commencing with Section 30121) or Article 3 (commencing with Section 30131) of Chapter 2 for that period.",
    "(c) To facilitate the administration of this part, the department may require the filing of the returns for longer than monthly periods.",
    "(d) Returns shall be authenticated in a form or pursuant to methods as may be prescribed by the department."]
  -- CA:7338@RTC7338.200010532
  | .ca7338 =>
    ["“Supplier” includes any person who is any of the following:",
    "(a) Blender, as defined in Section 7308.",
    "(b) Enterer, as defined in Section 7311.",
    "(c) Position holder, as defined in Section 7332.",
    "(d) Refiner, as defined in Section 7334.",
    "(e) Terminal operator, as defined in Section 7340.",
    "(f) Throughputter, as defined in Section 7341."]
  -- CA:60033@RTC60033.199491217
  | .ca60033 =>
    ["“Supplier” includes any person who is any of the following:",
    "(a) Blender, as defined in Section 60012.",
    "(b) Enterer, as defined in Section 60013.",
    "(c) Position holder, as defined in Section 60010.",
    "(d) Refiner, as defined in Section 60011.",
    "(e) Terminal operator, as defined in Section 60009.",
    "(f) Throughputter, as defined in Section 60035."]
  -- CA:60181@RTC60181.200142963
  | .ca60181 =>
    ["The board may revoke any of the following licenses:",
    "(a) Any supplier’s license held by a person who does not engage in, or who discontinues, the removal, entry, or sale of diesel fuel, producing of blended diesel fuel, owning or holding inventory position of diesel fuel, or owning or operating a refinery or terminal as any of the following:",
    "(1) A blender, as defined in Section 60012.",
    "(2) An enterer, as defined in Section 60013.",
    "(3) A positionholder, as defined in Section 60010.",
    "(4) A refiner, as defined in Section 60011.",
    "(5) A terminal operator, as defined in Section 60009.",
    "(6) A throughputter, as defined in Section 60035.",
    "(b) Any interstate user’s license held by a person who does not engage in, or who discontinues, using diesel fuel as an “interstate user” as defined in Section 60111.",
    "(c) Any ultimate vendor’s license held by a person who does not engage in, or who discontinues, selling undyed diesel fuel as an “ultimate vendor” as defined in Section 60036.",
    "(d) Any exempt bus operator’s license held by a person who does not engage in, or who discontinues, using diesel fuel as an “exempt bus operator” as defined in Section 60040.",
    "(e) Any qualified highway vehicle operator’s license held by a person who does not engage in, or who discontinues, the delivery of diesel fuel subject to the backup tax into fuel tanks of diesel-powered highway vehicles as a qualified highway vehicle operator as defined in Section 60027.",
    "(f) Any government entity’s license held by a government entity that does not engage in, or that discontinues using diesel fuel in, the operation of a diesel-powered highway vehicle upon the state’s highways."]
  -- CA:7506@RTC7506.2000105310
  | .ca7506 =>
    ["The board may revoke any supplier’s license held by a person who does not engage in, or who discontinues, the removal, entry, or sale of motor vehicle fuel, producing of blended motor vehicle fuel, owning or holding inventory position of motor vehicle fuel, or owning or operating a refinery or terminal as any of the following:",
    "(a) A blender, as defined in Section 7308.",
    "(b) An enterer, as defined in Section 7311.",
    "(c) A position holder, as defined in Section 7332.",
    "(d) A refiner, as defined in Section 7334.",
    "(e) A terminal operator, as defined in Section 7340.",
    "(f) A throughputter, as defined in Section 7341."]
  -- CA:60151@RTC60151.199491217
  | .ca60151 =>
    ["(a) A person shall be licensed if that person is engaged in the activity of an “ultimate vendor” of diesel fuel. It is unlawful for any person to act as an ultimate vendor without first securing a license.",
    "(b) If a person is a supplier and an ultimate vendor, the supplier’s license may cover the ultimate vendor activities."]
  -- CA:60161@RTC60161.200142961
  | .ca60161 =>
    ["(a) Every person before becoming a qualified highway vehicle operator shall apply to the board for a license authorizing the person to engage in business as a qualified highway vehicle operator. A license shall be issued only to a person who is qualified to use dyed diesel fuel on the highway by the Internal Revenue Service under Section 48.4082-4 of Title 26 of the Code of Federal Regulations.",
    "(b) If the person is already licensed as an exempt bus operator, government entity, or interstate user, the person does not need a separate qualified highway vehicle operator’s license."]
  -- CA:60171@RTC60171.199491217
  | .ca60171 =>
    ["The board may refuse to issue any license in either of the following circumstances:",
    "(a) If the application therefor is filed by an applicant who formerly held any license under this part that, prior to the time of filing the application, has been revoked for cause by the board.",
    "(b) If the board determines that the application therefor is not filed in good faith or made by the real person in interest."]
  -- CA:7491@RTC7491.2000105310
  | .ca7491 =>
    ["The board may refuse to issue a license under this part:",
    "(a) If the application therefor is filed by an applicant who formerly held any license under this part which, prior to the time of filing the application, has been revoked for cause by the board; or",
    "(b) If the board determines that the application therefor is not filed in good faith or made by the real person in interest."]
  -- CA:7361@RTC7361.200010534
  | .ca7361 =>
    ["(a) For the privilege of storing, for the purpose of removal, sale, or use, every distributor owning motor vehicle fuel on January 1, 2002, shall pay a tax of eighteen cents ($0.18) for each gallon of motor vehicle fuel according to the volumetric measure thereof, on which a tax has not been imposed under Part 2 (commencing with Section 7301) as in effect on December 31, 2001, and tax would have been imposed on any prior removal, entry, or sale of motor vehicle fuel had Sections 7360 to 7363, inclusive, applied to motor vehicle fuel for the period before January 1, 2002.",
    "(b) For purposes of subdivision (a):",
    "(1) “Storing” includes the possession in a storage facility, except an approved terminal or refinery, of motor vehicle fuel as well as the motor vehicle fuel purchased from and invoiced by the seller prior to January 1, 2002, and in transit on that date.",
    "(2) “Owning” means having title to the motor vehicle fuel.",
    "(3) “Distributor” means any person who was required to be licensed as a distributor under Part 2 (commencing with Section 7301) as in effect on December 31, 2001."]
  -- CA:60050.1@RTC60050.1.199491217
  | .ca60050x1 =>
    ["(a) For the privilege of storing, for the purpose of removal, sales, or use, every wholesaler owning undyed diesel fuel on July 1, 1995, shall pay a tax of eighteen cents ($0.18) for each gallon of undyed diesel fuel according to the volumetric measure thereof, on which a tax has not been imposed under Part 3 (commencing with Section 8601) as in effect on June 30, 1995, and tax would have been imposed on any prior removal, entry, or sale of undyed diesel fuel had Sections 60050 to 60061, inclusive, applied to undyed diesel fuel for the period before July 1, 1995.",
    "(b) For purposes of subdivision (a):",
    "(1) “Storing” includes the possession in a storage facility, except an approved terminal or refinery, or a container of any kind, including the fuel tanks of motor vehicles, of undyed diesel fuel and the undyed diesel fuel purchased from and invoiced by the seller prior to July 1, 1995, and in transit on that date.",
    "(2) “Owning” means having title to the undyed diesel fuel.",
    "(3) “Wholesaler” means any person who sells diesel fuel in this state for resale to a retailer or to a person who is not a retailer and subsequently uses the diesel fuel and was required to be licensed under Part 3 (commencing with Section 8601) as a wholesaler as in effect on June 30, 1995."]
  -- CA:7653@RTC7653.200142930
  | .ca7653 =>
    ["(a) Each person subject to the tax imposed under Section 7361, on or before February 28, 2002, shall prepare and file with the board, on forms prescribed by the board, a return showing the total number of gallons of motor vehicle fuel owned by the person on January 1, 2002, for which a tax has not been imposed under Part 2 (commencing with Section 7301) as in effect on December 31, 2001, the amount of the tax imposed, and any other information that the board deems necessary for the proper administration of this part. The return shall be accompanied by a remittance payable to the Controller in the amount of tax due.",
    "(b) Any distributor, as defined in paragraph (3) of subdivision (b) of Section 7361, who has tax-paid motor vehicle fuel in the bulk transfer/terminal system on January 1, 2002, which was purchased prior to January 1, 2002, shall report the tax-paid gallons on the subdivision (a) return. The amount of taxes paid on the tax-paid gallons shall constitute a credit against the amount of taxes due and payable on the subdivision (a) return, or on the supplier’s January 2002 return required under Section 7651, and for each succeeding return until the credit is fully utilized."]
  -- CA:60201.1@RTC60201.1.199491217
  | .ca60201x1 =>
    ["Each person subject to the tax imposed under Section 60050.1, on or before September 30, 1995, shall prepare and file with the board, on forms prescribed by the board, a return showing the total number of gallons of undyed diesel fuel owned by the person on July 1, 1995, for which a tax has not been imposed under Part 3 (commencing with Section 8601) as in effect on June 30, 1995, the amount of the tax imposed, and any other information that the board deems necessary for the proper administration of this part.",
    "The return shall be accompanied by a remittance payable to the board in the amount of tax due."]
  -- CA:7361.1@RTC7361.1.2011626
  | .ca7361x1 =>
    ["(a) For the privilege of storing, for the purpose of sale, each supplier, wholesaler, and retailer owning 1,000 or more gallons of tax-paid motor vehicle fuel, other than aviation gasoline, on July 1, 2010, shall pay a storage tax of seventeen and three-tenths cents ($0.173) per gallon of tax-paid motor vehicle fuel, other than aviation gasoline, in storage according to the volumetric measure thereof.",
    "(b) For purposes of this section:",
    "(1) “Owning” means having title to the motor vehicle fuel, other than aviation gasoline.",
    "(2) “Retailer” means any person who sells motor vehicle fuel, other than aviation gasoline, in this state to a person who subsequently uses the motor vehicle fuel, other than aviation gasoline.",
    "(3) “Storing” includes the ownership or possession of tax-paid motor vehicle fuel, other than aviation gasoline, outside of the bulk transfer or terminal system, including the holding of tax-paid motor vehicle fuel, other than aviation gasoline, for sale at wholesale or retail locations stored in a container of any kind, including railroad tank cars and trucks or trailer cargo tanks. “Storing” also includes tax-paid motor vehicle fuel, other than aviation gasoline, purchased from and invoiced by the seller, and tax-paid motor vehicle fuel, other than aviation gasoline removed from a terminal or entered into by a supplier, prior to the date specified in subdivision (a) and in transit on that date.",
    "(4) “Wholesaler” means any person who sells motor vehicle fuel, other than aviation gasoline, in this state for resale to a retailer or to a person who is not a retailer and subsequently uses the motor vehicle fuel, other than aviation gasoline."]
  -- CA:7361.2@RTC7361.2.2017526
  | .ca7361x2 =>
    ["(a) For the privilege of storing, for the purpose of sale, each supplier, wholesaler, and retailer owning 1,000 or more gallons of tax-paid motor vehicle fuel on November 1, 2017, shall pay a storage tax, the rate of which shall be determined by the board pursuant to the difference in the rate of the tax on motor vehicle fuel in effect on October 31, 2017, and the rate in effect on November 1, 2017, on tax-paid motor vehicle fuel in storage according to the volumetric measure thereof.",
    "(b) For purposes of this section:",
    "(1) “Owning” means having title to the motor vehicle fuel.",
    "(2) “Retailer” means any person who sells motor vehicle fuel in this state to a person who subsequently uses the motor vehicle fuel.",
    "(3) “Storing” includes the ownership or possession of tax-paid motor vehicle fuel outside of the bulk transfer/terminal system, including the holding of tax-paid motor vehicle fuel for sale at wholesale or retail locations stored in a container of any kind, including railroad tank cars and trucks or trailer cargo tanks. “Storing” also includes tax-paid motor vehicle fuel purchased from and invoiced by the seller, and tax-paid motor vehicle fuel removed from a terminal or entered into by a supplier, prior to the date specified in subdivision (a) and in transit on that date.",
    "(4) “Wholesaler” means any person who sells diesel fuel in this state for resale to a retailer or to a person who is not a retailer and subsequently uses the motor vehicle fuel."]
  -- CA:60050.2@RTC60050.2.2017533
  | .ca60050x2 =>
    ["(a) For the privilege of storing, for the purpose of sale, each supplier, wholesaler, and retailer owning 1,000 or more gallons of tax-paid diesel fuel on November 1, 2017, shall pay a storage tax of twenty cents ($0.20) per gallon of tax-paid diesel fuel in storage according to the volumetric measure thereof.",
    "(b) For purposes of this section:",
    "(1) “Owning” means having title to the diesel fuel.",
    "(2) “Retailer” means any person who sells diesel fuel in this state to a person who subsequently uses the diesel fuel.",
    "(3) “Storing” includes the ownership or possession of tax-paid diesel fuel outside of the bulk transfer/terminal system, including the holding of tax-paid diesel fuel for sale at wholesale or retail locations stored in a container of any kind, including railroad tank cars and trucks or trailer cargo tanks. “Storing” also includes tax-paid diesel fuel purchased from and invoiced by the seller, and tax-paid diesel fuel removed from a terminal or entered into by a supplier, prior to the date specified in subdivision (a) and in transit on that date.",
    "(4) “Wholesaler” means any person who sells diesel fuel in this state for resale to a retailer or to a person who is not a retailer and subsequently uses the diesel fuel."]
  -- CA:60052@RTC60052.200142949
  | .ca60052 =>
    ["The tax specified in Section 60050 is also imposed on all of the following:",
    "(a) The removal of diesel fuel in this state from any refinery if either of the following applies:",
    "(1) The removal is by bulk transfer and the refiner or the owner of the diesel fuel immediately before the removal is not a diesel fuel registrant.",
    "(2) The removal is at the refinery rack.",
    "(b) The entry of diesel fuel into this state for sale, consumption, use, or warehousing if either of the following applies:",
    "(1) The entry is by bulk transfer and the enterer is not a diesel fuel registrant.",
    "(2) The entry is not by bulk transfer.",
    "(c) The removal or sale of diesel fuel in this state to an unregistered person unless there was a prior taxable removal, entry, or sale of the diesel fuel.",
    "(d) The removal or sale of blended diesel fuel in this state by the blender thereof. The number of gallons of blended diesel fuel subject to tax is the difference between the total number of gallons of blended diesel fuel removed or sold and the number of gallons of previously taxed diesel fuel used to produce the blended diesel fuel."]
  -- CA:7363@RTC7363.200010534
  | .ca7363 =>
    ["The tax specified in Section 7360 is also imposed on all of the following:",
    "(a) The removal of motor vehicle fuel in this state from any refinery if either of the following applies:",
    "(1) The removal is by bulk transfer and the refiner or the owner of the motor vehicle fuel immediately before the removal is not a licensed supplier.",
    "(2) The removal is at the refinery rack.",
    "(b) The entry of motor vehicle fuel into this state for sale, consumption, use, or warehousing if either of the following applies:",
    "(1) The entry is by bulk transfer and the enterer is not a licensed supplier.",
    "(2) The entry is not by bulk transfer.",
    "(c) The removal or sale of motor vehicle fuel in this state to an unlicensed person unless there was a prior taxable removal, entry, or sale of the motor vehicle fuel.",
    "(d) The removal or sale of blended motor vehicle fuel in this state by the blender thereof. The number of gallons of blended motor vehicle fuel subject to tax is the difference between the total number of gallons of blended motor vehicle fuel removed or sold and the number of gallons of previously taxed motor vehicle fuel used to produce the blended motor vehicle fuel."]
  -- CA:7370@RTC7370.200010534
  | .ca7370 =>
    ["The terminal operator is jointly and severally liable for the tax imposed under Section 7362 if both of the following apply:",
    "(a) The position holder with respect to the motor vehicle fuel is a person other than the terminal operator and is not a licensed supplier.",
    "(b) The terminal operator has not met the conditions of Section 7371."]
  -- CA:7371@RTC7371.200010534
  | .ca7371 =>
    ["A terminal operator is not liable for tax under Section 7370, if at the time of the removal, all of the following apply:",
    "(a) The terminal operator is a licensed supplier.",
    "(b) The terminal operator has an unexpired notification certificate from the position holder as required by the Internal Revenue Service.",
    "(c) The terminal operator has no reason to believe that any information in the certificate is false."]
  -- CA:60059@RTC60059.199491217
  | .ca60059 =>
    ["The terminal operator is jointly and severally liable for the tax imposed under Section 60051 if both of the following apply:",
    "(a) The position holder with respect to the diesel fuel is a person other than the terminal operator and is not a diesel fuel registrant.",
    "(b) The terminal operator has not met the conditions of Section 60060."]
  -- CA:60060@RTC60060.199491217
  | .ca60060 =>
    ["A terminal operator is not liable for tax under Section 60059, if at the time of the removal, all of the following apply:",
    "(a) The terminal operator is a diesel fuel registrant.",
    "(b) The terminal operator has an unexpired notification certificate from the position holder as required by the Internal Revenue Service.",
    "(c) The terminal operator has no reason to believe that any information in the certificate is false."]
  -- CA:7372@RTC7372.200142920
  | .ca7372 =>
    ["(a) The board may accept from the person who receives motor vehicle fuel removed at a refinery or terminal rack an amount equal to the tax due and required to be paid by the refiner or positionholder upon the removal of the motor vehicle fuel from a refinery or terminal rack, as if the amount were payment of the tax by the refiner or positionholder under Section 7362 or 7363, as the case may be, if the Internal Revenue Service authorizes payment of federal fuel taxes by the receiving party under a two-party exchange agreement or similar arrangement.",
    "(b) The refiner or positionholder shall remain primarily liable for payment of the tax imposed by Section 7362 or 7363 for motor vehicle fuel removed at the refinery or terminal rack, as the case may be, plus any penalty or interest, until the amount is finally paid and credited to the account of the responsible refiner or positionholder; provided, however, that the board, at its discretion, may relieve the refiner or positionholder from primary liability for payment of tax imposed by Section 7362 or 7363 and hold another person primarily liable for the tax if (1) the Internal Revenue Service authorizes payment of fuel taxes by the receiving party under a two-party exchange agreement, and (2) under the Internal Revenue Service approach to two-party exchange agreements, another person is primarily liable for payment of the tax, and (3) the board elects to follow the Internal Revenue Service approach.",
    "(c) The board may adopt those regulations as it deems appropriate to carry out this section."]
  -- CA:60063@RTC60063.200636438
  | .ca60063 =>
    ["(a) The board may accept from the person who receives diesel fuel removed at a refinery or terminal rack an amount equal to the tax due and required to be paid by the refiner or positionholder upon the removal of the diesel fuel from a refinery or terminal rack, as if the amount were payment of the tax by the refiner or positionholder under Section 60051 or 60052, as the case may be, if the Internal Revenue Service authorizes payment of federal fuel taxes by the receiving party under a two-party exchange agreement or similar arrangement.",
    "(b) The refiner or positionholder shall remain primarily liable for payment of the tax imposed by Section 60051 or 60052 for diesel fuel removed at the refinery or terminal rack, as the case may be, plus any penalty or interest, until the amount is finally paid and credited to the account of the responsible refiner or positionholder; provided, however, that the board, at its discretion, may relieve the refiner or positionholder from primary liability for payment of tax imposed by Section 60051 or 60052 and hold another person primarily liable for the tax if (i) the Internal Revenue Service authorizes payment of fuel taxes by the receiving party under a two-party exchange agreement, and (ii) under the Internal Revenue Service approach to a two-party exchange agreement, another person is primarily liable for payment of the tax, and (iii) the board elects to follow the Internal Revenue Service approach.",
    "(c) The board may adopt those regulations as it deems appropriate to carry out this section."]
  -- CA:7373@RTC7373.200142921
  | .ca7373 =>
    ["(a) For the purpose of the proper administration of this part and to prevent evasion of the tax, unless the contrary is established, it shall be presumed that all motor vehicle fuel received at a terminal in this state, imported into this state, or refined and placed into storage for removal at a refinery in this state or blended motor vehicle fuel blended or converted in this state and no longer in the possession of the supplier has been removed or sold by the supplier.",
    "(b) The presumption shall not apply if the supplier proves to the satisfaction of the board that both:",
    "(1) The supplier has exercised ordinary care in entrusting control or possession of the motor vehicle fuel to another person.",
    "(2) The person to whom the supplier has entrusted the control or possession of the motor vehicle fuel as bailee, consignee, employee, or agent, caused a removal or sale by the act of converting to that person’s own use the motor vehicle fuel so entrusted to that person by the supplier.",
    "(c) If the supplier proves to the satisfaction of the board, the existence of both of the circumstances in paragraphs (1) and (2) of subdivision (b), then the person who converted the motor vehicle fuel to his or her own use, as well as any other person receiving that motor vehicle fuel with the knowledge that it was so converted, shall be liable for payment of the tax imposed upon that removal or sale, and all of those persons shall be considered as suppliers for the purpose of Chapter 5 (commencing with Section 7651) or Chapter 6 (commencing with Section 7851) of this part."]
  -- CA:60064@RTC60064.200142954
  | .ca60064 =>
    ["(a) For the purpose of the proper administration of this part and to prevent evasion of the tax, unless the contrary is established, it shall be presumed that all diesel fuel received at a terminal in this state, imported into this state, or refined and placed into storage for removal at a refinery in this state or blended diesel fuel blended or converted in this state and no longer in the possession of the supplier has been removed or sold by the supplier.",
    "(b) The presumption shall not apply if the supplier proves to the satisfaction of the board that both:",
    "(1) The supplier has exercised ordinary care in entrusting control or possession of the diesel fuel to another person.",
    "(2) The person to whom the supplier has entrusted the control or possession of the diesel fuel as bailee, consignee, employee, or agent, caused a removal or sale by the act of converting to that person’s own use the diesel fuel so entrusted to that person by the supplier.",
    "(c) If the supplier proves to the satisfaction of the board, the existence of both of the circumstances in paragraphs (1) and (2) of subdivision (b), then the person who converted the diesel fuel to his or her own use, as well as any other person receiving that diesel fuel with the knowledge that it was so converted, shall be liable for payment of the tax imposed upon the removal or sale, and all those persons shall be considered as suppliers for the purpose of Chapter 6 (commencing with Section 60201) or Chapter 7 (commencing with Section 60401) of this part."]
  -- CA:60022@RTC60022.200360517
  | .ca60022 =>
    ["(a) “Diesel fuel” means any liquid that is commonly or commercially known or sold as a fuel that is suitable for use in a diesel-powered highway vehicle. A liquid meets this requirement if, without further processing or blending, the liquid has practical and commercial fitness for use in the engine of a diesel-powered highway vehicle.",
    "However, a liquid does not possess this practical and commercial fitness solely by reason of its possible or rare use as a fuel in the engine of a diesel-powered highway vehicle.",
    "“Diesel fuel” does not include kerosene, gasoline, liquified petroleum gas, natural gas in liquid or gaseous form, or alcohol.",
    "(b) This section shall become operative on January 1, 2007."]
  -- CA:60023@RTC60023.200185
  | .ca60023 =>
    ["(a) “Blended diesel fuel” means any mixture of diesel fuel with respect to which tax has been imposed and any other liquid (such as kerosene) on which tax has not been imposed (other than diesel fuel dyed in accordance with United States Environmental Protection Agency or Internal Revenue Service rules). Blended diesel fuel also means any conversion of a liquid into diesel fuel. “Conversion of a liquid into diesel fuel” occurs when any liquid that is not included in the definition of diesel fuel and that is outside the bulk transfer/terminal system is sold as diesel fuel, delivered as diesel fuel, or represented to be diesel fuel.",
    "(b) This section shall become operative on January 1, 2007."]
  -- CA:7337@RTC7337.200142915
  | .ca7337 =>
    ["“Sale” means:",
    "(a) The transfer of title to motor vehicle fuel (other than motor vehicle fuel in a terminal) to a buyer for consideration, which may consist of money, services, or other property.",
    "(b) The transfer of the inventory position in the motor vehicle fuel in a terminal if the buyer becomes the position holder with respect to the motor vehicle fuel."]
  -- CA:60048@RTC60048.200142945
  | .ca60048 =>
    ["“Sale” means:",
    "(a) The transfer of title to diesel fuel (other than diesel fuel in a terminal) to a buyer for consideration, which may consist of money, services, or other property.",
    "(b) The transfer of the inventory position in the diesel fuel in a terminal if the buyer becomes the positionholder with respect to the diesel fuel."]
  -- CA:7320@RTC7320.200142912
  | .ca7320 =>
    ["“Highway vehicle operator/fueler” includes:",
    "(a) Any person that owns, operates, or otherwise controls a motor vehicle fuel-powered highway vehicle and delivers, or causes to be delivered, motor vehicle fuel or any liquid into the fuel tank of a motor vehicle fuel-powered highway vehicle; or",
    "(b) Any person who sells motor vehicle fuel on which a claim for refund has been allowed, or who sells and delivers or causes to be delivered into the fuel tank of a motor vehicle fuel-powered highway vehicle any liquid on which tax has not been imposed."]
  -- CA:60034@RTC60034.200142942
  | .ca60034 =>
    ["“Highway vehicle operator/fueler” includes:",
    "(a) Any person, other than a qualified highway vehicle operator, that owns, operates, or otherwise controls a diesel-powered highway vehicle and delivers, or causes to be delivered, diesel fuel or any liquid into the fuel tank of a diesel-powered highway vehicle; or",
    "(b) Any person who sells diesel fuel on which a claim for refund has been allowed, or who sells and delivers or causes to be delivered in the fuel tank of a diesel-powered highway vehicle dyed diesel fuel or any liquid on which tax has not been imposed."]
  -- CA:60058@RTC60058.200142952
  | .ca60058 =>
    ["The tax specified in Section 60050 is imposed as a backup tax as follows:",
    "(a) On the delivery into the fuel tank of a diesel-powered highway vehicle of:",
    "(1) Any diesel fuel that contains a dye.",
    "(2) Any diesel fuel on which a claim for refund has been allowed.",
    "(3) Any liquid on which tax has not been imposed by this part, Part 2 (commencing with Section 7301), or Part 3 (commencing with Section 8601).",
    "(b) On the sale of any diesel fuel on which a claim for refund has been allowed.",
    "(c) On the sale and delivery into the fuel tank of a diesel-powered highway vehicle of any diesel fuel that contains a dye or any liquid on which tax has not been imposed by this part, Part 2 (commencing with Section 7301), or Part 3 (commencing with Section 8601).",
    "(d) For the purposes of this section, aircraft jet fuel on which tax has been imposed only pursuant to Part 2, Chapter 2.5 (commencing with Section 7385) shall be deemed to be a liquid on which tax has not been imposed by Part 2 (commencing with Section 7301)."]
  -- CA:7364@RTC7364.200142919
  | .ca7364 =>
    ["The tax specified in Section 7360 is imposed as a backup tax as follows:",
    "(a) On the delivery into the fuel tank of a motor vehicle fuel-powered highway vehicle of:",
    "(1) Any motor vehicle fuel on which a claim for refund has been allowed; or",
    "(2) Any liquid on which tax has not been imposed by this part, Part 3 (commencing with Section 8601), or Part 31 (commencing with Section 60001).",
    "(b) On the sale of any motor vehicle fuel on which a claim for refund has been allowed.",
    "(c) On the sale and delivery into the fuel tank of a motor vehicle fuel-powered highway vehicle of any liquid on which tax has not been imposed by this part, Part 3 (commencing with Section 8601), or Part 31 (commencing with Section 60001)."]
  -- CA:60100@RTC60100.199555574
  | .ca60100 =>
    ["(a) The provisions of this part requiring the payment of taxes do not apply to any of the following:",
    "(1) The removal from a terminal or refinery of, or the entry or sale of, any diesel fuel if all of the following apply:",
    "(A) The person otherwise liable for tax is a diesel fuel registrant.",
    "(B) In the case of a removal from a terminal, the terminal is an approved terminal.",
    "(C) The diesel fuel satisfies the dyeing and marking requirements of Section 60101.",
    "(2) Any entry or removal from a terminal or refinery of taxable diesel fuel transferred in bulk to a refinery or terminal if the persons involved (including the terminal operator) are registered.",
    "(3) The removal of diesel fuel if all of the following apply:",
    "(A) The diesel fuel is removed by railroad car from an approved refinery and is received at an approved terminal.",
    "(B) The refinery and the terminal are operated by the same diesel fuel registrant.",
    "(C) The refinery is not served by pipeline (other than a pipeline for the receipt of crude oil) or vessel.",
    "(4) Diesel fuel which, pursuant to the contract of sale, is required to be shipped and is shipped to a point outside of this state by a supplier by means of any of the following:",
    "(A) Facilities operated by the supplier.",
    "(B) Delivery by the supplier to a carrier, customs broker, or forwarding agent, whether hired by the purchaser or not, for shipment to the out-of-state point.",
    "(C) Delivery by the supplier to any vessel clearing from a port of this state for a port outside of this state and actually exported from this state in the vessel.",
    "(5) Backup tax does not apply to delivery of diesel fuel into the fuel tank of a diesel-powered highway vehicle as provided in Section 60058 for any of the following:",
    "(A) Use on a farm for farming purposes.",
    "(B) Use in an exempt bus operation.",
    "(C) Use in a diesel-powered highway vehicle that is operated off the highway.",
    "(D) Use in a diesel-powered highway vehicle that is owned and operated by a government entity.",
    "(E) Use by the United States and its agencies and instrumentalities.",
    "(6) Diesel fuel sold by credit card certified by the United States Department of State to any consulate officer or consulate employee of a foreign government who is not engaged in any private occupation for gain within this state, who uses the diesel fuel in a motor vehicle which is registered with the United States Department of State, and whose government has done either of the following:",
    "(A) Entered into a treaty with the United States providing for the exemption of its representatives from national, state, and municipal taxes.",
    "(B) Granted a similar exemption to representatives of the United States.",
    "(7) Diesel fuel sold by a supplier to a train operator for use in a diesel-powered train or for other off-highway use and the supplier has on hand an exemption certificate from the train operator.",
    "(8) Diesel fuel sold by a supplier to the United States and its agencies and instrumentalities.",
    "(b) For purposes of this section:",
    "(1) “Carrier” means a person or firm engaged in the business of transporting for compensation property owned by other persons, and includes both common and contract carriers.",
    "(2) “Forwarding agent” means a person or firm engaged in the business of preparing property for shipment or arranging for its shipment."]
  -- CA:7401@RTC7401.200010538
  | .ca7401 =>
    ["(a) The provisions of this part requiring the payment of motor vehicle fuel taxes do not apply to any of the following:",
    "(1) Any entry or removal from a terminal or refinery of motor vehicle fuel transferred in bulk to a refinery or terminal if the persons involved (including the terminal operator) are licensed suppliers.",
    "(2) The removal of motor vehicle fuel, if all of the following apply:",
    "(A) The motor vehicle fuel is removed by railroad car from an approved refinery and is received at an approved terminal.",
    "(B) The refinery and the terminal are operated by the same licensed supplier.",
    "(C) The refinery is not served by pipeline (other than a pipeline for the receipt of crude oil) or vessel.",
    "(3) Motor vehicle fuel which, pursuant to the contract of sale, is required to be shipped and is shipped to a point outside of this state by a supplier by means of any of the following:",
    "(A) Facilities operated by the supplier.",
    "(B) Delivery by the supplier to a carrier, customs broker, or forwarding agency, whether hired by the purchaser or not, for shipment to the out-of-state point.",
    "(C) Delivery by the supplier to any vessel clearing from a port of this state for a port outside of this state and actually exported from this state in the vessel.",
    "(4) Motor vehicle fuel sold by credit card certified by the United States Department of State to any consulate officer or consulate employee of a foreign government who is not engaged in any private occupation for gain within this state, who uses the motor vehicle fuel in a motor vehicle that is registered with the United States Department of State, and whose government has done either of the following:",
    "(A) Entered into a treaty with the United States providing for the exemption of its representatives from national, state, and municipal taxes.",
    "(B) Granted a similar exemption to representatives of the United States.",
    "(5) Motor vehicle fuel sold to the United States armed forces for use in ships or aircraft, or for use outside this state.",
    "(6) Gasoline blendstocks removed from a pipeline or vessel, when the gasoline blendstocks are received by a licensed industrial user.",
    "(7) Any entry or removal from a terminal or refinery of gasoline blendstocks that are received at an approved terminal or refinery if the person otherwise liable for the tax is a licensed supplier.",
    "(8) Any entry or removal from a terminal or refinery of gasoline blendstocks not in connection with a sale if the person otherwise liable for the tax is a licensed supplier and the person does not use the gasoline blendstocks to produce finished gasoline.",
    "(9) Any entry or removal from a terminal or refinery of gasoline blendstocks in connection with a sale if the person otherwise liable for the tax is a licensed supplier and at the time of sale, such person has an unexpired exemption certificate described in Section 7402 from the buyer and has no reason to believe any information in the certificate is false.",
    "(10) If paragraph (8) or (9) applied to the removal or entry of gasoline blendstocks, any resale made of gasoline blendstocks, when the person has an unexpired exemption certificate described in Section 7402 from the buyer and has no reason to believe any information in the certificate is false.",
    "(11) Motor vehicle fuel sold by a supplier to a train operator for use in a motor vehicle fuel-powered train or for other off-highway use and the supplier has on hand an exemption certificate described in Section 7403 from the train operator.",
    "(b) For purposes of this section:",
    "(1) “Carrier” means a person or firm engaged in the business of transporting for compensation property owned by other persons, and includes both common and contract carriers.",
    "(2) “Forwarding agent” means a person or firm engaged in the business of preparing property for shipment or arranging for its shipment."]
  -- CA:7402@RTC7402.200010538
  | .ca7402 =>
    ["(a) The certificate to be provided by a buyer of gasoline blendstocks consists of a statement that is signed under penalty of perjury by a person with authority to bind the buyer. A new certificate must be given if any information in the current certificate changes. The certificate may be included as part of any business records normally used to document a sale. The certificate expires on the earliest of the following dates:",
    "(1) The date one year after the effective date of the certificate.",
    "(2) The date a new certificate is provided by the buyer to the seller.",
    "(b) An exemption certificate for gasoline blendstocks that states that the blendstocks will not be used to produce finished gasoline shall contain that information and be in the form as the board may prescribe."]
  -- CA:7403@RTC7403.200010538
  | .ca7403 =>
    ["(a) The certificate to be provided by a train operator consists of a statement that is signed under penalties of perjury by a person with authority to bind the buyer. A new certificate must be given if any information in the current certificate changes. The certificate may be included as part of any business records normally used to document a sale.",
    "(b) An exemption certificate for motor vehicle fuel used in a motor vehicle fuel-powered train or for other off-highway use shall contain that information and be in the form as the board may prescribe."]
  -- CA:60039@RTC60039.20252172
  | .ca60039 =>
    ["(a) “Exempt bus operation” consists of the following:",
    "(1) Any transit district, transit authority, city, or county owning and operating a local transit system itself or through a wholly owned nonprofit corporation.",
    "(2) Any private entity providing transportation services for the transportation of people under contract or agreement, except general franchise agreements, with a public agency authorized to provide public transportation services, only for diesel fuel consumed while providing services under those contracts or agreements entered into subsequent to January 1, 1979.",
    "(3) Any passenger stage corporation subject to the jurisdiction of the Public Utilities Commission when the motor vehicles of the passenger stage corporation are exclusively operated in urban or suburban areas or between cities in close proximity for the transportation of persons for hire, compensation, or profit. However, the exemption is not extended to any line or lines operated by the passenger stage corporation that exceed 50 miles of one-way route mileage.",
    "(4) Any common carrier of passengers operating exclusively on any line or lines within the limits of a single city between fixed termini or over a regular route, 98 percent of whose operations, as measured by total route mileage operated, are exclusively within the limits of a single city, and who by reason thereof is not a passenger stage corporation subject to the jurisdiction of the Public Utilities Commission.",
    "(5) Any school district, community college district, or county superintendent of schools owning, leasing, or operating buses for the purpose of transporting pupils to and from school and for other school or college activities involving pupils, including, but not limited to, field trips and athletic contests.",
    "(6) Any private entity providing transportation services for the purposes specified in paragraph (5) under contract or agreement with a school district, community college district, or county superintendent of schools, only for diesel fuel consumed while providing services under those contracts or agreements entered into subsequent to September 30, 1984.",
    "(b) “Exempt bus operation” as defined in subdivision (a), shall not be applicable to a charter-party carrier of passengers. The term “charter-party carrier of passengers” has the same meaning as that specified in Section 5360 of the Public Utilities Code and shall further include those transportation services described in subdivisions (a) and (e) of Section 5353 of the Public Utilities Code, if that transportation service is rendered as contract carriage and not as common carriage of passengers."]
  -- CA:8101.6@RTC8101.6.1983461
  | .ca8101x6 =>
    ["(a) No refund of any tax shall be granted on motor vehicle fuel used in propelling passenger carrying vehicles, except six cents ($0.06) of the tax imposed upon each gallon of motor vehicle fuel used in propelling passenger carrying vehicles used for the transportation of persons for hire, compensation, or profit of the following:",
    "(1) Any transit district, transit authority, or city owning and operating a local transit system itself or through a wholly owned nonprofit corporation.",
    "(2) Any private entity providing transportation services for the transportation of people under contract or agreement, except general franchise agreements, with a public agency authorized to provide public transportation services, including, but not limited to, any nonprofit corporation designated as a consolidated transportation service agency pursuant to subdivision (a) of Section 15975 of the Government Code, which provides door-to-door transportation services under contract or agreement with a transit district, transit authority, or public agency authorized to provide transportation services, but only for fuels consumed while providing services under those contracts or agreements entered into subsequent to the effective date of this act.",
    "(3) Any passenger stage corporation subject to the jurisdiction of the Public Utilities Commission when the motor vehicles of such passenger stage corporation are exclusively operated in urban or suburban areas or between cities in close proximity; provided, however, that the exemption is not extended to any line or lines operated by such passenger stage corporation which shall exceed 50 miles of one-way route mileage.",
    "(4) Any common carrier of passengers operating exclusively on any line or lines within the limits of a single city between fixed termini or over a regular route, 98 percent of whose operations, as measured by total route mileage operated, are exclusively within the limits of a single city, and who by reason thereof is not a passenger stage corporation subject to the jurisdiction of the Public Utilities Commission.",
    "(b) The exemption provided for in subdivision (a) shall not be applicable to motor vehicle fuel used by a charter-party carrier of passengers. The term “charter-party carrier of passengers” has the same meaning as that specified in Section 5360 of the Public Utilities Code and shall further include those transportation services described in subdivisions (a) and (e) of Section 5353 of the Public Utilities Code, if such transportation service is rendered as contract carriage and not as common carriage of passengers.",
    "(c) There are in the State of California many private entities providing public transportation services for the transportation of people in vehicles other than buses under contract or agreement with local government, transit districts or local bus transit operators. It is the purpose of this section to provide relief from the payment of fuel tax for gasoline fuel for those private entities only for fuels consumed while providing these services."]
  -- CA:8655@RTC8655.20252171
  | .ca8655 =>
    ["(a) This section shall be known and may be cited as the Mills-Hayes Act.",
    "(b) No tax shall be imposed upon fuel used by:",
    "(1) Any transit district, transit authority, city, or county owning and operating a local transit system itself or through a wholly owned nonprofit corporation.",
    "(2) Any private entity providing transportation services for the transportation of people under contract or agreement, except general franchise agreements, with a public agency authorized to provide public transportation services, only for fuels consumed while providing services under such contracts or agreements entered into subsequent to the effective date of this act.",
    "(3) Any passenger stage corporation subject to the jurisdiction of the Public Utilities Commission when the motor vehicles of such passenger stage corporation are exclusively operated in urban or suburban areas or between cities in close proximity for the transportation of persons for hire, compensation, or profit, provided, however, that the exemption is not extended to any line or lines operated by such passenger stage corporation which shall exceed 50 miles of one-way route mileage.",
    "(4) Any common carrier of passengers operating exclusively on any line or lines within the limits of a single city between fixed termini or over a regular route, 98 percent of whose operations, as measured by total route mileage operated, are exclusively within the limits of a single city, and who by reason thereof is not a passenger stage corporation subject to the jurisdiction of the Public Utilities Commission.",
    "(5) Any school district, community college district, or county superintendent of schools owning, leasing, or operating buses for the purpose of transporting pupils to and from school and for other school or college activities involving pupils, including, but not limited to, field trips and athletic contests.",
    "(6) Any private entity providing transportation services for the purposes specified in paragraph (5) under contract or agreement with a school district, community college district, or county superintendent of schools, only for fuels consumed while providing services under those contracts or agreements entered into subsequent to the effective date of the act adding this paragraph.",
    "(c) Notwithstanding the exemption provided for by subdivision (b), any system, corporation, or carrier using fuel exempt under the provisions of subdivision (b) shall, for the privilege of operating vehicles on state highways and freeways, make a payment equal to one cent ($0.01) for each gallon of such exempt fuel used. The payments required by this subdivision shall be paid to the California Department of Tax and Fee Administration in the manner prescribed by the department, and such payments shall be treated as a tax for all purposes of this part.",
    "(d) The exemption provided for in subdivision (b) and the payments provided for in subdivision (c) shall not be applicable to fuel used by a charter-party carrier of passengers. The term “charter-party carrier of passengers” has the same meaning as that specified in Section 5360 of the Public Utilities Code and shall further include those transportation services described in subdivisions (a) and (e) of Section 5353 of the Public Utilities Code, if such transportation service is rendered as contract carriage and not as common carriage of passengers.",
    "(e) There are in the State of California many local bus transit operators in need of financial assistance from sources other than the local property tax. These operators are performing essential public transit service as a vital counterpart of the streets and highways. It is the purpose of this section to provide relief from the payment of use fuel tax for local transit operators and it is the intent of the Legislature that the funds accruing to such operators shall be used for the improvement of their transit operations and to aid in providing better transit service to and from places of employment.",
    "There are also in the State of California many private entities providing public transportation services for the transportation of people in vehicles other than buses under contract or agreement with local government, transit districts or local bus transit operators. It is the purpose of this section to provide relief from the payment of use fuel taxes for diesel fuel for those private entities only for fuel consumed while providing these services."]
  -- CA:8655.5@RTC8655.5.198416632
  | .ca8655x5 =>
    ["(a) Commencing with the 1984–85 fiscal year, the Controller shall annually transfer from the General Fund to the Highway Users Tax Account in the Transportation Tax Fund, the amount, as determined by the State Board of Equalization, necessary to fully reimburse the account for any revenue loss caused by the exemptions provided by paragraphs (5) and (6) of subdivision (b) of Section 8655.",
    "(b) In addition, the Controller shall transfer, on January 1, 1985, the sum of four hundred thirty-five thousand dollars ($435,000) from the General Fund to the account to fully reimburse the account for the revenue loss caused by Section 3 of the act enacting this section."]
  -- CA:60101@RTC60101.200636439
  | .ca60101 =>
    ["(a) Diesel fuel that is required to be dyed satisfies the dyeing requirement of this part if it meets the dyeing requirements of the United States Environmental Protection Agency and the Internal Revenue Service, including, but not limited to, requirements respecting type, dosage, and timing.",
    "(b) Marking shall meet the marking requirements of the Internal Revenue Service.",
    "(c) No person shall operate or maintain a motor vehicle on any public highway in this state with dyed diesel fuel in the fuel supply tank. This subdivision does not apply to uses of dyed diesel fuel on the highway that are lawful under the Internal Revenue Code or regulations promulgated thereunder, if the person is registered as a qualified highway vehicle operator, exempt bus operator, or government entity."]
  -- CA:60102@RTC60102.199491217
  | .ca60102 =>
    ["Notice is required with respect to dyed diesel fuel. In general, a notice stating: “DYED DIESEL FUEL, NONTAXABLE USE ONLY, PENALTY FOR TAXABLE USE” shall be:",
    "(a) Provided by the terminal operator to any person that receives dyed diesel fuel at a terminal rack of that terminal operator.",
    "(b) Provided by any seller of dyed diesel fuel to its buyer if the diesel fuel is located outside the bulk transfer/terminal system and is not sold from a retail pump posted in accordance with the requirements of subdivision (c).",
    "(c) Posted by a seller on any retail pump where it sells dyed diesel fuel for use by its buyer."]
  -- CA:60105@RTC60105.200142956
  | .ca60105 =>
    ["(a) A penalty applies to any person who does any of the following:",
    "(1) Sells or holds for sale dyed diesel fuel for any use that the person knows or has reason to know is a taxable use of the diesel fuel.",
    "(2) Holds for use or uses dyed diesel fuel for a use other than a nontaxable use and that person knew, or had reason to know, that the diesel fuel was so dyed.",
    "(3) Knowingly alters, or attempts to alter, the strength or composition of any dye or marker in any dyed diesel fuel.",
    "(4) Fails to provide or post the required notice with respect to any dyed diesel fuel. The failure to provide or post the required notice creates a presumption that the person so failing knows the diesel fuel will be used for a taxable use.",
    "(b) The amount of the penalty for each violation specified in subdivision (a) is the greater of:",
    "(1) Ten dollars ($10) for every gallon of diesel fuel involved, or",
    "(2) The product of one thousand dollars ($1,000), and the total number of penalties, including the penalty currently being determined, imposed by this section on the person (or a related person or any predecessor of that person or related person).",
    "(c) If a penalty is imposed under this section on any business entity, each officer, employee, or agent of the entity, who participated in any act giving rise to the penalty shall be jointly and severally liable with the entity for the penalty."]
  -- CA:60106.3@RTC60106.3.200142958
  | .ca60106x3 =>
    ["(a) Any person, including any officer or employee of a corporation, who gives a Section 60106 exemption certificate for diesel fuel that he or she knows at the time of purchase is not to be used by him or her or the corporation in the manner or for the purpose entitling the exemption for the purpose of evading payment to the supplier of the amount of the tax applicable to the transaction is guilty of a misdemeanor punishable as provided in Section 60706 or a felony punishable as provided in Section 60707.",
    "(b) Any person, including any officer or employee of a corporation, who gives a certificate for diesel fuel pursuant to Section 60106 that he or she knows at the time of purchase is not to be used by him or her or the corporation in the manner or for the purpose entitling the exemption is liable to the state for the amount of tax that would be due if he or she had not given that certificate. In addition to the tax, the person shall be liable to the state for a penalty of 25 percent of the tax or one thousand dollars ($1,000), whichever is greater, for each certificate issued for personal gain or to evade the payment of taxes."]
  -- CA:7405@RTC7405.200142923
  | .ca7405 =>
    ["(a) Any person, including any officer or employee of a corporation, who gives an exemption certificate pursuant to this chapter for motor vehicle fuel that he or she knows at the time of purchase is not to be used by him or her or the corporation in an exempt manner, for the purpose of evading payment of the amount of the tax applicable to the transaction, is guilty of a misdemeanor punishable as provided in Section 8405.",
    "(b) Any person, including any officer or employee of a corporation, who gives an exemption certificate for motor vehicle fuel pursuant to this chapter that he or she knows at the time of purchase is not to be used by him or her or the corporation in an exempt manner, is liable to the state for the amount of tax that would be due if he or she had not given that certificate. In addition to the tax, the person shall be liable to the state for a penalty of 25 percent of the tax or one thousand dollars ($1,000), whichever is greater, for each certificate issued for personal gain or to evade the payment of taxes."]
  -- CA:60503.2@RTC60503.2.200142974
  | .ca60503x2 =>
    ["(a) Any person, including any officer or employee of a corporation, who gives a Section 60503 exemption certificate for diesel fuel that he or she knows at the time of purchase is not to be used by him or her or the corporation on a farm for farming purposes or in an exempt bus operation, for the purpose of evading payment to the ultimate vendor of the amount of the tax applicable to the transaction, is guilty of either a misdemeanor punishable as provided in Section 60706 or a felony punishable as provided in Section 60707.",
    "(b) Any person, including any officer or employee of a corporation, who gives an exemption certificate for diesel fuel pursuant to Section 60503 that he or she knows at the time of purchase is not to be used by him or her or the corporation on a farm for farming purposes or in an exempt bus operation, is liable to the state for the amount of tax that would be due if he or she had not given that certificate. In addition to the tax, the person shall be liable to the state for a penalty of 25 percent of the tax or one thousand dollars ($1,000), whichever is greater, for each certificate issued for personal gain or to evade the payment of taxes."]
  -- CA:7726@RTC7726.2000105312
  | .ca7726 =>
    ["(a) If any person becomes a supplier without first securing a license, the tax, applicable penalties and interest, if any, become immediately due and payable on account of all motor vehicle fuel removed, sold, or entered by the supplier.",
    "(b) The board shall forthwith ascertain as best it may the amount of motor vehicle fuel removed, sold, or entered and shall determine immediately the tax on the amount, adding to the tax a penalty of 25 percent of the amount of the tax, and shall give the unlicensed supplier notice of this determination as prescribed by Section 7671; provided, however, that where the board determines that failure to secure a license was due to reasonable cause, the penalty may be waived. The provisions of Sections 7699 and 7700 shall be applicable with respect to the finality of the determination and the right of the unlicensed supplier to petition for a redetermination."]
  -- CA:60361@RTC60361.199762025
  | .ca60361 =>
    ["(a) The board shall forthwith ascertain as best it may the amount of the diesel fuel removed, entered, sold, delivered, or used and shall determine immediately the tax on that amount, adding to the tax a penalty of 25 percent of the amount of tax or five hundred dollars ($500), whichever is greater, and shall give the unlicensed person notice of this determination as prescribed by Section 60340. However, where the board determines that the failure to secure a license was due to reasonable cause, the penalty may be waived. Sections 60331 and 60332 shall be applicable with respect to the finality of the determination and the right of the unlicensed person to petition for a redetermination.",
    "Any person seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which he or she bases the claim for relief.",
    "(b) In any case where the board does not determine an amount of tax due, the unlicensed person shall be subject to a penalty of one hundred dollars ($100), which penalty shall be immediately due and payable. Each subsequent violation shall increase the penalty amount by one hundred dollars ($100), up to a maximum penalty of five hundred dollars ($500). The board shall serve the person with a notice of penalty assessment in the manner prescribed by Section 60340 for service of notice of a deficiency determination. However, if the board finds that the failure of the person to secure a license was due to reasonable cause, the board may waive the penalty. A person seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which the request for relief is based."]
  -- CA:7727@RTC7727.200142934
  | .ca7727 =>
    ["(a) The backup tax imposed under Section 7364 and any applicable penalties and interest shall be immediately due and payable. The board shall forthwith ascertain as best it may the amount of motor vehicle fuel sold, or delivered into the fuel tank of a motor vehicle fuel-powered highway vehicle, or sold and delivered into the fuel tank of a motor vehicle fuel-powered highway vehicle, and shall determine immediately the tax on the amount and shall give the highway vehicle operator/fueler notice of this determination as prescribed by Section 7671. The determination shall include interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the last day of the month following the date the backup tax applies until the date of remittance to the state. The provisions of Sections 7699 and 7700 shall be applicable with respect to the finality of the determination and the right of the highway vehicle operator/fueler to petition for a redetermination.",
    "(b) A penalty of 25 percent of the amount of tax or five hundred dollars ($500), whichever is greater, shall be added to the tax.",
    "(c) If both the penalty specified in this section and in Section 7405 are otherwise applicable, only the penalty totaling the greatest amount shall be imposed, and, the penalty specified in this section shall be imposed only if the amount of penalty exceeds any other applicable penalty.",
    "(d) Where the board determines that the sale, delivery into the fuel tank of a motor vehicle fuel-powered highway vehicle, or sale and delivery into the fuel tank of a motor vehicle fuel-powered highway vehicle of untaxed motor vehicle fuel was due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of the penalty. A person seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which the request for relief is based.",
    "(e) All administrative provisions contained in this part that apply to a supplier shall also be applicable to a highway vehicle operator/fueler."]
  -- CA:60361.5@RTC60361.5.200362292
  | .ca60361x5 =>
    ["(a) Except in the case of a qualified highway vehicle operator, the backup tax imposed under Section 60058 and any applicable penalties and interest shall be immediately due and payable. The board shall forthwith ascertain as best it may the amount of diesel fuel sold, or delivered into the fuel tank of a diesel fuel-powered highway vehicle, or sold and delivered into the fuel tank of a diesel fuel-powered highway vehicle, and shall determine immediately the tax on the amount and shall give the highway vehicle operator/fueler notice of this determination as prescribed by Section 60340. The determination shall include interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the last day of the month following the date the backup tax applies until the date of remittance to the state. The provisions of Sections 60331 and 60332 shall be applicable with respect to the finality of the determination and the right of the highway vehicle operator/fueler to petition for a redetermination.",
    "(b) A penalty of 25 percent of the amount of tax or five hundred dollars ($500), whichever is greater, shall be added to the tax.",
    "(c) If more than one of the penalties specified in this section and Section 60105, 60106.3, or 60503.2 is otherwise applicable, only the penalty totaling the greatest amount shall be imposed, and the penalty specified in this section may be imposed only if the amount of penalty exceeds any other applicable penalty.",
    "(d) Where the board determines that the sale, delivery into the fuel tank of a diesel fuel-powered highway vehicle, or sale and delivery into the fuel tank of a diesel fuel-powered highway vehicle of untaxed diesel fuel was due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of the penalty. A person seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which the request for relief is based.",
    "(e) All administrative provisions contained in this part that apply to a supplier shall also be applicable to a highway vehicle operator/fueler."]
  -- CA:8401@RTC8401.2000105348
  | .ca8401 =>
    ["It is unlawful for any person, firm, association, or corporation, or any officer or agent thereof, through false statement, trick or device, or otherwise, to do any of the following:",
    "(a) Obtain motor vehicle fuel for export and fail to export it, or cause it not to be exported.",
    "(b) Divert motor vehicle fuel, or cause it to be diverted, from interstate or foreign transit begun in this state.",
    "(c) Return motor vehicle fuel to this state and sell or use it, or cause it to be used or sold in this state, without complying with the provisions of this part and without notifying the supplier from whom the motor vehicle fuel was originally purchased of his or her act.",
    "It is unlawful for any supplier or other person to conspire with any person, firm, association, or corporation, or any officer or agent thereof, to withhold motor vehicle fuel from export, or to divert it from interstate or foreign transit begun in this state, or to return it to this state for sale or use so as to avoid any of the taxes imposed by this part.",
    "Any person violating any provision of this section is guilty of a misdemeanor punishable as provided in Section 8402.",
    "Each shipment illegally diverted or illegally returned constitutes a separate offense, and the unit of each shipment is the cargo of one vessel, or one railroad carload, or one automobile truck load, or such truck and trailer load, or one drum, or one barrel, or one case, or one can."]
  -- CA:60701@RTC60701.199491217
  | .ca60701 =>
    ["It is unlawful for any person, firm, association, or corporation, or any officer or agent thereof, through false statement, trick or device, or otherwise, to do any of the following:",
    "(a) Obtain diesel fuel for export and fail to export it, or cause it not to be exported.",
    "(b) Divert diesel fuel, or cause it to be diverted, from interstate or foreign transit begun in this state.",
    "(c) Return diesel fuel to this state and sell or use it, or cause it to be used or sold in this state, without complying with the provisions of this part and without notifying the supplier from whom the diesel fuel was originally purchased of that act.",
    "Any person violating any provision of this section is guilty of a misdemeanor punishable as provided in Section 60706.",
    "Each shipment illegally diverted or illegally returned constitutes a separate offense. The unit of each shipment is the cargo of one vessel, one railroad car load, one automobile truck load, one truck and trailer load, one drum, one case, or one can."]
  -- CA:60702@RTC60702.199491217
  | .ca60702 =>
    ["It is unlawful for any supplier or other person to conspire with any person, firm, association, or corporation, or any officer or agent thereof, to withhold diesel fuel from export, or to divert it from interstate or foreign transit begun in this state, or to return it to this state for sale or use so as to avoid any of the taxes imposed by this part.",
    "Each shipment illegally diverted or illegally returned constitutes a separate offense. The unit of each shipment is the cargo of one vessel, one railroad car load, one automobile truck load, one truck and trailer load, one drum, one barrel, one case, or one can.",
    "Any person violating any provision of this section is guilty of a misdemeanor punishable as provided in Section 60706."]
  -- CA:8404@RTC8404.2000105348
  | .ca8404 =>
    ["(a) Any person required to make, render, sign, or verify any return or report who makes any false or fraudulent return or report with intent to defeat or evade the determination of an amount due required by law to be made is guilty of a misdemeanor punishable as provided in Section 8402.",
    "(b) Any person who willfully aids or assists in, or procures, counsels, or advises in the preparation or presentation under, or in connection with any matter arising under this part, of a return, report, affidavit, claim, or other document which is fraudulent or is false as to any material matter, whether or not the falsity or fraud is with knowledge or consent of the person authorized or required to present the return, report, affidavit, claim, or document is guilty of a misdemeanor punishable as provided in Section 8402."]
  -- CA:60705@RTC60705.199491217
  | .ca60705 =>
    ["(a) Any person required to make, render, sign, or verify any return or report who makes any false or fraudulent return or report with intent to defeat or evade the determination of an amount due required by law to be made is guilty of a misdemeanor punishable as provided in Section 60706.",
    "(b) Any person who willfully aids or assists in, or procures, counsels, or advises in the preparation or presentation under, or in connection with any matter arising under this part, of a return, affidavit, claim, or other document which is fraudulent or is false as to any material matter, whether or not the falsity or fraud is with knowledge or consent of the person authorized or required to present the return, affidavit, claim, or document is guilty of a misdemeanor punishable as provided in Section 60706."]
  -- CA:7152@RTC7152.19949039
  | .ca7152 =>
    ["(a) Any person required to make, render, sign, or verify any report who makes any false or fraudulent return, with intent to defeat or evade the determination of an amount due required by law to be made is guilty of a misdemeanor punishable as provided in Section 7153.",
    "(b) Any person who willfully aids or assists in, or procures, counsels, or advises in, the preparation or presentation, in connection with any matter arising under this part, of a return, affidavit, claim, or other document that is fraudulent or false as to any material matter, whether or not the falsity or fraud is with the knowledge or consent of the person authorized or required to present the return, affidavit, claim, or document, is guilty of a misdemeanor punishable as provided in Section 7153."]
  -- CA:8402@RTC8402.2000105348
  | .ca8402 =>
    ["It is unlawful for any person, firm, association, or corporation, or any officer or agent thereof, to do any of the following:",
    "(a) Fail to pay the tax.",
    "(b) Fail, neglect, or refuse to make and file any statement required by this part in the manner or within the time required.",
    "(c) Make any false statement or conceal any material fact in any record, report, affidavit, or claim provided for in this part.",
    "(d) Violate any other provision of this part.",
    "Any person violating any provision of this section is guilty of a misdemeanor, unless the act is by any other law of this state declared to be a felony, and upon conviction is punishable by a fine of not less than one thousand dollars ($1,000) nor more than five thousand dollars ($5,000), or by imprisonment in the county jail not exceeding six months, or by both fine and imprisonment."]
  -- CA:7360@RTC7360.2017525
  | .ca7360 =>
    ["(a) (1) A tax of eighteen cents ($0.18) is hereby imposed upon each gallon of fuel subject to the tax in Sections 7362, 7363, and 7364.",
    "(2) If the federal fuel tax is reduced below the rate of nine cents ($0.09) per gallon and federal financial allocations to this state for highway and exclusive public mass transit guideway purposes are reduced or eliminated correspondingly, the tax rate imposed by paragraph (1), on and after the date of the reduction, shall be recalculated by an amount so that the combined state rate under paragraph (1) and the federal tax rate per gallon equal twenty-seven cents ($0.27).",
    "(3) If any person or entity is exempt or partially exempt from the federal fuel tax at the time of a reduction, the person or entity shall continue to be so exempt under this section.",
    "(b) (1) On and after July 1, 2010, in addition to the tax imposed by subdivision (a), a tax is hereby imposed upon each gallon of motor vehicle fuel, other than aviation gasoline, subject to the tax in Sections 7362, 7363, and 7364 in an amount equal to seventeen and three-tenths cents ($0.173) per gallon.",
    "(2) For the 2011–12 fiscal year and each fiscal year thereafter, the board shall, on or before March 1 of the fiscal year immediately preceding the applicable fiscal year, adjust the rate in paragraph (1) in that manner as to generate an amount of revenue that will equal the amount of revenue loss attributable to the exemption provided by Section 6357.7, based on estimates made by the board, and that rate shall be effective during the state’s next fiscal year.",
    "(3) In order to maintain revenue neutrality for each year, beginning with the rate adjustment on or before March 1, 2012, the adjustment under paragraph (2) shall also take into account the extent to which the actual amount of revenues derived pursuant to this subdivision and, as applicable, Section 7361.1, the revenue loss attributable to the exemption provided by Section 6357.7 resulted in a net revenue gain or loss for the fiscal year ending prior to the rate adjustment date on or before March 1.",
    "(4) The intent of paragraphs (2) and (3) is to ensure that the act adding this subdivision and Section 6357.7 does not produce a net revenue gain in state taxes.",
    "(5) Commencing July 1, 2019, the adjustments in paragraphs (2) and (3) shall cease, and the rate imposed by this subdivision shall be the rate in paragraph (1).",
    "(c) On and after November 1, 2017, in addition to the taxes imposed by subdivisions (a) and (b), a tax is hereby imposed upon each gallon of motor vehicle fuel, other than aviation gasoline, subject to the tax in Sections 7362, 7363, and 7364, in an amount equal to twelve cents ($0.12) per gallon.",
    "(d) On July 1, 2020, and every July 1 thereafter, the board shall adjust the taxes imposed by subdivisions (a), (b), and (c), with the adjustment to apply to both to the base tax rates specified in those provisions and to any previous adjustment in rates made pursuant to this subdivision, by increasing the taxes by a percentage amount equal to the increase in the California Consumer Price Index, as calculated by the Department of Finance with the resulting taxes rounded to the nearest one-tenth of one cent ($0.01). The first adjustment pursuant to this subdivision shall be a percentage amount equal to the increase in the California Consumer Price Index from November 1, 2017, to November 1, 2019. Subsequent annual adjustments shall cover subsequent 12 month periods. The incremental change shall be added to the associated rate for that year.",
    "(e) Any increases to the taxes imposed under subdivisions (a), (b), and (c) that are enacted by legislation subsequent to July 1, 2017, shall be deemed to be changes to the base tax rates for purposes of the California Consumer Price Index calculation and adjustment performed pursuant to subdivision (d)."]
  -- CA:60050@RTC60050.201892203
  | .ca60050 =>
    ["(a) (1) A tax of sixteen cents ($0.16) is hereby imposed upon each gallon of diesel fuel subject to the tax in Sections 60051, 60052, and 60058.",
    "(2) If the federal fuel tax is reduced below the rate of fifteen cents ($0.15) per gallon and federal financial allocations to this state for highway and exclusive public mass transit guideway purposes are reduced or eliminated correspondingly, the tax rate imposed by paragraph (1) shall be increased by an amount so that the combined state rate under paragraph (1) and the federal tax rate per gallon equal what it would have been in the absence of the federal reduction.",
    "(3) If any person or entity is exempt or partially exempt from the federal fuel tax at the time of a reduction, the person or entity shall continue to be exempt under this section.",
    "(b) On and after November 1, 2017, in addition to the tax imposed pursuant to subdivision (a), an additional tax of twenty cents ($0.20) is hereby imposed upon each gallon of diesel fuel subject to the tax in Sections 60051, 60052, and 60058.",
    "(c) On July 1, 2020, and every July 1 thereafter, the State Board of Equalization shall adjust the taxes imposed by subdivisions (a) and (b), with the adjustment to apply to both the base tax rates specified in those provisions and to any previous adjustment in rates made pursuant to this subdivision, by increasing the taxes by a percentage amount equal to the increase in the California Consumer Price Index, as calculated by the Department of Finance with the resulting taxes rounded to the nearest one-tenth of one cent ($0.01). The first adjustment pursuant to this subdivision shall be a percentage amount equal to the increase in the California Consumer Price Index from November 1, 2017, to November 1, 2019. Subsequent annual adjustments shall cover subsequent 12-month periods. The incremental change shall be added to the associated rate for that year.",
    "(d) Changes to the taxes imposed under this section that are enacted by legislation subsequent to July 1, 2017, shall be deemed to be changes to the base tax rates for purposes of the California Consumer Price Index calculation and adjustment performed pursuant to subdivision (c)."]
  -- CA:60115@RTC60115.19976183
  | .ca60115 =>
    ["For the privilege of using diesel fuel in a qualified motor vehicle in this state by interstate users, there is hereby imposed upon any interstate user for each gallon of diesel fuel used in this state, a tax consisting of the following two components:",
    "(a) A tax at the rate imposed by Section 60050.",
    "(b) A tax at the rate prescribed by Section 60116."]
  -- CA:60202@RTC60202.200245937
  | .ca60202 =>
    ["(a) Each interstate user shall prepare and file with the board a return in the form as prescribed by the board, which may include, but not be limited to, electronic media showing the amount of diesel fuel used during the quarterly reporting period by the interstate user in this state, the amount of any tax due, and any other information as the board may require for the administration of this part. The return shall be filed with the board on or before the last day of the calendar month following the close of the quarterly period to which it relates, together with a remittance payable to the board of the amount of tax due. To facilitate the administration of this part, the board may require the filing of returns for other than quarterly periods. Returns shall be authenticated in a form or pursuant to methods as may be prescribed by the board.",
    "(b) An interstate user subject to the tax imposed by Section 60115 shall be allowed a credit against the amount of tax due on his or her return for an amount equal to the tax imposed by Section 60115 on diesel fuel purchased in this state in that same return period for use in the operation of a qualified motor vehicle. No credit shall be allowed unless the tax imposed by Section 60050 and the taxes imposed by Part 1 (commencing with Section 6001) and Part 1.5 (commencing with Section 7200) of Division 2 of the Revenue and Taxation Code and Section 35 of Article XIII of the California Constitution have been paid upon the purchase of the diesel fuel by the interstate user to a diesel vendor in this state. When the amount of the credit for any return period exceeds the amount of tax due for the return period, the excess shall be allowed as a credit against the amount of tax due for succeeding reporting periods or shall be refunded.",
    "(c) Credits and refunds allowed pursuant to subdivision (b) shall be charged against the Motor Vehicle Fuel Account to the extent the total amount of credits and refunds allowed to all taxpayers for the fiscal year does not exceed the combined amounts due under subdivisions (a) and (b) of Section 60115. To the extent the total amount of credits and refunds allowed to all taxpayers for the fiscal year pursuant to subdivision (b) exceeds the combined amounts due under subdivisions (a) and (b) of Section 60115, the credits and refunds shall be charged against the Motor Vehicle Fuel Account as to the amount of the credits and refunds established under subdivision (a) of Section 60115 and shall be charged against the Retail Sales Tax Fund as to the amount of the credits and refunds established under subdivision (b) of Section 60115."]
  -- CA:60116@RTC60116.201276919
  | .ca60116 =>
    ["(a) Commencing January 1, 1998, and on each January 1 up to and including January 1, 2013, the board shall establish a tax rate per gallon, rounded to the nearest one-tenth of a cent ($0.001), by multiplying the average retail price per gallon (including the federal excise tax and excluding the state excise tax and the sales and use tax) of diesel fuel sold in this state by a percentage equal to the combined state and local sales tax rate established by Part 1 (commencing with Section 6001) and Part 1.5 (commencing with Section 7200) of Division 2 of the Revenue and Taxation Code and Section 35 of Article XIII of the California Constitution. The average retail price per gallon shall be the average of weekly retail prices for the 12-month period ending August 31 of the year prior to the effective date of the new rate. In determining the average retail price per gallon, the board shall use the weekly average retail price published by the State Energy Resources Conservation and Development Commission, in its publication “Fuel Price And Supply Update.” In the event the “Fuel Price And Supply Update” is delayed or discontinued, the board may base its determination on other sources of the average retail price of diesel fuel. The board shall make its determination of the rate no later than October 1 of the year prior to the effective date of the new rate.",
    "(b) The tax rate established by the board on January 1, 2013, shall remain in effect only through June 30, 2013.",
    "(c) Commencing on July 1, 2013, and on each July 1 thereafter, the board shall establish a tax rate per gallon, rounded to the nearest one-tenth of one cent ($0.001), by multiplying the average retail price per gallon (including the federal excise tax and excluding the state excise tax and the sales and use tax) of diesel fuel sold in this state by a percentage equal to the combined state and local sales tax rate established by Part 1 (commencing with Section 6001) and Part 1.5 (commencing with Section 7200) of Division 2 of the Revenue and Taxation Code and Section 35 of Article XIII of the California Constitution. The average retail price per gallon shall be the average of weekly retail prices for the 12-month period ending on the last day of January prior to the effective date of the new rate. In determining the average retail price per gallon, the board shall use the weekly average retail price as reported by the United States Energy Information Administration (EIA). In the event the EIA information is delayed or discontinued, the board may base its determination on other sources of the average retail price of diesel fuel. The board shall make its determination of the rate no later than March 1 of the same year as the effective date of the new rate."]
  -- CA:60122@RTC60122.199860955
  | .ca60122 =>
    ["The board or its authorized representative may issue a California fuel trip permit to interstate users for entry into this state. The California fuel trip permit shall be valid for four consecutive days and includes any reentry into the state during the four-day period. The fee for issuance of a California fuel trip permit is thirty dollars ($30). Other provisions of this article and Article 1 (commencing with Section 60201) of Chapter 6 shall not apply to the holder of a California fuel trip permit who uses only diesel fuel brought into this state in the fuel tank of the qualified motor vehicle and diesel fuel purchased in this state with the diesel fuel tax paid and delivered into the fuel tank of the qualified motor vehicle. Any diesel fuel tax paid to a diesel vendor for diesel fuel taken out of the state in the fuel tank of a qualified motor vehicle operated under a California fuel trip permit shall not be refunded to the holder of the California fuel trip permit, notwithstanding any other provision of this part.",
    "The board may enter into an interagency agreement with the Department of Motor Vehicles providing for the issuance of California fuel trip permits by that department."]
  -- CA:8708@RTC8708.199860917
  | .ca8708 =>
    ["The board or its authorized representative may issue a California fuel trip permit to interstate users for entry into this state. The California fuel trip permit shall be valid for four consecutive days and includes any reentry into the state during the four-day period. The fee for issuance of a California fuel trip permit is thirty dollars ($30). Other provisions of this article and Article 1 (commencing with Section 8751) of Chapter 4 do not apply to the holder of a California fuel trip permit who uses only fuel brought into this state in the fuel tank of a qualified motor vehicle and fuel purchased from, and delivered into the fuel tank of the qualified motor vehicle by, a vendor. Any use fuel tax paid to a vendor for fuel taken out of the state in the fuel tank of a qualified motor vehicle operated under a California fuel trip permit shall not be refunded to the holder of the permit, notwithstanding any other provisions of this part.",
    "The board may enter into an interagency agreement with the Department of Motor Vehicles providing for the issuance of California fuel trip permits by that department."]
  -- CA:9401@RTC9401.199555537
  | .ca9401 =>
    ["The board, with the approval of the Department of Finance, may on behalf of the state become a party to a reciprocal fuel tax agreement between this state and another jurisdiction, or an agency thereof that is authorized to enter into an agreement, providing for the administration, collection, and enforcement by a party to the agreement of the taxes imposed upon motor fuels by another jurisdiction, and for the forwarding of collections to the jurisdiction on behalf of which the tax was collected.",
    "For purposes of this section, “taxes imposed upon motor fuels” means the taxes imposed by this state pursuant to Part 3 (commencing with Section 8601) or Part 31 (commencing with Section 60001), and taxes of a similar nature imposed upon any motor fuels by another jurisdiction under its laws.",
    "For purposes of this section, a “jurisdiction” is this state, any other state, the District of Columbia, a province or territory of Canada, or any governmental entity, which is a party to a reciprocal fuel tax agreement authorized by this section.",
    "The board may adopt and enforce regulations necessary to implement the terms of a reciprocal fuel tax agreement to which the board is a party."]
  -- CA:9407@RTC9407.20055195
  | .ca9407 =>
    ["(a) The IFTA, for the purposes of this chapter, may be used to:",
    "(1) Determine the base state jurisdiction for motor carriers engaged in interstate commerce.",
    "(2) Impose recordkeeping requirements.",
    "(3) Specify audit procedures.",
    "(4) Establish procedures for the exchange of information.",
    "(5) Identify interstate motor carriers.",
    "(6) Define motor vehicles and fuels subject to the provisions of the agreement.",
    "(7) Determine bond requirements.",
    "(8) Specify reporting requirements, due dates of returns, interest and penalty rates, and provisions for failure to file returns.",
    "(9) Specify methods for collection of taxes, interest, and penalties.",
    "(10) Determine methods for the distribution of taxes and interest collected or assessed to the appropriate jurisdictions.",
    "(11) Deny, suspend, or cancel benefits under the agreement to any interstate motor carrier who violates the provisions of the agreement.",
    "(b) The board may adopt regulations to administer the provisions of this chapter."]
  -- CA:9420@RTC9420.20055197
  | .ca9420 =>
    ["Except for trip permits as provided in Sections 8708 and 60122, all interstate users who choose to obtain an IFTA license from the board shall apply for a license and secure decals for their vehicles. Application for the license and decals shall be made annually on forms prescribed by the board. The application shall be under oath and shall contain that information as the board deems necessary. Upon receipt of the application, and upon payment of any required reinstatement fee, the board may issue to the applicant a license and decals.",
    "The decals issued to the interstate user shall be placed on both exterior sides of the vehicle cab. Failure to display the decals in the required location may subject the interstate user to the purchase of a trip permit. The transfer of decals from one interstate user to another interstate user is prohibited. All decals shall remain the property of the state and may be recalled for any violation of the provisions of the IFTA.",
    "A fee to be determined by the board shall be charged for the annual license and a set of two decals issued prior to and during the calendar year that the license and decal is valid. The board may also prescribe procedures and set a fee for the issuance of a 30-day IFTA temporary license or replacement decals."]
  -- CA:9430@RTC9430.199555538
  | .ca9430 =>
    ["(a) The board shall make available any and all information obtained under this chapter to any member jurisdiction of the IFTA, a designee of the member jurisdiction, or any contractor under contract with the board. The information obtained by the member jurisdiction, designee, or contractor shall not be made public except to the extent authorized by the agreement.",
    "(b) The member jurisdictions of the IFTA and the board may utilize any information obtained pursuant to this chapter to develop data on international or interstate commerce, fuel consumption, and any aspect of motor fuel tax administration."]
  -- CA:8651.7@RTC8651.7.20201175
  | .ca8651x7 =>
    ["(a) The owner or operator, except an interstate user, of a vehicle propelled by a system using liquefied petroleum gas, dimethyl ether-liquefied petroleum gas fuel blend, liquid natural gas, compressed natural gas, or dimethyl ether may pay the fuel tax for the use of those fuels by paying an annual flat rate fuel tax according to the following schedule:",
    "Unladen weight | Fee All passenger cars and other vehicles 4,000 lbs. or less | $ 36 More than 4,000 lbs. but less than 8,001 lbs. | 72 More than 8,000 lbs. but less than 12,001 lbs. | 120 12,001 lbs. or more | 168",
    "(b) The annual flat rate fuel tax described in subdivision (a) shall be an annual tax. The annual period shall be that period from the end of the month in which the tax was paid to the end of the month prior in the following calendar year. When an owner or operator elects to pay the annual flat rate fuel tax on more than one vehicle, the owner or operator may request that the department prorate the tax due on a vehicle added during the annual period, so that all vehicles have the same annual period. In the year a vehicle is added, the annual flat rate fuel tax for that vehicle shall be calculated by dividing the fee set forth in subdivision (a) by 12 and multiplying the resulting amount by the number of months remaining before the beginning of the next annual period.",
    "(c) The department shall adopt an identification procedure for vehicles with respect to which the annual flat rate tax described in subdivision (a) of this section has been paid.",
    "(d) Subdivision (a) shall not apply to dimethyl ether-liquefied petroleum gas fuel blend or dimethyl ether until July 1, 2021."]
  -- CA:8604@RTC8604.19949122
  | .ca8604 =>
    ["“Fuel” includes any combustible gas or liquid, by whatever name the gas or liquid may be known or sold, of a kind used in an internal combustion engine for the generation of power to propel a motor vehicle on the highways, except fuel that is subject to the tax imposed by Part 2 (commencing with Section 7301) or Part 31 (commencing with Section 60001).",
    "It does not include any combustible gas or liquid specifically manufactured and used for racing motor vehicles at a racetrack."]
  -- CA:8657@RTC8657.1982158918
  | .ca8657 =>
    ["(a) Notwithstanding any provision of the Alcoholic Beverage Control Act (Division 9 (commencing with Section 23000) of the Business and Professions Code) any alcohol produced for use in or as a fuel to propel a motor vehicle shall be taxed as fuel under this part and shall not be subject to taxes under the Alcoholic Beverage Tax Law (Part 14 (commencing with Section 32001)).",
    "(b) The state requirements for determining whether alcohol is produced for use in or as a fuel to propel a motor vehicle and not for use as an alcoholic beverage shall be the same as the requirements of the Bureau of Alcohol, Tobacco and Firearms of the United States Department of Treasury under federal law."]
  -- CA:8605@RTC8605.19571051
  | .ca8605 =>
    ["“Highway” includes a way or place, of whatever nature, publicly maintained and open to the use of the public for purposes of vehicular travel.",
    "A private road is not a highway for the purposes of this part unless it has been dedicated and accepted by the proper public authorities as a public highway. The mere use of a private road by one or more members of the public, with or without the consent of the owner, does not make it a highway."]
  -- CA:8652@RTC8652.19681217
  | .ca8652 =>
    ["No tax shall be imposed upon any user with respect to that fuel which the user establishes to the satisfaction of the board is used:",
    "(a) To propel an implement of husbandry, truck, or farm tractor used in agricultural operations off the highway and only incidentally operated upon a highway, for the purpose of moving between farms or parts of farms, which farms or parts of farms are in close proximity, and which implement of husbandry, truck or farm tractor is exempt from registration under the Vehicle Code;",
    "(b) To propel any construction equipment while operated within the confines and limits of a construction project and only incidentally operated upon the highway and which construction equipment is exempt from vehicle registration pursuant to the Vehicle Code; or",
    "(c) For a purpose other than the generation of power to propel a motor vehicle in this state."]
  -- CA:8654@RTC8654.1957419
  | .ca8654 =>
    ["No tax shall be imposed as to any fuel used in any motor vehicle owned by any county, city and county, city, district, or other political subdivision or public agency when operated by it over any highway constructed and maintained by the United States or any department or agency thereof within a military reservation in this State. If any such motor vehicle is operated both over such highway and over a public highway outside the military reservation in a continuous trip the tax shall be imposed only as to that portion of the fuel used to operate the vehicle over the public highway outside the military reservation.",
    "Nothing contained in this section shall be construed as an exemption from the tax of the use of fuel in any motor vehicle operated upon a public highway within a military reservation, which highway is constructed and or maintained by this State or any political subdivision thereof.",
    "As used in this section, “military reservation” includes any establishment of the United States Government or any agency thereof used by the armed forces of the United States for military, air, or naval operations, including research projects."]
  -- CA:7389@RTC7389.200010536
  | .ca7389 =>
    ["“Aircraft jet fuel user” means any person who uses aircraft jet fuel for the propulsion of an aircraft in this state except the following:",
    "(a) A common carrier by air engaged in the business of transporting persons or property for hire or compensation under a certificate of public convenience and necessity issued pursuant to the authority of the laws of this state, of the United States, or of any foreign government.",
    "(b) A person engaged in the business of constructing or reconstructing by manufacture or assembly of completed aircraft, or modifying, overhauling, repairing, maintaining, or servicing of aircraft.",
    "(c) The armed forces of the United States."]
  -- CA:8651@RTC8651.19906275
  | .ca8651 =>
    ["(a) An excise tax is hereby imposed for the use of fuel at the following rate per gallon:",
    "(1) Fourteen cents ($0.14) during 1990, on and after August 1.",
    "(2) Fifteen cents ($0.15) during 1991.",
    "(3) Sixteen cents ($0.16) during 1992.",
    "(4) Seventeen cents ($0.17) during 1993.",
    "(5) Eighteen cents ($0.18) on and after January 1, 1994.",
    "(b) If the federal fuel tax is reduced below the rate of fifteen cents ($0.15) per gallon and federal financial allocations to this state for highway and exclusive public mass transit guideway purposes are reduced or eliminated correspondingly, the tax rate imposed by this section, on and after the date of the reduction, shall be increased by an amount so that the combined state and federal tax rate per gallon equals the following:",
    "(1) Twenty-nine cents ($0.29) during 1990, on and after August 1.",
    "(2) Thirty cents ($0.30) during 1991.",
    "(3) Thirty-one cents ($0.31) during 1992.",
    "(4) Thirty-two cents ($0.32) during 1993.",
    "(5) Thirty-three cents ($0.33) on and after January 1, 1994.",
    "(c) If any person or entity is exempt or partially exempt from the federal fuel tax at the time of a reduction, the person or entity shall continue to be exempt under this section."]
  -- CA:8651.4@RTC8651.4.20201174
  | .ca8651x4 =>
    ["(a) Notwithstanding the provisions of Section 8651, on or after July 1, 2021, the excise tax imposed upon a dimethyl ether-liquefied petroleum gas fuel blend shall be at the rate of six cents ($0.06) for each gallon used.",
    "(b) (1) All references in this code to Section 8651 shall be deemed, with respect to the rate imposed upon a dimethyl ether-liquefied petroleum gas fuel blend on or after July 1, 2021, to also refer to this section.",
    "(2) (A) Neither the tax imposed by this section nor the tax imposed by Section 8651 shall apply to the use of dimethyl ether-liquefied petroleum gas fuel blend in a vehicle during any period of time for which the owner or operator of the vehicle has paid the annual flat rate fuel tax as provided in Section 8651.7.",
    "(B) To the extent that an owner or operator has provided written representation to a fuel seller that the owner or operator has prepaid the annual flat rate fuel tax as provided in Section 8651.7, the owner or operator shall be solely responsible for the taxes due under this part, and the fuel seller shall not be liable for collecting and remitting those taxes."]
  -- CA:8651.5@RTC8651.5.1975807
  | .ca8651x5 =>
    ["Notwithstanding the provisions of Section 8651, on or after January 1, 1966 the excise tax imposed upon liquefied petroleum gas shall be at the rate of six cents ($0.06) for each gallon of fuel used. All references in this code to Section 8651 shall be deemed, with respect to the rate imposed upon liquefied petroleum gas on or after January 1, 1966, to also refer to this section. Neither the tax imposed by this section nor the tax imposed by Section 8651 shall apply to the use of liquefied petroleum gas in a vehicle during any period of time for which the owner or operator of the vehicle has paid the annual flat rate fuel tax as provided in Section 8651.7."]
  -- CA:8651.6@RTC8651.6.20148053
  | .ca8651x6 =>
    ["(a) (1) Notwithstanding the provisions of Sections 8651 and 8651.5, on or after January 1, 1971, and before January 1, 2015, the excise tax imposed upon natural gas shall be at the rate of seven cents ($0.07) for each 100 cubic feet of compressed natural gas used, measured at standard pressure and temperature, and at a rate of six cents ($0.06) for each gallon of liquid natural gas used.",
    "(2) Notwithstanding the provisions of Sections 8651 and 8651.5, on or after January 1, 2015, an excise tax imposed upon natural gas shall be imposed as follows:",
    "(A) The rate of eight and eighty-seven hundredths cents ($0.0887) for each 126.67 cubic feet, or 5.66 pounds, of compressed natural gas used, measured at standard pressure and temperature.",
    "(B) The rate of ten and seventeen hundredth cents ($0.1017) for each 6.06 pounds of liquid natural gas used.",
    "(b) (1) All references in this code to Section 8651 shall, with respect to the rate imposed upon natural gas on or after January 1, 1971, also refer to this section.",
    "(2) (A) Neither the tax imposed by this section nor the tax imposed by Section 8651 shall apply to the use of compressed natural gas or liquid natural gas used in a vehicle during any period of time for which the owner or operator of the vehicle has paid the annual flat rate fuel tax as provided in Section 8651.7.",
    "(B) To the extent that an owner or operator has provided written representation to a fuel seller that the owner or operator has prepaid the annual flat rate fuel tax as provided in Section 8651.7, the owner or operator shall be solely responsible for the taxes due under this part and the fuel seller shall not be liable for collecting and remitting those taxes."]
  -- CA:8651.8@RTC8651.8.19938751
  | .ca8651x8 =>
    ["(a) Notwithstanding Section 8651, the excise tax imposed upon ethanol or methanol containing not more than 15 percent gasoline or diesel fuels shall be one-half the rate prescribed by Section 8651 for each gallon of fuel used.",
    "(b) All references in this code to Section 8651 shall be deemed, with respect to the rate imposed upon ethanol or methanol, to also refer to this section."]
  -- CA:8651.9@RTC8651.9.20201176
  | .ca8651x9 =>
    ["(a) Notwithstanding the provisions of Sections 8651, 8651.5, and 8651.6, on or after July 1, 2021, the excise tax imposed upon dimethyl ether shall be at the rate of six cents ($0.06) for each gallon of dimethyl ether used.",
    "(b) (1) All references in this code to Section 8651 shall, with respect to the rate imposed upon dimethyl ether on or after July 1, 2021, also refer to this section.",
    "(2) (A) Neither the tax imposed by this section nor the tax imposed by Section 8651 shall apply to the use of dimethyl ether used in a vehicle during any period of time for which the owner or operator of the vehicle has paid the annual flat rate fuel tax as provided in Section 8651.7.",
    "(B) To the extent that an owner or operator has provided written representation to a fuel seller that the owner or operator has prepaid the annual flat rate fuel tax as provided in Section 8651.7, the owner or operator shall be solely responsible for the taxes due under this part and the fuel seller shall not be liable for collecting and remitting those taxes."]
  -- CA:8608@RTC8608.199555515
  | .ca8608 =>
    ["(a) “User” includes any person who, within the meaning of the term “use” as defined in this chapter, uses fuel.",
    "(b) Article 1 (commencing with Section 8701) of Chapter 3 and Article 1 (commencing with Section 8751) of Chapter 4 do not apply to (1) a user whose sole use of fuel in this state is for the propulsion of a privately operated passenger motor vehicle, a commercial vehicle with unladen weight of less than 7,000 pounds, or a privately operated two-axle truck which the user has rented or leased for a period of 30 days or less; or (2) an interstate user whose sole use of fuel in this state is for the propulsion of a motor vehicle that is not a qualified motor vehicle and is operated in connection with an interstate trip; if the fuel used, except fuel brought into this state in the fuel tank of the vehicle, is purchased from and delivered into the fuel tank of the vehicle by a vendor.",
    "(c) When the board determines that it is necessary for the efficient administration of this part to regard any lessor of vehicles as the agent of the lessee, with regard to the equipment leased, the board may so regard the lessor and may qualify the lessee as the user for purposes of this part."]
  -- CA:8752@RTC8752.20024595
  | .ca8752 =>
    ["(a) Except as provided in subdivision (b), on or before the last day of the calendar month following each quarterly period, every user shall, except as otherwise provided in Section 8608, file with the board a return in the form as prescribed by the board, which may include, but not be limited to, electronic media showing the amount of any tax due and any other information as the board may require to carry out the purposes of this part. Returns shall be authenticated in a form or pursuant to methods as may be prescribed by the board.",
    "(b) This section shall not be applicable to any user whose sole use of fuel subject to the tax imposed by this part is for the propulsion of a privately operated passenger automobile, provided that the fuel used in this state, except fuel brought into this state in the fuel tank of the vehicle, is purchased from and delivered into the fuel tank of the vehicle by a vendor holding a permit issued under this part."]
  -- CA:8610@RTC8610.1982158922.5
  | .ca8610 =>
    ["“Vendor” includes every person who sells fuel in this state and places, or causes to be placed, the fuel into any receptacle on a motor vehicle from which receptacle fuel is supplied for the propulsion of the vehicle.",
    "“Vendor” does not include a person who places the fuel, or causes the fuel to be placed, into a receptacle on a privately operated passenger motor vehicle with respect to which the annual flat rate fuel tax described in Section 8651.7 has been paid for the current year and to which is attached the current prescribed identification emblem."]
  -- CA:8732@RTC8732.1979260
  | .ca8732 =>
    ["A vendor of fuel the use of which is taxable under this part, who sells and delivers such fuel into a fuel tank shall, at the time of sale, collect the tax from the user and give to the user a receipt therefor in the manner and form prescribed by the board.",
    "When fuel is sold through a keylock mechanism or other unattended mechanism it shall be presumed that the vendor delivered the fuel into the fuel tank of a motor vehicle and the vendor must collect the tax from the user. This presumption shall be rebutted and the vendor shall not collect the tax if the user certifies in writing to the vendor that all fuel delivered to him through a specific keylock mechanism or other unattended mechanism will be delivered into bulk containers.",
    "Vendors of fuel required by this section to collect tax from users shall not be required to make such collections on sales and deliveries to users who are authorized by the board, as hereinafter provided, to purchase fuel without payment of tax to a vendor.",
    "The board may issue written authorization to a holder of a valid use fuel permit to purchase fuel from a vendor designated by the user without payment of the tax to the vendor when the board finds (1) that the user consistently is using the fuel in vehicles which are operated partly without this state or off the highways of this state, or the user qualifies for the exemption provided in Section 8655, and (2) that to require collection of the tax from the user by the vendor would cause consistently recurring overpayments of the tax, and (3) that the revenue of the state with respect to the tax liability of such user is adequately secured. Such authorization may be revoked when any such condition no longer obtains."]
  -- CA:8732.1@RTC8732.1.1980676285
  | .ca8732x1 =>
    ["Without requiring the issuance of a vendor use fuel tax permit, the board may issue written authorization to a political subdivision of this state which holds a valid user use fuel tax permit to furnish fuel as an accommodation to another political subdivision of this state which holds a valid user use fuel tax permit if the board finds that the political subdivision furnishing the fuel agrees to report and pay all taxes applicable to the fuel it furnishes and each political subdivision agrees to keep such records and file such reports as the board deems necessary to ensure that all applicable taxes shall be paid.",
    "For the purposes of this section “political subdivision of this state” means any governmental organization formed and operating under the authority of the laws of this state and includes counties, cities, cities and counties, school districts, fire protection districts, irrigation districts, and recreation districts."]
  -- CA:8716@RTC8716.19897687
  | .ca8716 =>
    ["(a) A permit shall be held only by persons actively engaging in or conducting a business as a vendor of fuel taxable under this part. Any person not so engaged shall forthwith surrender his or her permit to the board for cancellation. The board may revoke the permit of a person found to be not actively engaged in or conducting a business as a vendor of fuel taxable under this part.",
    "(b) If the permit holder who transfers a business does not notify the board of the transfer, or deliver the permit to the board for cancellation, and the transferee, with the permit holder’s actual or constructive knowledge, uses the permit in any way, the transferor shall be liable for taxes under this part, interest computed as specified in Section 8777, and those penalties imposed pursuant to subdivision (c).",
    "(c) The transferor shall be liable for penalties incurred by the transferee under Sections 8779, 8876, and 9352, but shall not be liable for penalties incurred by the transferee under Sections 8780 and 9353. However, the board may, at its discretion, relieve the transferor from liability for penalties incurred by the transferee."]
  -- CA:9302@RTC9302.1974544
  | .ca9302 =>
    ["All money deposited in the fund under this part is hereby appropriated as follows:",
    "(a) To pay the refunds authorized in this part.",
    "(b) To the Highway Users Tax Account in the Transportation Tax Fund as provided in this chapter."]
  -- CA:19902@RTC19902.2022315
  | .ca19902 =>
    ["(a) For purposes of this part, “qualified entity” means an entity that meets both of the following requirements for the taxable year:",
    "(1) The entity is taxed as a partnership or “S” corporation.",
    "(2) The entity’s partners, shareholders, or members in that taxable year are exclusively corporations, as defined in Section 23038, or taxpayers as defined in Section 17004.",
    "(b) “Qualified entity” shall not include any of the following:",
    "(1) Publicly traded partnerships, as defined in Section 7704 of the Internal Revenue Code, as it read on January 1, 2021, as modified by Section 17008.5.",
    "(2) An entity that is permitted or required to be in a combined reporting group, as defined in paragraph (3) of subdivision (b) of Section 25106.5 of Title 18 of the California Code of Regulations.",
    "(c) The amendments made to this section by the act adding this subdivision shall apply for taxable years beginning on or after January 1, 2021, and before January 1, 2026."]
  -- CA:19912@RTC19912.20251717
  | .ca19912 =>
    ["(a) For purposes of this part, “qualified entity” means an entity that meets both of the following requirements for the taxable year:",
    "(1) The entity is taxed as a partnership or “S” corporation.",
    "(2) The entity’s partners, shareholders, or members in that taxable year are exclusively corporations, as defined in Section 23038, or taxpayers as defined in Section 17004.",
    "(b) “Qualified entity” shall not include any of the following:",
    "(1) Publicly traded partnerships, as defined in Section 7704 of the Internal Revenue Code, as it read on January 1, 2021, as modified by Section 17008.5.",
    "(2) An entity that is permitted or required to be in a combined reporting group, as defined in paragraph (3) of subdivision (b) of Section 25106.5 of Title 18 of the California Code of Regulations."]
  -- CA:19900@RTC19900.202523173
  | .ca19900 =>
    ["(a) (1) For taxable years beginning on or after January 1, 2021, and before January 1, 2026, a qualified entity doing business in this state, as defined in Section 23101, and that is required to file a return under Section 18633, 18633.5, or subdivision (a) of Section 18601, may elect to annually pay an elective tax according to or measured by its qualified net income, defined in paragraph (2), computed at the rate of 9.3 percent for the taxable year for which the election is made.",
    "(2) For purposes of this section, the “qualified net income” of a qualified entity means the sum of the pro rata share or distributive share of income, and any guaranteed payments, as described by Section 707(c) of the Internal Revenue Code, relating to guaranteed payments, subject to tax under Part 10 (commencing with Section 17001) for the taxable year of each qualified taxpayer, as defined in Section 17052.10.",
    "(b) (1) The elective tax authorized by this part shall be in addition to, and not in place of, any other tax or fee required to be paid under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001).",
    "(2) The elective tax described in this part shall be assessed and collected under Part 10.2 (commencing with Section 18401).",
    "(3) Unless the context otherwise requires, the definitions set forth in this part and those in Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), or Part 11 (commencing with Section 23001) shall apply.",
    "(c) (1) The qualified entity may include in its qualified net income the pro rata share or distributive share of the income of any of its partners, shareholders, or members upon their consent. A partner, shareholder, or member that does not consent does not prevent the qualified entity from making an election to pay the elective tax.",
    "(2) All partners, shareholders, and members of the qualified entity shall be bound by the election made under this part for the taxable year.",
    "(d) The election shall be irrevocable and shall be made on an original, timely filed return required under Part 10.2 (commencing with Section 18401) for the taxable year of the election in the form and manner as prescribed by the Franchise Tax Board.",
    "(e) The amendments made to this section by Section 14 of Chapter 3 of the Statutes of 2022 shall apply for taxable years beginning on or after January 1, 2021, and before January 1, 2026."]
  -- CA:19910@RTC19910.20251717
  | .ca19910 =>
    ["(a) (1) For taxable years beginning on or after January 1, 2026, and before January 1, 2031, a qualified entity doing business in this state, as defined in Section 23101, and that is required to file a return under Section 18633, 18633.5, or subdivision (a) of Section 18601, may elect to annually pay an elective tax according to or measured by its qualified net income, defined in paragraph (2), computed at the rate of 9.3 percent for the taxable year for which the election is made.",
    "(2) For purposes of this section, the “qualified net income” of a qualified entity means the sum of the pro rata share or distributive share of income, and any guaranteed payments, as described by Section 707(c) of the Internal Revenue Code, relating to guaranteed payments, subject to tax under Part 10 (commencing with Section 17001) for the taxable year of each qualified taxpayer, as defined in Section 17052.11.",
    "(b) (1) The elective tax authorized by this part shall be in addition to, and not in place of, any other tax or fee required to be paid under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001).",
    "(2) The elective tax described in this part shall be assessed and collected under Part 10.2 (commencing with Section 18401).",
    "(3) Unless the context otherwise requires, the definitions set forth in this part and those in Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), or Part 11 (commencing with Section 23001) shall apply.",
    "(c) (1) The qualified entity may include in its qualified net income the pro rata share or distributive share of the income of any of its partners, shareholders, or members upon their consent. A partner, shareholder, or member that does not consent does not prevent the qualified entity from making an election to pay the elective tax.",
    "(2) All partners, shareholders, and members of the qualified entity shall be bound by the election made under this part for the taxable year.",
    "(d) The election shall be irrevocable and shall be made on an original, timely filed return required under Part 10.2 (commencing with Section 18401) for the taxable year of the election in the form and manner as prescribed by the Franchise Tax Board."]
  -- CA:19904@RTC19904.20227052
  | .ca19904 =>
    ["(a) The elective tax authorized by this part shall be due and payable as follows:",
    "(1) For taxable years beginning on or after January 1, 2021, and before January 1, 2022, on or before the due date of the original return that the qualified entity is required to file pursuant to Part 10.2 (commencing with Section 18401) without regard to any extension of time for filing the return, for the taxable year of the election made pursuant to Section 19900.",
    "(2) For each taxable year beginning on or after January 1, 2022, and before January 1, 2026, as follows:",
    "(A) On or before June 15th during the taxable year of the election, an amount equal to, or greater than, either 50 percent of the elective tax paid the prior taxable year or one thousand dollars ($1,000), whichever is greater.",
    "(B) On or before the due date of the original return that the qualified entity is required to file pursuant to Part 10.2 (commencing with Section 18401) without regard to any extension of time for filing the return for the taxable year of the election made pursuant to Section 19900, an amount equal to the amount of the elective tax under subdivision (a) of Section 19900, less the payment made on or before June 15th of the taxable year pursuant to subparagraph (A).",
    "(b) For each taxable year beginning on or after January 1, 2022, and before January 1, 2026, if no payment is made as required in subparagraph (A) of paragraph (2) of subdivision (a) in the form and manner as prescribed by the Franchise Tax Board, the qualified entity may not make the election under Section 19900 for that taxable year.",
    "(c) This part shall not change any filing requirements under Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), or Part 11 (commencing with Section 23001).",
    "(d) (1) The Franchise Tax Board may adopt regulations that are necessary or appropriate to implement this part.",
    "(2) The Administrative Procedure Act (Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code) shall not apply to any regulation, rule, guideline, or procedure prescribed by the Franchise Tax Board pursuant to this part."]
  -- CA:19914@RTC19914.20251717
  | .ca19914 =>
    ["(a) The elective tax authorized by this part shall be due and payable as follows:",
    "(1) On or before June 15 during the taxable year of the election, an amount equal to, or greater than, either 50 percent of the elective tax paid the prior taxable year or one thousand dollars ($1,000), whichever is greater.",
    "(2) On or before the due date of the original return that the qualified entity is required to file pursuant to Part 10.2 (commencing with Section 18401) without regard to any extension of time for filing the return for the taxable year of the election made pursuant to Section 19910, an amount equal to the amount of the elective tax under subdivision (a) of Section 19910, less the payment made on or before June 15 of the taxable year pursuant to paragraph (1).",
    "(b) Notwithstanding subdivision (a), if no payment is made as required by paragraph (1) or (2) of subdivision (a), or if a payment is made that is less than the amount required by paragraph (1) or (2) of subdivision (a), a qualified entity may make the election under Section 19910 for that taxable year.",
    "(c) All payments made pursuant to this section shall be made in the form and manner as prescribed by the Franchise Tax Board.",
    "(d) This part shall not change any filing requirements under Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), or Part 11 (commencing with Section 23001).",
    "(e) (1) The Franchise Tax Board may adopt regulations that are necessary or appropriate to implement this part.",
    "(2) The Administrative Procedure Act (Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code) shall not apply to any regulation, rule, guideline, or procedure prescribed by the Franchise Tax Board pursuant to this part."]
  -- CA:19906@RTC19906.20218215
  | .ca19906 =>
    ["(a) Except as provided in subdivision (b), this part shall remain in effect only until December 1, 2026, and as of that date is repealed.",
    "(b) If before December 1, 2026, Section 164(b)(6) of the Internal Revenue Code, relating to the limitation on individual deductions for taxable years 2018 through 2025, as it read on January 1, 2021, is repealed, this part would become inoperative for taxable years beginning on or after the January 1 after Section 164(b)(6) of the Internal Revenue Code, as it read on January 1, 2021, is repealed, and shall be repealed December 1 of that taxable year."]
  -- CA:19916@RTC19916.20251717
  | .ca19916 =>
    ["(a) This part shall only become operative if the operation of Section 164(b)(6) of the Internal Revenue Code, relating to the limitation on individual deductions for taxable years 2018 through 2025, is extended.",
    "(b) Except as provided in subdivision (c), this part shall remain in effect only until December 1, 2031, and as of that date is repealed.",
    "(c) If before December 1, 2031, Section 164(b)(6) of the Internal Revenue Code, is repealed, this part would become inoperative for taxable years beginning on or after the January 1 after Section 164(b)(6) of the Internal Revenue Code is repealed, and this part shall be repealed as of December 1 of that year."]
  -- CA:10878@RTC10878.202125612
  | .ca10878 =>
    ["(a) Notwithstanding Sections 10877 and 10951, the responsibility and authority for the collection of the following delinquent amounts, and any interest, penalties, or service fees added thereto, shall be transferred from the department to the Franchise Tax Board:",
    "(1) Registration fees.",
    "(2) Transfer fees.",
    "(3) License fees.",
    "(4) Use taxes.",
    "(5) Penalties for offenses relating to the standing or parking of a vehicle for which a notice of parking violation has been served on the owner, and any administrative service fee added to the penalty.",
    "(6) Unpaid tolls, toll evasion penalties as described in Section 40252 of the Vehicle Code, and any related administrative or service fees.",
    "(7) Any court-imposed fine or penalty assessment, and any administrative service fee added thereto, that is subject to collection by the department.",
    "(b) Any reference in this part to the department in connection with the duty to collect these amounts shall be deemed a reference to the Franchise Tax Board.",
    "(c) (1) The amounts collected under subdivision (a) may be collected in any manner authorized under the law as though they were a tax imposed under Part 10 (commencing with Section 17001) that is final, including, but not limited to, issuance of an order and levy under Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure in the manner provided for an earnings withholding order for taxes. Part 10 (commencing with Section 17001), 10.2 (commencing with Section 18401), or 10.7 (commencing with Section 21001), or any other applicable law shall apply for this purpose in the same manner and with the same force and effect as if the language of Part 10, 10.2, or 10.7, or the other applicable law is incorporated in full into this authority to collect these amounts, except to the extent that the provision is either inconsistent with the collection of these amounts or is not relevant to the collection of these amounts.",
    "(2) Both of the following shall apply to any levy or order issued on or after January 1, 2022:",
    "(A) The maximum amount of disposable earnings of a debtor for any workweek that is subject to collection shall not exceed the amount specified in Section 706.050 of the Code of Civil Procedure.",
    "(B) The minimum basic standard of care amount specified in subdivision (a) of Section 704.220 of the Code of Civil Procedure shall not be subject to collection.",
    "(d) Even though the amounts authorized by this section are collected as though they are taxes, amounts so received by the Franchise Tax Board shall be deposited into an appropriate fund or account upon agreement between the Franchise Tax Board and the department. The amounts shall be distributed by the department from the appropriate fund or account in accordance with the laws providing for the deposits and distributions as though the moneys were received by the department.",
    "(e) For any collection action under this section, the Franchise Tax Board may utilize the contract authorization, procedures, and mechanisms available either with respect to the collection of taxes, interest, additions to tax, and penalties pursuant to Section 19376, or with respect to the collection of the delinquencies by the department immediately prior to the time this section takes effect.",
    "(f) The Legislature finds that it is essential for fiscal purposes that the program authorized by this section be expeditiously implemented. Accordingly, Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any standard, criteria, procedure, determination, rule, notice, or guideline established or issued by the Franchise Tax Board in implementing and administering the program required by this section.",
    "(g) Any standard, criteria, procedure, determination, rule, notice, or guideline, that is not subject to the provisions of Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code pursuant to subdivision (f), shall be approved by the Franchise Tax Board, itself.",
    "(h) The Franchise Tax Board may enter into any agreements or contracts necessary to implement and administer the provisions of this section. The Franchise Tax Board in administering this section may delegate collection activities to the department. Any contracts may provide for payment of the contract on the basis of a percentage of the amount of revenue realized as a result of the contractor’s services under that contract. However, the Franchise Tax Board, in administering this part, may not enter into contracts with private collection agencies as authorized under Section 19377.",
    "(i) The amendments made to this section by the act adding this subdivision shall apply commencing with the effective date of the act adding this subdivision."]
  -- CA:19280@RTC19280.202125616
  | .ca19280 =>
    ["(a) (1) (A) Fines, monetary sanctions, state or local penalties, bail, forfeitures, restitution fines, restitution orders, or any other amounts imposed by a juvenile or superior court of the State of California or the Supreme Court of the State of California upon a person or any other entity, or any payment from the State Bar of California’s Client Security Fund that is part of a final determination from the Client Security Fund, that are due and payable in an amount totaling no less than one hundred dollars ($100), in the aggregate, for criminal offenses, including all offenses involving a violation of the Vehicle Code, any amounts due pursuant to Section 903.1 of the Welfare and Institutions Code, and any amounts due pursuant to Section 6086.10, 6086.13, or 6140.5 of the Business and Professions Code may, no sooner than 90 days after payment of that amount becomes delinquent, be referred by the juvenile or superior court, the county, the state, or the State Bar to the Franchise Tax Board for collection under guidelines prescribed by the Franchise Tax Board. Except as specified in subparagraph (B), the Department of Corrections and Rehabilitation or county may refer a restitution order to the Franchise Tax Board, in accordance with subparagraph (B) of paragraph (2), for any person subject to the restitution order who is or has been under the jurisdiction of the Department of Corrections and Rehabilitation or the county.",
    "(B) The Department of Corrections and Rehabilitation or the county shall not refer a restitution order to the Franchise Tax Board if a county agency has been designated by the county board of supervisors to collect restitution from individuals who (i) are serving a sentence in a county jail pursuant to subdivision (h) of Section 1170 of the Penal Code, (ii) are on mandatory supervision pursuant to paragraph (5) of subdivision (h) of Section 1170 of the Penal Code, or (iii) are on postrelease community supervision pursuant to Title 2.05 (commencing with Section 3450) of Part 3 of the Penal Code, the designated county agency has an existing collection system and objects to collection by the Franchise Tax Board, and the designated county agency informs the Department of Corrections and Rehabilitation or the county that it will collect the restitution order.",
    "(C) If the crime victim entitled to restitution in the order notifies either the Department of Corrections and Rehabilitation or the designated county agency with regard to their preference of a collecting agency, that preference shall be honored and the collection shall be performed in accordance with the preference of the victim.",
    "(2) For purposes of this subdivision:",
    "(A) The amounts referred by the juvenile or superior court, the county, the state, or the State Bar under this section may include an administrative fee and any amounts that a government entity may add to the court-imposed obligation as a result of the underlying offense, trial, or conviction. For purposes of this article, those amounts shall be deemed to be imposed by the court.",
    "(B) Restitution orders may be referred to the Franchise Tax Board only by a government entity, as agreed upon by the Franchise Tax Board, provided that all of the following apply:",
    "(i) The government entity has the authority to collect on behalf of the state or the victim.",
    "(ii) The government entity shall be responsible for distributing the restitution order collections, as appropriate.",
    "(iii) The government entity shall ensure, in making the referrals and distributions, that it coordinates with any other related collection activities that may occur by superior courts, counties, or other state agencies.",
    "(iv) The government entity shall ensure compliance with laws relating to the reimbursement of the Restitution Fund.",
    "(C) The Franchise Tax Board shall establish criteria for referral that shall include setting forth a minimum dollar amount subject to referral and collection.",
    "(b) The Franchise Tax Board, in conjunction with the Judicial Council, shall seek whatever additional resources are needed to accept referrals from all 58 counties or superior courts.",
    "(c) Upon written notice to the debtor from the Franchise Tax Board, any amount referred to the Franchise Tax Board under subdivision (a) and any interest thereon, including any interest on the amount referred under subdivision (a) that accrued prior to the date of referral, shall be treated as final and due and payable to the State of California, and shall be collected from the debtor by the Franchise Tax Board in any manner authorized under the law for collection of a delinquent personal income tax liability, including, but not limited to, issuance of an order and levy under Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure in the manner provided for earnings withholding orders for taxes.",
    "(d) (1) Part 10 (commencing with Section 17001), this part, Part 10.7 (commencing with Section 21001), and Part 11 (commencing with Section 23001) shall apply to amounts referred under this article in the same manner and with the same force and effect and to the full extent as if the language of those laws had been incorporated in full into this article, except to the extent that any provision is either inconsistent with this article or is not relevant to this article.",
    "(2) Any information, information sources, or enforcement remedies and capabilities available to the court or the state referring to the amount due described in subdivision (a) shall be available to the Franchise Tax Board to be used in conjunction with, or independent of, the information, information sources, or remedies and capabilities available to the Franchise Tax Board for purposes of administering Part 10 (commencing with Section 17001), this part, Part 10.7 (commencing with Section 21001), or Part 11 (commencing with Section 23001).",
    "(e) The activities required to implement and administer this part shall not interfere with the primary mission of the Franchise Tax Board to administer Part 10 (commencing with Section 17001) and Part 11 (commencing with Section 23001).",
    "(f) For amounts referred for collection under subdivision (a), interest shall accrue at the greater of the rate applicable to the amount due being collected or the rate provided under Section 19521. When notice of the amount due includes interest and is mailed to the debtor and the amount is paid within 15 days after the date of notice, interest shall not be imposed for the period after the date of notice.",
    "(g) A collection under this article is not a payment of income taxes imposed under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001).",
    "(h) (1) Both of the following shall apply to any levy or order issued on or after January 1, 2022, under subdivision (c):",
    "(A) The maximum amount of disposable earnings of a debtor for any workweek that is subject to collection shall not exceed the amount specified in Section 706.050 of the Code of Civil Procedure.",
    "(B) The minimum basic standard of care amount specified in subdivision (a) of Section 704.220 of the Code of Civil Procedure shall not be subject to collection.",
    "(2) This subdivision shall not apply to restitution orders or restitution fines."]
end TaxLaw.StateProcedureRegionalRecordAccessLaw
