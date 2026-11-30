import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.StateProcedureUrgentHearingLaw
open Lean

inductive Code where
  | ca30243x5
  | ca32313
  | ca38435
  | ca43352
  | ca45353
  | ca46303
  | ca50120x3
  | ca55103
  | ca60333
  | ca7700x5
  | ca8828x5
  | ca6538x5
  | ca60334
  | ca60335
  | ca60336
  | ca60337
  | ca60338
  | ca60339
  | ca7701
  | ca7702
  | ca7703
  | ca7704
  | ca7705
  | ca7706
  | ca30459x1
  | ca32471
  | ca40211
  | ca41171
  | ca43522
  | ca45867
  | ca46622
  | ca50156x11
  | ca55332
  | ca60636
  | ca7093x5
  | ca9271
  | ca19442
  | ca19441
  | ca19443
  | ca30459x15v202247435
  | ca30459x15v202247436
  | ca32471x5v202247438
  | ca32471x5v202247439
  | ca38800
  | ca40211x5
  | ca41171x5v202247464
  | ca41171x5v202247465
  | ca43522x5
  | ca45867x5
  | ca46628v202247488
  | ca46628v202247489
  | ca50156x18v202247497
  | ca50156x18v202247498
  | ca55332x5v2022474107
  | ca55332x5v2022474108
  | ca60637v2022474117
  | ca60637v2022474118
  | ca7093x6v202247410
  | ca7093x6v202247411
  | ca9278v202247425
  | ca9278v202247426
  | ca19321
  | ca19323
  | ca19324
  | ca19331
  | ca19333
  | ca19334
  | ca19342
  | ca19343
  | ca19345
  | ca19346
  | ca19332
  | ca19344
  | ca19335
  | ca19347
  | ca19348
  | ca19382
  | ca19384
  | ca19385
  | ca19390
  | ca19383
  | ca19387
  | ca19388
  | ca19389
  | ca19381
  | ca19301
  | ca19302
  | ca19392
  | ca19431
  | ca19303
  | ca19304
  | ca19002
  | ca19007
  | ca19307
  | ca19354
  | ca19362
  | ca19363
  | ca19364
  | ca19066
  | ca19351
  | ca19355
  | ca19361
  | ca19365
  | ca19393
  | ca19394
  | ca19306
  | ca19316
  | ca19065
  | ca19067
  | ca19308
  | ca19309
  | ca19063
  | ca19313
  | ca19312
  | ca19350
  | ca19311x5
  | ca19110
  | ca19314
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .ca30243x5 => "30243.5"
  | .ca32313 => "32313"
  | .ca38435 => "38435"
  | .ca43352 => "43352"
  | .ca45353 => "45353"
  | .ca46303 => "46303"
  | .ca50120x3 => "50120.3"
  | .ca55103 => "55103"
  | .ca60333 => "60333"
  | .ca7700x5 => "7700.5"
  | .ca8828x5 => "8828.5"
  | .ca6538x5 => "6538.5"
  | .ca60334 => "60334"
  | .ca60335 => "60335"
  | .ca60336 => "60336"
  | .ca60337 => "60337"
  | .ca60338 => "60338"
  | .ca60339 => "60339"
  | .ca7701 => "7701"
  | .ca7702 => "7702"
  | .ca7703 => "7703"
  | .ca7704 => "7704"
  | .ca7705 => "7705"
  | .ca7706 => "7706"
  | .ca30459x1 => "30459.1"
  | .ca32471 => "32471"
  | .ca40211 => "40211"
  | .ca41171 => "41171"
  | .ca43522 => "43522"
  | .ca45867 => "45867"
  | .ca46622 => "46622"
  | .ca50156x11 => "50156.11"
  | .ca55332 => "55332"
  | .ca60636 => "60636"
  | .ca7093x5 => "7093.5"
  | .ca9271 => "9271"
  | .ca19442 => "19442"
  | .ca19441 => "19441"
  | .ca19443 => "19443"
  | .ca30459x15v202247435 => "CA:30459.15@RTC30459.15.202247435"
  | .ca30459x15v202247436 => "CA:30459.15@RTC30459.15.202247436"
  | .ca32471x5v202247438 => "CA:32471.5@RTC32471.5.202247438"
  | .ca32471x5v202247439 => "CA:32471.5@RTC32471.5.202247439"
  | .ca38800 => "38800"
  | .ca40211x5 => "40211.5"
  | .ca41171x5v202247464 => "CA:41171.5@RTC41171.5.202247464"
  | .ca41171x5v202247465 => "CA:41171.5@RTC41171.5.202247465"
  | .ca43522x5 => "43522.5"
  | .ca45867x5 => "45867.5"
  | .ca46628v202247488 => "CA:46628@RTC46628.202247488"
  | .ca46628v202247489 => "CA:46628@RTC46628.202247489"
  | .ca50156x18v202247497 => "CA:50156.18@RTC50156.18.202247497"
  | .ca50156x18v202247498 => "CA:50156.18@RTC50156.18.202247498"
  | .ca55332x5v2022474107 => "CA:55332.5@RTC55332.5.2022474107"
  | .ca55332x5v2022474108 => "CA:55332.5@RTC55332.5.2022474108"
  | .ca60637v2022474117 => "CA:60637@RTC60637.2022474117"
  | .ca60637v2022474118 => "CA:60637@RTC60637.2022474118"
  | .ca7093x6v202247410 => "CA:7093.6@RTC7093.6.202247410"
  | .ca7093x6v202247411 => "CA:7093.6@RTC7093.6.202247411"
  | .ca9278v202247425 => "CA:9278@RTC9278.202247425"
  | .ca9278v202247426 => "CA:9278@RTC9278.202247426"
  | .ca19321 => "19321"
  | .ca19323 => "19323"
  | .ca19324 => "19324"
  | .ca19331 => "19331"
  | .ca19333 => "19333"
  | .ca19334 => "19334"
  | .ca19342 => "19342"
  | .ca19343 => "19343"
  | .ca19345 => "19345"
  | .ca19346 => "19346"
  | .ca19332 => "19332"
  | .ca19344 => "19344"
  | .ca19335 => "19335"
  | .ca19347 => "19347"
  | .ca19348 => "19348"
  | .ca19382 => "19382"
  | .ca19384 => "19384"
  | .ca19385 => "19385"
  | .ca19390 => "19390"
  | .ca19383 => "19383"
  | .ca19387 => "19387"
  | .ca19388 => "19388"
  | .ca19389 => "19389"
  | .ca19381 => "19381"
  | .ca19301 => "19301"
  | .ca19302 => "19302"
  | .ca19392 => "19392"
  | .ca19431 => "19431"
  | .ca19303 => "19303"
  | .ca19304 => "19304"
  | .ca19002 => "19002"
  | .ca19007 => "19007"
  | .ca19307 => "19307"
  | .ca19354 => "19354"
  | .ca19362 => "19362"
  | .ca19363 => "19363"
  | .ca19364 => "19364"
  | .ca19066 => "19066"
  | .ca19351 => "19351"
  | .ca19355 => "19355"
  | .ca19361 => "19361"
  | .ca19365 => "19365"
  | .ca19393 => "19393"
  | .ca19394 => "19394"
  | .ca19306 => "19306"
  | .ca19316 => "19316"
  | .ca19065 => "19065"
  | .ca19067 => "19067"
  | .ca19308 => "19308"
  | .ca19309 => "19309"
  | .ca19063 => "19063"
  | .ca19313 => "19313"
  | .ca19312 => "19312"
  | .ca19350 => "19350"
  | .ca19311x5 => "19311.5"
  | .ca19110 => "19110"
  | .ca19314 => "19314"

def Code.words : Code → List String
  -- CA:30243.5@RTC30243.5.1977329
  | .ca30243x5 =>
    ["In accordance with such rules and regulations as the board may prescribe, the person against whom a jeopardy determination is made may apply for an administrative hearing for one or more of the following purposes:",
    "(a) To establish that the determination is excessive; or",
    "(b) To establish that the sale of property that may be seized after issuance of the jeopardy determination or any part thereof shall be delayed pending the administrative hearing because the sale would result in irreparable injury to the person; or",
    "(c) To request the release of all or a part of the property to the person; or",
    "(d) To request a stay of collection activities.",
    "The application shall be filed within 30 days after service of the notice of jeopardy determination and shall be in writing and state the specific factual and legal grounds upon which it is founded. No security need be posted to file the application and to obtain this hearing. However, if the person does not deposit within the 10-day period prescribed in Section 30243, such security as the board may deem necessary to ensure compliance with this part, the filing of the application shall not operate as a stay of collection activities, except sale of property seized after issuance of the jeopardy determination. Upon a showing of good cause for failure to file a timely application for administrative hearing, the board may allow a filing of the application and grant the person an administrative hearing. The filing of an application pursuant to this section shall not affect provisions of Section 30242 relating to the finality date of the determination or to penalty or interest."]
  -- CA:32313@RTC32313.1977329
  | .ca32313 =>
    ["In accordance with such rules and regulations as the board may prescribe, the person against whom a jeopardy determination is made may apply for an administrative hearing for one or more of the following purposes:",
    "(a) To establish that the determination is excessive; or",
    "(b) To establish that the sale of property that may be seized after issuance of the jeopardy determination or any part thereof shall be delayed pending the administrative hearing because the sale would result in irreparable injury to the person; or",
    "(c) To request the release of all or a part of the property to the person; or",
    "(d) To request a stay of collection activities. The application shall be filed within 30 days after service of the notice of jeopardy determination and shall be in writing and state the specific factual and legal grounds upon which it is founded. No security need be posted to file the application and to obtain this hearing. However, if the person does not deposit within the 10-day period prescribed in Section 32312, such security as the board may deem necessary to ensure compliance with this part, the filing of the application shall not operate as a stay of collection activities, except sale of property seized after issuance of the jeopardy determination. Upon a showing of good cause for failure to file a timely application for administrative hearing, the board may allow a filing of the application and grant the person an administrative hearing. The filing of an application pursuant to this section shall not affect provisions of Section 32311 relating to the finality date of the determination or to penalty or interest."]
  -- CA:38435@RTC38435.198749828
  | .ca38435 =>
    ["In accordance with those rules and regulations as the board may prescribe, the person against whom a jeopardy determination is made may apply for an administrative hearing for one or more of the following purposes:",
    "(a) To establish that the determination is excessive.",
    "(b) To establish that the sale of property that may be seized after issuance of the jeopardy determination or any part thereof shall be delayed pending the administrative hearing because the sale would result in irreparable injury to the person.",
    "(c) To request the release of all or a part of the property to the person.",
    "(d) To request a stay of collection activities.",
    "The application shall be filed within 30 days after service of the notice of jeopardy determination and shall be in writing and state the specific factual and legal grounds upon which it is founded. No security need be posted to file the application and to obtain this hearing. However, if the person does not deposit within the 10-day period prescribed in Section 38433, such security as the board may deem necessary to ensure compliance with this part, the filing of the application shall not operate as a stay of collection activities, except the sale of property seized after issuance of the jeopardy determination. Upon a showing of good cause for failure to file a timely application for an administrative hearing, the board may allow a filing of this application and grant the person an administrative hearing. The filing of an application pursuant to this section shall not affect provisions of Section 38432 relating to the finality date of the determination or to penalty or interest."]
  -- CA:43352@RTC43352.19817563
  | .ca43352 =>
    ["In accordance with such rules and regulations as the board may prescribe, the person against whom a jeopardy determination is made may apply for an administrative hearing for one or more of the following purposes:",
    "(a) To establish that the determination is excessive.",
    "(b) To establish that the sale of property that may be seized after issuance of the jeopardy determination, or any part thereof, shall be delayed pending the administrative hearing because the sale would result in irreparable injury to the person.",
    "(c) To request the release of all or a part of the property to the person.",
    "(d) To request a stay of collection activities.",
    "The application shall be filed within 30 days after service of the notice of jeopardy determination and shall be in writing and state the specific factual and legal grounds upon which it is founded. The person shall not be required to post any security in order to file the application and to obtain the hearing. However, if the person does not deposit, within the 10-day period prescribed in Section 43351, such security as the board may deem necessary to ensure compliance with this part, the filing of the application shall not operate as a stay of collection activities, except sale of property seized after issuance of the jeopardy determination. Upon a showing of good cause for failure to file a timely application for administrative hearing, the board may allow a filing of the application and grant the person an administrative hearing. The filing of an application pursuant to this section shall not affect the provisions of Section 43350 relating to the finality date of the determination or to penalty or interest."]
  -- CA:45353@RTC45353.198713196
  | .ca45353 =>
    ["In accordance with rules and regulations which the board may adopt, the person against whom a jeopardy determination is made may apply for an administrative hearing for one or more of the following purposes:",
    "(a) To establish that the determination is excessive.",
    "(b) To establish that the sale of property that may be seized after issuance of the jeopardy determination, or any part thereof, shall be delayed pending the administrative hearing because the sale would result in irreparable injury to the person.",
    "(c) To request the release of all or part of the property to the person.",
    "(d) To request a stay of collection activities.",
    "The application shall be filed within 30 days after service of the notice of jeopardy determination and shall be in writing and state the specific factual and legal grounds upon which it is founded. The person shall not be required to post any security in order to file the application and to obtain the hearing. However, if the person does not deposit, within the 10-day period prescribed in Section 45352, that security which the board deems necessary to ensure compliance with this part, the filing of the application shall not operate as a stay of collection activities, except for sale of property seized after issuance of the jeopardy determination. Upon a showing of good cause for failure to file a timely application for an administrative hearing, the board may allow a filing of the application and grant the person an administrative hearing. The filing of an application pursuant to this section does not affect Section 45351, relating to the finality date of the determination or to penalty or interest."]
  -- CA:46303@RTC46303.19913006
  | .ca46303 =>
    ["(a) In accordance with such rules and regulations as the board may prescribe, the person against whom a jeopardy determination is made may apply for an administrative hearing for one or more of the following purposes:",
    "(1) To establish that the determination is excessive.",
    "(2) To establish that the sale of property that may be seized after issuance of the jeopardy determination, or any part thereof, shall be delayed pending the administrative hearing because the sale would result in irreparable injury to the person.",
    "(3) To request the release of all or a part of the property to the person.",
    "(4) To request a stay of collection activities.",
    "(b) The application shall be filed within 30 days after service of the notice of jeopardy determination and shall be in writing and state the specific factual and legal grounds upon which it is founded. The person shall not be required to post any security in order to file the application and to obtain the hearing. However, if the person does not deposit, within the 10-day period prescribed in Section 46302, such security as the board may determine to be necessary to ensure compliance with this part, the filing of the application shall not operate as a stay of collection activities, except the sale of property seized after issuance of the jeopardy determination. Upon a showing of good cause for failure to file a timely application for administrative hearing, the board may allow a filing of the application and grant the person an administrative hearing. The filing of an application pursuant to this section shall not affect the provisions of Section 46301 relating to the finality date of the determination or to penalty or interest."]
  -- CA:50120.3@RTC50120.3.1990136659
  | .ca50120x3 =>
    ["(a) In accordance with rules and regulations which the board may adopt, the person against whom a jeopardy determination is made may apply for an administrative hearing for one or more of the following purposes:",
    "(1) To establish that the determination is excessive.",
    "(2) To establish that the sale of property that may be seized after issuance of the jeopardy determination, or any part thereof, shall be delayed pending the administrative hearing because the sale would result in irreparable injury to the person.",
    "(3) To request the release of all or part of the property to the person.",
    "(4) To request a stay of collection activities.",
    "(b) The application shall be filed within 30 days after service of the notice of jeopardy determination and shall be in writing and state the specific factual and legal grounds upon which it is founded. The person shall not be required to post any security in order to file the application and to obtain the hearing. However, if the person does not deposit, within the 10-day period prescribed in Section 50120.2, that security which the board determines to be necessary to ensure compliance with this part, the filing of the application shall not operate as a stay of collection activities, except for sale of property seized after issuance of the jeopardy determination. Upon a showing of good cause for failure to file a timely application for an administrative hearing, the board may allow a filing of the application and grant the person an administrative hearing. The filing of an application pursuant to this section does not affect Section 50120.1, relating to the finality date of the determination, and the attachment of the delinquency penalty and interest."]
  -- CA:55103@RTC55103.19924071
  | .ca55103 =>
    ["In accordance with any rules and regulations that the board may prescribe, the person against whom a jeopardy determination is made may apply for an administrative hearing for one or more of the following purposes:",
    "(a) To establish that the determination is excessive.",
    "(b) To establish that the sale of property that may be seized after issuance of the jeopardy determination, or any part thereof, shall be delayed pending the administrative hearing because the sale would result in irreparable injury to the person.",
    "(c) To request the release of all or a part of the property to the person.",
    "(d) To request a stay of collection activities.",
    "The application shall be filed within 30 days after service of the notice of jeopardy determination and shall be in writing and state the specific factual legal grounds upon which it is founded. The person shall not be required to post any security in order to file the application and to obtain the hearing. However, if the person does not deposit, within the 10-day period prescribed in Section 55102, the security that the board deems necessary to ensure compliance with this part, the filing of the application shall not operate as a stay of collection activities, except the sale of property seized after issuance of the jeopardy determination. Upon a showing of good cause for failure to file a timely application for an administrative hearing, the board may allow a filing of the application and grant the person an administrative hearing. The filing of an application pursuant to this section shall not affect the provisions of Section 55101 relating to the finality date of the determination or to penalty and interest."]
  -- CA:60333@RTC60333.199491217
  | .ca60333 =>
    ["(a) In accordance with rules and regulations as the board may prescribe, the person against whom a jeopardy determination is made may apply for an administrative hearing for one or more of the following purposes:",
    "(1) To establish that the determination is excessive.",
    "(2) To establish that the sale of property that may be seized after issuance of the jeopardy determination or any part thereof shall be delayed pending the administrative hearing because the sale would result in irreparable injury to the person.",
    "(3) To request the release of all or a part of the property to the person.",
    "(4) To request a stay of collection activities.",
    "(b) The application shall be filed within 30 days after service of the notice of jeopardy determination and shall be in writing and state the specific factual and legal grounds upon which it is founded. No security need be posted to file the application and to obtain this hearing. However, if the person does not deposit within the 10-day period prescribed in Section 60332 that security as the board may deem necessary to ensure compliance with this part, the filing of the application shall not operate as a stay of collection activities, except sale of property seized after issuance of the jeopardy determination. Upon a showing of good cause for failure to file a timely application for administrative hearing, the board may allow a filing of the application and grant the person an administrative hearing. The filing of an application pursuant to this section shall not affect provisions of Section 60331 relating to the finality date of the determination or to penalty or interest."]
  -- CA:7700.5@RTC7700.5.2000105312
  | .ca7700x5 =>
    ["In accordance with these rules and regulations as the board may prescribe, the person against whom a jeopardy determination is made may apply for an administrative hearing for one or more of the following purposes:",
    "(a) To establish that the determination is excessive.",
    "(b) To establish that the sale of property that may be seized after issuance of the jeopardy determination or any part thereof shall be delayed pending the administrative hearing because the sale would result in irreparable injury to the person.",
    "(c) To request the release of all or a part of the property to the person.",
    "(d) To request a stay of collection activities. The application shall be filed within 30 days after service of the notice of jeopardy determination and shall be in writing and state the specific factual and legal grounds upon which it is founded. No security need be posted to file the application and to obtain this hearing. However, if the person does not deposit within the 10-day period prescribed in Section 7700, such security as the board may deem necessary to ensure compliance with this part, the filing of the application shall not operate as a stay of collection activities, except sale of property seized after issuance of the jeopardy determination. Upon a showing of good cause for failure to file a timely application for administrative hearing, the board may allow a filing of the application and grant the person an administrative hearing. The filing of an application pursuant to this section shall not affect provisions of Section 7699 relating to the finality date of the determination or to penalty or interest."]
  -- CA:8828.5@RTC8828.5.1977329
  | .ca8828x5 =>
    ["In accordance with such rules and regulations as the board may prescribe, the person against whom a jeopardy determination is made may apply for an administrative hearing for one or more of the following purposes:",
    "(a) To establish that the determination is excessive; or",
    "(b) To establish that the sale of property that may be seized after issuance of the jeopardy determination or any part thereof shall be delayed pending the administrative hearing because the sale would result in irreparable injury to the person; or",
    "(c) To request the release of all or a part of the property to the person; or",
    "(d) To request a stay of collection activities.",
    "The application shall be filed within 30 days after service of the notice of jeopardy determination and shall be in writing and state the specific factual and legal grounds upon which it is founded. No security need be posted to file the application and to obtain this hearing. However, if the person does not deposit within the 10-day period prescribed in Section 8828, such security as the board may deem necessary to ensure compliance with this part, the filing of the application shall not operate as a stay of collection activities, except sale of property seized after issuance of the jeopardy determination. Upon a showing of good cause for failure to file a timely application for administrative hearing, the board may allow a filing of the application and grant the person an administrative hearing. The filing of an application pursuant to this section shall not affect provisions of Section 8827 relating to the finality date of the determination or to penalty or interest."]
  -- CA:6538.5@RTC6538.5.1977329
  | .ca6538x5 =>
    ["In accordance with such rules and regulations as the board may prescribe, the person against whom a jeopardy determination is made may apply for an administrative hearing for one or more of the following purposes:",
    "(a) To establish that the determination is excessive; or",
    "(b) To establish that the sale of property that may be seized after issuance of the jeopardy determination or any part thereof shall be delayed pending the administrative hearing because the sale would result in irreparable injury to the person; or",
    "(c) To request the release of all or a part of the property to the person; or",
    "(d) To request a stay of collection activities.",
    "The application shall be filed within 30 days after service of the notice of jeopardy determination and shall be in writing and state the specific factual and legal grounds upon which it is founded. No security need be posted to file the application and to obtain this hearing. However, if the person does not deposit within the 10-day period prescribed in Section 6538, such security as the board may deem necessary to ensure compliance with this part, the filing of the application shall not operate as a stay of collection activities, except sale of property seized after issuance of the jeopardy determination. Upon a showing of good cause for failure to file a timely application for administrative hearing, the board may allow a filing of the application and grant the person an administrative hearing. The filing of an application pursuant to this section shall not affect provisions of Section 6537 relating to the finality date of the determination or to penalty or interest."]
  -- CA:60334@RTC60334.199491217
  | .ca60334 =>
    ["If the board deems it necessary in order to ensure payment to the state of the amount of taxes due from any supplier under this part, it may require the supplier to make returns and payments of taxes on a weekly basis. The supplier shall then file a return each Tuesday showing the total number of gallons of diesel fuel removed, entered or sold by him or her during the week ending the Saturday next preceding, the amount of tax due for that week, and any other information as the board deems necessary for the proper administration of this article. The return shall be accompanied by a remittance payable to the board for the amount of tax due for the period covered."]
  -- CA:60335@RTC60335.199491217
  | .ca60335 =>
    ["A supplier required to make weekly payments is not relieved of the duty of filing the verified monthly return required by Article 1 (commencing with Section 60201)."]
  -- CA:60336@RTC60336.199491217
  | .ca60336 =>
    ["Whenever any supplier who is required to pay tax in weekly installments as provided by Section 60334 fails to make a weekly return or to pay the full amount in accordance with the terms and conditions prescribed by the board, the supplier’s license may be revoked forthwith."]
  -- CA:60337@RTC60337.199491217
  | .ca60337 =>
    ["If a supplier fails to make a weekly return or to pay any weekly installment of the tax, or any part thereof, pursuant to the requirement imposed upon the supplier under Section 60334, the full amount of the installment becomes immediately due and payable. The board shall thereupon make a jeopardy determination under Section 60330 and the board shall forthwith collect the tax due from the supplier in the manner prescribed by Chapter 6 (commencing with Section 60201) and Chapter 7 (commencing with Section 60401). All provisions of those chapters, where relevant, apply to collections required to be made under this article."]
  -- CA:60338@RTC60338.199491217
  | .ca60338 =>
    ["If any supplier fails to pay any weekly installment of tax shown to be due by the supplier’s weekly return on the Tuesday when required to be paid, a penalty of 5 percent shall be added thereto. In addition, if any weekly installment of tax remains unpaid on the last day of the calendar month following the month during which the last of the removals, entries, or sales occurred on which the weekly installment was levied, a penalty of 10 percent of the installment, exclusive of penalties, shall be added thereto.",
    "The weekly installment shall be deemed not paid or unpaid on any particular day:",
    "(a) If not paid prior to 5 p.m. of that day, when paid in person.",
    "(b) If the envelope in which the remittance is enclosed bears a post office cancellation mark dated later than that day, when paid by mail."]
  -- CA:60339@RTC60339.199491217
  | .ca60339 =>
    ["All jeopardy determinations including those made under Section 60337, exclusive of penalty, shall bear interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the last day of the month following the reporting period for which the amount or any portion thereof should have been returned until the date of payment."]
  -- CA:7701@RTC7701.2000105312
  | .ca7701 =>
    ["If the board deems the procedure necessary in order to insure payment to the state of the amount of taxes due from any supplier under this part, it may require the supplier to make returns and payments of taxes on a weekly basis. The supplier must then file a return each Tuesday showing the total number of gallons of motor vehicle fuel removed, entered, or sold by the supplier during the week ending the Saturday next preceding, the amount of tax due for that week and such other information as the board deems necessary for the proper administration of this article. The return shall be accompanied by a remittance payable to the Controller for the amount of tax due for the period covered."]
  -- CA:7702@RTC7702.2000105312
  | .ca7702 =>
    ["A supplier required to make weekly payments is not relieved of the duty of filing the verified monthly return required by Article 1 (commencing with Section 7651)."]
  -- CA:7703@RTC7703.2000105312
  | .ca7703 =>
    ["Whenever any supplier who is required to pay tax in weekly installments as provided by Section 7701 fails to make a weekly return or to pay the full amount in accordance with the terms and conditions prescribed by the board, the supplier’s license may be revoked forthwith."]
  -- CA:7704@RTC7704.2000105312
  | .ca7704 =>
    ["If a supplier fails to make the supplier’s weekly return or to pay any weekly installment of the tax, or any part thereof, pursuant to the requirement imposed upon the supplier under Section 7701, the full amount of the installment becomes immediately due and payable. The board shall thereupon make a jeopardy determination under Section 7698 and the Controller and the Attorney General shall forthwith collect the tax due from the supplier in the manner prescribed by Chapters 5 (commencing with Section 7651) and 6 (commencing with Section 7851). All provisions of those chapters, where relevant, apply to collections required to be made under this article."]
  -- CA:7705@RTC7705.2000105312
  | .ca7705 =>
    ["If any supplier fails to pay any weekly installment of tax shown to be due by the supplier’s return on the Tuesday when required to be paid, a penalty of 5 percent shall be added thereto. In addition, if any weekly installment of tax remains unpaid on the last day of the month following the month during which the last of the removals, entries for sales occurred on which the weekly installment was levied, a penalty of 10 percent of the installment, exclusive of penalties, shall be added thereto.",
    "The weekly installment shall be deemed not paid or unpaid on any particular day:",
    "(a) If not paid prior to 5 p.m. of that day, when paid in person.",
    "(b) If the envelope in which the remittance is enclosed bears a post office cancellation mark dated later than that day, when paid by mail."]
  -- CA:7706@RTC7706.2000105312
  | .ca7706 =>
    ["All jeopardy determinations including those made under Section 7704, exclusive of penalty, shall bear interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the last day of the month following the close of the monthly period for which the amount or any portion thereof should have been returned until the date of payment."]
  -- CA:30459.1@RTC30459.1.20235117
  | .ca30459x1 =>
    ["(a) It is the intent of the Legislature that the department, its staff, and the Attorney General pursue settlements as authorized under this section with respect to civil tax matters in dispute that are the subject of protests, appeals, or refund claims, consistent with a reasonable evaluation of the costs and risks associated with litigation of these matters.",
    "(b) (1) Except as provided in paragraph (2), no recommendation of settlement shall be submitted to the director for approval unless and until that recommendation has been submitted by the chief counsel to the Attorney General. Within 30 days of receiving that recommendation, the Attorney General shall review the recommendation and advise the chief counsel, in writing, of their conclusions as to whether the recommendation is reasonable from an overall perspective. The chief counsel shall, with each recommendation of settlement submitted to the director, also submit the Attorney General’s written conclusions obtained pursuant to this paragraph.",
    "(2) (A) A settlement of any civil tax matter in dispute involving a reduction of tax or penalties in settlement, the total of which reduction of tax and penalties in settlement does not exceed eleven thousand five hundred dollars ($11,500), may be approved by the director.",
    "(B) Beginning on July 1, 2029, and each fifth fiscal year thereafter, the department shall adjust the amount specified in subparagraph (A) by increasing that amount by a percentage amount equal to the increase in the California Consumer Price Index, as calculated by the Department of Finance, with the resulting amount rounded to the nearest one hundred dollars ($100). The first adjustment pursuant to this subparagraph shall be a percentage amount equal to the increase in the California Consumer Price Index from January 1, 2024, to January 1, 2029. Subsequent fifth fiscal year adjustments shall cover subsequent five-year periods. The incremental change shall be added to the previously adjusted amount.",
    "(c) Whenever a reduction of tax, or penalties, or total tax and penalties in settlement in excess of five hundred dollars ($500) is approved pursuant to this section, there shall be placed on file, for at least one year, in the office of the director of the department a public record with respect to that settlement. The public record shall include all of the following information:",
    "(1) The name or names of the taxpayers who are parties to the settlement.",
    "(2) The total amount in dispute.",
    "(3) The amount agreed to pursuant to the settlement.",
    "(4) A summary of the reasons why the settlement is in the best interests of the State of California.",
    "(5) (A) For any settlement approved by the director, except for those settlements approved pursuant to paragraph (2) of subdivision (b), the Attorney General’s conclusion as to whether the recommendation of settlement was reasonable from an overall perspective.",
    "(B) The public record shall not include any information that relates to any trade secret, patent, process, style of work, apparatus, business secret, or organizational structure that, if disclosed, would adversely affect the taxpayer or the national defense.",
    "(d) The director shall not participate in the settlement of tax matters pursuant to this section, except as provided in subdivision (e).",
    "(e) (1) Any recommendation for settlement shall be approved or disapproved by the director within 45 days of the submission of that recommendation to the director. Any recommendation for settlement that is not either approved or disapproved by the director within 45 days of the submission of that recommendation shall be deemed approved.",
    "(2) Where the director disapproves a recommendation for settlement, at the discretion of the director and chief counsel, the matter shall be remanded to staff for further negotiation, and may be resubmitted to the director, in the same manner and subject to the same requirements as the initial submission.",
    "(f) All settlements entered into pursuant to this section shall be final and nonappealable, except upon a showing of fraud or misrepresentation with respect to a material fact.",
    "(g) Except as provided in subdivision (c), any settlement considered or entered into pursuant to this section shall constitute confidential tax information for purposes of Section 30455.",
    "(h) The Legislature finds that it is essential for fiscal purposes that the settlement program authorized by this section be expeditiously implemented. Accordingly, Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any determination, rule, notice, or guideline established or issued by the department in implementing and administering the settlement program authorized by this section.",
    "(i) The amendments made to this section by the act adding this subdivision shall apply to any settlements approved on or after January 1, 2024."]
  -- CA:32471@RTC32471.200636412
  | .ca32471 =>
    ["(a) It is the intent of the Legislature that the State Board of Equalization, its staff, and the Attorney General pursue settlements as authorized under this section with respect to civil tax matters in dispute that are the subject of protests, appeals, or refund claims, consistent with a reasonable evaluation of the costs and risks associated with litigation of these matters.",
    "(b) (1) Except as provided in paragraph (3) and subject to paragraph (2), the executive director or chief counsel, if authorized by the executive director, of the board may recommend to the State Board of Equalization, itself, a settlement of any civil tax matter in dispute.",
    "(2) No recommendation of settlement shall be submitted to the board, itself, unless and until that recommendation has been submitted by the executive director or chief counsel to the Attorney General. Within 30 days of receiving that recommendation, the Attorney General shall review the recommendation and advise, in writing, the executive director or chief counsel of the board of his or her conclusions as to whether the recommendation is reasonable from an overall perspective. The executive director or chief counsel shall, with each recommendation of settlement submitted to the board, itself, also submit the Attorney General’s written conclusions obtained pursuant to this paragraph.",
    "(3) A settlement of any civil tax matter in dispute involving a reduction of tax or penalties in settlement, the total of which reduction of tax and penalties in settlement does not exceed five thousand dollars ($5,000), may be approved by the executive director and chief counsel, jointly. The executive director shall notify the board, itself, of any settlement approved pursuant to this paragraph.",
    "(c) Whenever a reduction of tax, or penalties, or total tax and penalties in settlement in excess of five hundred dollars ($500) is approved pursuant to this section, there shall be placed on file, for at least one year, in the office of the executive director of the board a public record with respect to that settlement. The public record shall include all of the following information:",
    "(1) The name or names of the taxpayers who are parties to the settlement.",
    "(2) The total amount in dispute.",
    "(3) The amount agreed to pursuant to the settlement.",
    "(4) A summary of the reasons why the settlement is in the best interests of the State of California.",
    "(5) For any settlement approved by the board, itself, the Attorney General’s conclusion as to whether the recommendation of settlement was reasonable from an overall perspective.",
    "The public record shall not include any information that relates to any trade secret, patent, process, style of work, apparatus, business secret, or organizational structure that, if disclosed, would adversely affect the taxpayer or the national defense.",
    "(d) The members of the State Board of Equalization shall not participate in the settlement of tax matters pursuant to this section, except as provided in subdivision (e).",
    "(e) (1) Any recommendation for settlement shall be approved or disapproved by the board, itself, within 45 days of the submission of that recommendation to the board. Any recommendation for settlement that is not either approved or disapproved by the board, itself, within 45 days of the submission of that recommendation shall be deemed approved. Upon approval of a recommendation for settlement, the matter shall be referred back to the executive director or chief counsel in accordance with the decision of the board.",
    "(2) Disapproval of a recommendation for settlement shall be made only by a majority vote of the board. Where the board disapproves a recommendation for settlement, the matter shall be remanded to board staff for further negotiation, and may be resubmitted to the board, in the same manner and subject to the same requirements as the initial submission, at the discretion of the executive director or chief counsel.",
    "(f) All settlements entered into pursuant to this section shall be final and nonappealable, except upon a showing of fraud or misrepresentation with respect to a material fact.",
    "(g) Any proceedings undertaken by the board itself pursuant to a settlement as described in this section shall be conducted in a closed session or sessions. Except as provided in subdivision (c), any settlement considered or entered into pursuant to this section shall constitute confidential tax information for purposes of Section 32455.",
    "(h) This section shall apply only to civil tax matters in dispute on or after the effective date of the act adding this subdivision.",
    "(i) The Legislature finds that it is essential for fiscal purposes that the settlement program authorized by this section be expeditiously implemented. Accordingly, Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any determination, rule, notice, or guideline established or issued by the board in implementing and administering the settlement program authorized by this section."]
  -- CA:40211@RTC40211.202351118
  | .ca40211 =>
    ["(a) It is the intent of the Legislature that the department, its staff, and the Attorney General pursue settlements as authorized under this section with respect to surcharge matters in dispute that are the subject of protests, appeals, or refund claims, consistent with a reasonable evaluation of the costs and risks associated with litigation of these matters.",
    "(b) (1) Except as provided in paragraph (2), no recommendation of settlement shall be submitted to the director for approval unless and until that recommendation has been submitted by the chief counsel to the Attorney General. Within 30 days of receiving that recommendation, the Attorney General shall review the recommendation and advise the chief counsel, in writing, of their conclusions as to whether the recommendation is reasonable from an overall perspective. The chief counsel shall, with each recommendation of settlement submitted to the director, also submit the Attorney General’s written conclusions obtained pursuant to this paragraph.",
    "(2) (A) A settlement of any civil surcharge matter in dispute involving a reduction of surcharge or penalties in settlement, the total of which reduction of surcharge and penalties in settlement does not exceed eleven thousand five hundred dollars ($11,500), may be approved by the director.",
    "(B) Beginning on July 1, 2029, and each fifth fiscal year thereafter, the department shall adjust the amount specified in subparagraph (A) by increasing that amount by a percentage amount equal to the increase in the California Consumer Price Index, as calculated by the Department of Finance with the resulting amount rounded to the nearest one hundred dollars ($100). The first adjustment pursuant to this subparagraph shall be a percentage amount equal to the increase in the California Consumer Price Index from January 1, 2024, to January 1, 2029. Subsequent fifth fiscal year adjustments shall cover subsequent five-year periods. The incremental change shall be added to the previously adjusted amount.",
    "(c) Whenever a reduction of surcharge, or penalties, or total surcharge and penalties in settlement in excess of five hundred dollars ($500) is approved pursuant to this section, there shall be placed on file, for at least one year, in the office of the director of the department a public record with respect to that settlement. The public record shall include all of the following information:",
    "(1) The name or names of the surcharge payers who are parties to the settlement.",
    "(2) The total amount in dispute.",
    "(3) The amount agreed to pursuant to the settlement.",
    "(4) A summary of the reasons why the settlement is in the best interests of the State of California.",
    "(5) (A) For any settlement approved by the director, except those settlements approved pursuant to paragraph (2) of subdivision (b), the Attorney General’s conclusion as to whether the recommendation of settlement was reasonable from an overall perspective.",
    "(B) The public record shall not include any information that relates to any trade secret, patent, process, style of work, apparatus, business secret, or organizational structure that, if disclosed, would adversely affect the surcharge payer or the national defense.",
    "(d) The director shall not participate in the settlement of surcharge matters pursuant to this section, except as provided in subdivision (e).",
    "(e) (1) Any recommendation for settlement shall be approved or disapproved by the director within 45 days of the submission of that recommendation to the director. Any recommendation for settlement that is not either approved or disapproved by the director within 45 days of the submission of that recommendation shall be deemed approved.",
    "(2) Where the director disapproves a recommendation for settlement, at the discretion of the director and chief counsel, the matter shall be remanded to staff for further negotiation, and may be resubmitted to the director, in the same manner and subject to the same requirements as the initial submission.",
    "(f) All settlements entered into pursuant to this section shall be final and nonappealable, except upon a showing of fraud or misrepresentation with respect to a material fact.",
    "(g) The Legislature finds that it is essential for fiscal purposes that the settlement program authorized by this section be expeditiously implemented. Accordingly, Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any determination, rule, notice, or guideline established or issued by the department in implementing and administering the settlement program authorized by this section.",
    "(h) The amendments made to this section by the act adding this subdivision shall apply to any settlements approved on or after January 1, 2024."]
  -- CA:41171@RTC41171.202351125
  | .ca41171 =>
    ["(a) It is the intent of the Legislature that the department, its staff, and the Attorney General pursue settlements as authorized under this section with respect to surcharge matters in dispute that are the subject of protests, appeals, or refund claims, consistent with a reasonable evaluation of the costs and risks associated with litigation of these matters.",
    "(b) (1) Except as provided in paragraph (2), no recommendation of settlement shall be submitted to the director for approval unless and until that recommendation has been submitted by the chief counsel to the Attorney General. Within 30 days of receiving that recommendation, the Attorney General shall review the recommendation and advise the chief counsel, in writing, of their conclusions as to whether the recommendation is reasonable from an overall perspective. The chief counsel shall, with each recommendation of settlement submitted to the director also submit the Attorney General’s written conclusions obtained pursuant to this paragraph.",
    "(2) (A) A settlement of any civil surcharge matter in dispute involving a reduction of surcharge or penalties in settlement, the total of which reduction of surcharge and penalties in settlement does not exceed eleven thousand five hundred dollars ($11,500), may be approved by the director.",
    "(B) Beginning on July 1, 2029, and each fifth fiscal year thereafter, the department shall adjust the amount specified in subparagraph (A) by increasing that amount by a percentage amount equal to the increase in the California Consumer Price Index, as calculated by the Department of Finance with the resulting amount rounded to the nearest one hundred dollars ($100). The first adjustment pursuant to this subparagraph shall be a percentage amount equal to the increase in the California Consumer Price Index from January 1, 2024, to January 1, 2029. Subsequent fifth fiscal year adjustments shall cover subsequent five-year periods. The incremental change shall be added to the previously adjusted amount.",
    "(c) Whenever a reduction of surcharge, or penalties, or total surcharge and penalties in settlement in excess of five hundred dollars ($500) is approved pursuant to this section, there shall be placed on file, for at least one year, in the office of the director of the department a public record with respect to that settlement. The public record shall include all of the following information:",
    "(1) The name or names of the surcharge payers who are parties to the settlement.",
    "(2) The total amount in dispute.",
    "(3) The amount agreed to pursuant to the settlement.",
    "(4) A summary of the reasons why the settlement is in the best interests of the State of California.",
    "(5) (A) For any settlement approved by the director, except those settlements approved pursuant to paragraph (2) of subdivision (b), the Attorney General’s conclusion as to whether the recommendation of settlement was reasonable from an overall perspective.",
    "(B) The public record shall not include any information that relates to any trade secret, patent, process, style of work, apparatus, business secret, or organizational structure that, if disclosed, would adversely affect the surcharge payer or the national defense.",
    "(d) The director shall not participate in the settlement of surcharge matters pursuant to this section, except as provided in subdivision (e).",
    "(e) (1) Any recommendation for settlement shall be approved or disapproved by the director within 45 days of the submission of that recommendation to the director. Any recommendation for settlement that is not either approved or disapproved by the director within 45 days of the submission of that recommendation shall be deemed approved.",
    "(2) Where the director disapproves a recommendation for settlement, at the discretion of the director and chief counsel, the matter shall be remanded to staff for further negotiation, and may be resubmitted to the director, in the same manner and subject to the same requirements as the initial submission.",
    "(f) All settlements entered into pursuant to this section shall be final and nonappealable, except upon a showing of fraud or misrepresentation with respect to a material fact.",
    "(g) The Legislature finds that it is essential for fiscal purposes that the settlement program authorized by this section be expeditiously implemented. Accordingly, Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any determination, rule, notice, or guideline established or issued by the department in implementing and administering the settlement program authorized by this section.",
    "(h) The amendments made to this section by the act adding this subdivision shall apply to any settlements approved on or after January 1, 2024."]
  -- CA:43522@RTC43522.202351128
  | .ca43522 =>
    ["(a) It is the intent of the Legislature that the California Department of Tax and Fee Administration, its staff, and the Attorney General pursue settlements as authorized under this section with respect to civil tax matters in dispute, which arise under Section 105190 or 105310 of the Health and Safety Code, that are the subject of protests, appeals, or refund claims, consistent with a reasonable evaluation of the costs and risks associated with litigation of these matters.",
    "(b) (1) Except as provided in paragraph (2), no recommendation of settlement shall be submitted to the director for approval unless and until that recommendation has been submitted by the chief counsel to the Attorney General. Within 30 days of receiving that recommendation, the Attorney General shall review the recommendation and advise the chief counsel, in writing, of their conclusions as to whether the recommendation is reasonable from an overall perspective. The chief counsel shall, with each recommendation of settlement submitted to the director, also submit the Attorney General’s written conclusions obtained pursuant to this paragraph.",
    "(2) (A) A settlement of any civil tax matter in dispute involving a reduction of tax or penalties in settlement, the total of which reduction of tax and penalties in settlement does not exceed eleven thousand five hundred dollars ($11,500), may be approved by the director.",
    "(B) Beginning on July 1, 2029, and each fifth fiscal year thereafter, the department shall adjust the amount specified in subparagraph (A) by increasing that amount by a percentage amount equal to the increase in the California Consumer Price Index, as calculated by the Department of Finance, with the resulting amount rounded to the nearest one hundred dollars ($100). The first adjustment pursuant to this subparagraph shall be a percentage amount equal to the increase in the California Consumer Price Index from January 1, 2024, to January 1, 2029. Subsequent fifth fiscal year adjustments shall cover subsequent five-year periods. The incremental change shall be added to the previously adjusted amount.",
    "(c) Whenever a reduction of tax, or penalties, or total tax and penalties in settlement in excess of five hundred dollars ($500) is approved pursuant to this section, there shall be placed on file, for at least one year, in the office of the director of the California Department of Tax and Fee Administration a public record with respect to that settlement. The public record shall include all of the following information:",
    "(1) The name or names of the taxpayers who are parties to the settlement.",
    "(2) The total amount in dispute.",
    "(3) The amount agreed to pursuant to the settlement.",
    "(4) A summary of the reasons why the settlement is in the best interests of the State of California.",
    "(5) (A) For any settlement approved by the director, except those settlements approved pursuant to paragraph (2) of subdivision (b), the Attorney General’s conclusion as to whether the recommendation of settlement was reasonable from an overall perspective.",
    "(B) The public record shall not include any information that relates to any trade secret, patent, process, style of work, apparatus, business secret, or organizational structure that, if disclosed, would adversely affect the taxpayer or the national defense.",
    "(d) The director shall not participate in the settlement of tax matters pursuant to this section, except as provided in subdivision (e).",
    "(e) (1) Any recommendation for settlement shall be approved or disapproved by the director within 45 days of the submission of that recommendation to the director. Any recommendation for settlement that is not either approved or disapproved by the director within 45 days of the submission of that recommendation shall be deemed approved.",
    "(2) Where the director disapproves a recommendation for settlement, at the discretion of the director and chief counsel, the matter shall be remanded to staff for further negotiation, and may be resubmitted to the director, in the same manner and subject to the same requirements as the initial submission.",
    "(f) All settlements entered into pursuant to this section shall be final and nonappealable, except upon a showing of fraud or misrepresentation with respect to a material fact.",
    "(g) Except as provided in subdivision (c), any settlement considered or entered into pursuant to this section shall constitute confidential tax information for purposes of Section 43651.",
    "(h) The Legislature finds that it is essential for fiscal purposes that the settlement program authorized by this section be expeditiously implemented. Accordingly, Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any determination, rule, notice, or guideline established or issued by the California Department of Tax and Fee Administration in implementing and administering the settlement program authorized by this section.",
    "(i) The amendments made to this section by the act adding this subdivision shall apply to any settlements approved on or after January 1, 2024."]
  -- CA:45867@RTC45867.202351130
  | .ca45867 =>
    ["(a) It is the intent of the Legislature that the department, its staff, and the Attorney General pursue settlements as authorized under this section with respect to fee matters in dispute that are the subject of protests, appeals, or refund claims, consistent with a reasonable evaluation of the costs and risks associated with litigation of these matters.",
    "(b) (1) Except as provided in paragraph (2), no recommendation of settlement shall be submitted to the director for approval unless and until that recommendation has been submitted by the chief counsel to the Attorney General. Within 30 days of receiving that recommendation, the Attorney General shall review the recommendation and advise the chief counsel, in writing, of their conclusions as to whether the recommendation is reasonable from an overall perspective. The chief counsel shall, with each recommendation of settlement submitted to the director, also submit the Attorney General’s written conclusions obtained pursuant to this paragraph.",
    "(2) (A) A settlement of any civil fee matter in dispute involving a reduction of fee or penalties in settlement, the total of which reduction of fee and penalties in settlement does not exceed eleven thousand five hundred dollars ($11,500), may be approved by the director.",
    "(B) Beginning on July 1, 2029, and each fifth fiscal year thereafter, the department shall adjust the amount specified in subparagraph (A) by increasing that amount by a percentage amount equal to the increase in the California Consumer Price Index, as calculated by the Department of Finance, with the resulting amount rounded to the nearest one hundred dollars ($100). The first adjustment pursuant to this subparagraph shall be a percentage amount equal to the increase in the California Consumer Price Index from January 1, 2024, to January 1, 2029. Subsequent fifth fiscal year adjustments shall cover subsequent five-year periods. The incremental change shall be added to the previously adjusted amount.",
    "(c) Whenever a reduction of fees, or penalties, or total fees and penalties in settlement in excess of five hundred dollars ($500) is approved pursuant to this section, there shall be placed on file, for at least one year, in the office of the director of the department a public record with respect to that settlement. The public record shall include all of the following information:",
    "(1) The name or names of the feepayers who are parties to the settlement.",
    "(2) The total amount in dispute.",
    "(3) The amount agreed to pursuant to the settlement.",
    "(4) A summary of the reasons why the settlement is in the best interests of the State of California.",
    "(5) (A) For any settlement approved by the director, except those settlements approved pursuant to paragraph (2) of subdivision (b), the Attorney General’s conclusion as to whether the recommendation of settlement was reasonable from an overall perspective.",
    "(B) The public record shall not include any information that relates to any trade secret, patent, process, style of work, apparatus, business secret, or organizational structure that, if disclosed, would adversely affect the feepayer or the national defense.",
    "(d) The director shall not participate in the settlement of fee matters pursuant to this section, except as provided in subdivision (e).",
    "(e) (1) Any recommendation for settlement shall be approved or disapproved by the director within 45 days of the submission of that recommendation to the director. Any recommendation for settlement that is not either approved or disapproved by the director within 45 days of the submission of that recommendation shall be deemed approved.",
    "(2) Where the director disapproves a recommendation for settlement, at the discretion of the director and chief counsel, the matter shall be remanded to staff for further negotiation, and may be resubmitted to the director, in the same manner and subject to the same requirements as the initial submission.",
    "(f) All settlements entered into pursuant to this section shall be final and nonappealable, except upon a showing of fraud or misrepresentation with respect to a material fact.",
    "(g) Except as provided in subdivision (c), any settlement considered or entered into pursuant to this section shall constitute confidential information for purposes of Section 45982.",
    "(h) The Legislature finds that it is essential for fiscal purposes that the settlement program authorized by this section be expeditiously implemented. Accordingly, Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any determination, rule, notice, or guideline established or issued by the department in implementing and administering the settlement program authorized by this section.",
    "(i) The amendments made to this section by the act adding this subdivision shall apply to any settlements approved on or after January 1, 2024."]
  -- CA:46622@RTC46622.202351132
  | .ca46622 =>
    ["(a) It is the intent of the Legislature that the department, its staff, and the Attorney General pursue settlements as authorized under this section with respect to fee matters in dispute that are the subject of protests, appeals, or refund claims, consistent with a reasonable evaluation of the costs and risks associated with litigation of these matters.",
    "(b) (1) Except as provided in paragraph (2), no recommendation of settlement shall be submitted to the director for approval unless and until that recommendation has been submitted by the chief counsel to the Attorney General. Within 30 days of receiving that recommendation, the Attorney General shall review the recommendation and advise the chief counsel, in writing, of their conclusions as to whether the recommendation is reasonable from an overall perspective. The chief counsel shall, with each recommendation of settlement submitted to the director, also submit the Attorney General’s written conclusions obtained pursuant to this paragraph.",
    "(2) (A) A settlement of any civil fee matter in dispute involving a reduction of fee or penalties in settlement, the total of which reduction of fee and penalties in settlement does not exceed eleven thousand five hundred dollars ($11,500), may be approved by the director.",
    "(B) Beginning on July 1, 2029, and each fifth fiscal year thereafter, the department shall adjust the amount specified in subparagraph (A) by increasing that amount by a percentage amount equal to the increase in the California Consumer Price Index, as calculated by the Department of Finance, with the resulting amount rounded to the nearest one hundred dollars ($100). The first adjustment pursuant to this subparagraph shall be a percentage amount equal to the increase in the California Consumer Price Index from January 1, 2024, to January 1, 2029. Subsequent fifth fiscal year adjustments shall cover subsequent five-year periods. The incremental change shall be added to the previously adjusted amount.",
    "(c) Whenever a reduction of fee, or penalties, or total fees and penalties in settlement in excess of five hundred dollars ($500) is approved pursuant to this section, there shall be placed on file, for at least one year, in the office of the director of the department a public record with respect to that settlement. The public record shall include all of the following information:",
    "(1) The name or names of the feepayers who are parties to the settlement.",
    "(2) The total amount in dispute.",
    "(3) The amount agreed to pursuant to the settlement.",
    "(4) A summary of the reasons why the settlement is in the best interests of the State of California.",
    "(5) (A) For any settlement approved by the director, except those settlements approved pursuant to paragraph (2) of subdivision (b), the Attorney General’s conclusion as to whether the recommendation of settlement was reasonable from an overall perspective.",
    "(B) The public record shall not include any information that relates to any trade secret, patent, process, style of work, apparatus, business secret, or organizational structure that, if disclosed, would adversely affect the feepayer or the national defense.",
    "(d) The director shall not participate in the settlement of fee matters pursuant to this section, except as provided in subdivision (e).",
    "(e) (1) Any recommendation of settlement shall be approved or disapproved by the director within 45 days of the submission of that recommendation to the director. Any recommendation for settlement that is not either approved or disapproved by the director within 45 days of the submission of that recommendation shall be deemed approved.",
    "(2) Where the director disapproves a recommendation for settlement, at the discretion of the director and chief counsel, the matter shall be remanded to staff for further negotiation, and may be resubmitted to the director, in the same manner and subject to the same requirements as the initial submission.",
    "(f) All settlements entered into pursuant to this section shall be final and nonappealable, except upon a showing of fraud or misrepresentation with respect to a material fact.",
    "(g) The Legislature finds that it is essential for fiscal purposes that the settlement program authorized by this section be expeditiously implemented. Accordingly, Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any determination, rule, notice, or guideline established or issued by the department in implementing and administering the settlement program authorized by this section.",
    "(h) The amendments made to this section by the act adding this subdivision shall apply to any settlements approved on or after January 1, 2024."]
  -- CA:50156.11@RTC50156.11.202351134
  | .ca50156x11 =>
    ["(a) It is the intent of the Legislature that the department, its staff, and the Attorney General pursue settlements as authorized under this section with respect to fee matters in dispute that are the subject of protests, appeals, or refund claims, consistent with a reasonable evaluation of the costs and risks associated with litigation of these matters.",
    "(b) (1) Except as provided in paragraph (2), no recommendation of settlement shall be submitted to the director for approval unless and until that recommendation has been submitted by the chief counsel to the Attorney General. Within 30 days of receiving that recommendation, the Attorney General shall review the recommendation and advise the chief counsel, in writing, of their conclusions as to whether the recommendation is reasonable from an overall perspective. The chief counsel shall, with each recommendation of settlement submitted to the director, also submit the Attorney General’s written conclusions obtained pursuant to this paragraph.",
    "(2) (A) A settlement of any civil fee matter in dispute involving a reduction of fee or penalties in settlement, the total of which reduction of fee and penalties in settlement does not exceed eleven thousand five hundred dollars ($11,500), may be approved by the director.",
    "(B) Beginning on July 1, 2029, and each fifth fiscal year thereafter, the department shall adjust the amount specified in subparagraph (A) by increasing that amount by a percentage amount equal to the increase in the California Consumer Price Index, as calculated by the Department of Finance with the resulting amount rounded to the nearest one hundred dollars ($100). The first adjustment pursuant to this subparagraph shall be a percentage amount equal to the increase in the California Consumer Price Index from January 1, 2024, to January 1, 2029. Subsequent fifth fiscal year adjustments shall cover subsequent five-year periods. The incremental change shall be added to the previously adjusted amount.",
    "(c) Whenever a reduction of fees, or penalties, or total fees and penalties in settlement in excess of five hundred dollars ($500) is approved pursuant to this section, there shall be placed on file, for at least one year, in the office of the director of the department a public record with respect to that settlement. The public record shall include all of the following information:",
    "(1) The name or names of the feepayers who are parties to the settlement.",
    "(2) The total amount in dispute.",
    "(3) The amount agreed to pursuant to the settlement.",
    "(4) A summary of the reasons why the settlement is in the best interests of the State of California.",
    "(5) (A) For any settlement approved by the director, except those settlements approved pursuant to paragraph (2) of subdivision (b), the Attorney General’s conclusion as to whether the recommendation of settlement was reasonable from an overall perspective.",
    "(B) The public record shall not include any information that relates to any trade secret, patent, process, style of work, apparatus, business secret, or organizational structure that, if disclosed, would adversely affect the feepayer or the national defense.",
    "(d) The director shall not participate in the settlement of fee matters pursuant to this section, except as provided in subdivision (e).",
    "(e) (1) Any recommendation for settlement shall be approved or disapproved by the director within 45 days of the submission of that recommendation to the director. Any recommendation for settlement that is not either approved or disapproved by the director within 45 days of the submission of that recommendation shall be deemed approved.",
    "(2) Where the director disapproves a recommendation for settlement, at the discretion of the director and chief counsel, the matter shall be remanded to staff for further negotiation, and may be resubmitted to the director, in the same manner and subject to the same requirements as the initial submission.",
    "(f) All settlements entered into pursuant to this section shall be final and nonappealable, except upon a showing of fraud or misrepresentation with respect to a material fact.",
    "(g) The Legislature finds that it is essential for fiscal purposes that the settlement program authorized by this section be expeditiously implemented. Accordingly, Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any determination, rule, notice, or guideline established or issued by the department in implementing and administering the settlement program authorized by this section.",
    "(h) The amendments made to this section by the act adding this subdivision shall apply to any settlements approved on or after January 1, 2024."]
  -- CA:55332@RTC55332.202351137
  | .ca55332 =>
    ["(a) It is the intent of the Legislature that the department, its staff, and the Attorney General pursue settlements as authorized under this section with respect to fee matters in dispute that are the subject of protests, appeals, or refund claims, consistent with a reasonable evaluation of the costs and risks associated with litigation of these matters.",
    "(b) (1) Except as provided in paragraph (2), no recommendation of settlement shall be submitted to the director for approval unless and until that recommendation has been submitted by the chief counsel to the Attorney General. Within 30 days of receiving that recommendation, the Attorney General shall review the recommendation and advise the chief counsel, in writing, of their conclusions as to whether the recommendation is reasonable from an overall perspective. The chief counsel shall, with each recommendation of settlement submitted to the director, also submit the Attorney General’s written conclusions obtained pursuant to this paragraph.",
    "(2) (A) A settlement of any civil fee matter in dispute involving a reduction of fee or penalties in settlement, the total of which reduction of fee and penalties in settlement does not exceed eleven thousand five hundred dollars ($11,500), may be approved by the director.",
    "(B) Beginning on July 1, 2029, and each fifth fiscal year thereafter, the department shall adjust the amount specified in subparagraph (A) by increasing that amount by a percentage amount equal to the increase in the California Consumer Price Index, as calculated by the Department of Finance with the resulting amount rounded to the nearest one hundred dollars ($100). The first adjustment pursuant to this subparagraph shall be a percentage amount equal to the increase in the California Consumer Price Index from January 1, 2024, to January 1, 2029. Subsequent fifth fiscal year adjustments shall cover subsequent five-year periods. The incremental change shall be added to the previously adjusted amount.",
    "(c) Whenever a reduction of fees, or penalties, or total fees and penalties in settlement in excess of five hundred dollars ($500) is approved pursuant to this section, there shall be placed on file, for at least one year, in the office of the director of the department a public record with respect to that settlement. The public record shall include all of the following information:",
    "(1) The name or names of the feepayers who are parties to the settlement.",
    "(2) The total amount in dispute.",
    "(3) The amount agreed to pursuant to the settlement.",
    "(4) A summary of the reasons why the settlement is in the best interests of the State of California.",
    "(5) (A) For any settlement approved by the director, except those settlements approved pursuant to paragraph (2) of subdivision (b), the Attorney General’s conclusion as to whether the recommendation of settlement was reasonable from an overall perspective.",
    "(B) The public record shall not include any information that relates to any trade secret, patent, process, style of work, apparatus, business secret, or organizational structure that, if disclosed, would adversely affect the feepayer or the national defense.",
    "(d) The director shall not participate in the settlement of fee matters pursuant to this section, except as provided in subdivision (e).",
    "(e) (1) Any recommendation for settlement shall be approved or disapproved by the director within 45 days of the submission of that recommendation to the director. Any recommendation for settlement that is not either approved or disapproved by the director within 45 days of the submission of that recommendation shall be deemed approved.",
    "(2) Where the director disapproves a recommendation for settlement, at the discretion of the director and chief counsel, the matter shall be remanded to staff for further negotiation, and may be resubmitted to the director, in the same manner and subject to the same requirements as the initial submission.",
    "(f) All settlements entered into pursuant to this section shall be final and nonappealable, except upon a showing of fraud or misrepresentation with respect to a material fact.",
    "(g) Except as provided in subdivision (c), any settlement considered or entered into pursuant to this section shall constitute confidential information for purposes of Section 55381.",
    "(h) The Legislature finds that it is essential for fiscal purposes that the settlement program authorized by this section be expeditiously implemented. Accordingly, Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any determination, rule, notice, or guideline established or issued by the department in implementing and administering the settlement program authorized by this section.",
    "(i) The amendments made to this section by the act adding this subdivision shall apply to any settlements approved on or after January 1, 2024."]
  -- CA:60636@RTC60636.202351140
  | .ca60636 =>
    ["(a) It is the intent of the Legislature that the department, its staff, and the Attorney General pursue settlements as authorized under this section with respect to civil tax matters in dispute that are the subject of protests, appeals, or refund claims, consistent with a reasonable evaluation of the costs and risks associated with litigation of these matters.",
    "(b) (1) Except as provided in paragraph (2), no recommendation of settlement shall be submitted to the director unless and until that recommendation has been submitted by the chief counsel to the Attorney General. Within 30 days of receiving that recommendation, the Attorney General shall review the recommendation and advise the chief counsel, in writing, of their conclusions as to whether the recommendation is reasonable from an overall perspective. The chief counsel shall, with each recommendation of settlement submitted to the director, also submit the Attorney General’s written conclusions obtained pursuant to this paragraph.",
    "(2) (A) A settlement of any civil tax matter in dispute involving a reduction of tax or penalties in settlement, the total of which reduction of tax and penalties in settlement does not exceed eleven thousand five hundred dollars ($11,500), may be approved by the director.",
    "(B) Beginning on July 1, 2029, and each fifth fiscal year thereafter, the department shall adjust the amount specified in subparagraph (A) by increasing that amount by a percentage amount equal to the increase in the California Consumer Price Index, as calculated by the Department of Finance with the resulting amount rounded to the nearest one hundred dollars ($100). The first adjustment pursuant to this subparagraph shall be a percentage amount equal to the increase in the California Consumer Price Index from January 1, 2024, to January 1, 2029. Subsequent fifth fiscal year adjustments shall cover subsequent five-year periods. The incremental change shall be added to the previously adjusted amount.",
    "(c) Whenever a reduction of tax, or penalties, or total tax and penalties in settlement in excess of five hundred dollars ($500) is approved pursuant to this section, there shall be placed on file, for at least one year, in the office of the director of the department a public record with respect to that settlement. The public record shall include all of the following information:",
    "(1) The name or names of the taxpayers who are parties to the settlement.",
    "(2) The total amount in dispute.",
    "(3) The amount agreed to pursuant to the settlement.",
    "(4) A summary of the reasons why the settlement is in the best interests of the State of California.",
    "(5) (A) For any settlement approved by the director, except those settlements approved pursuant to paragraph (2) of subdivision (b), the Attorney General’s conclusion as to whether the recommendation of settlement was reasonable from an overall perspective.",
    "(B) The public record shall not include any information that relates to any trade secret, patent, process, style of work, apparatus, business secret, or organizational structure that, if disclosed, would adversely affect the taxpayer or the national defense.",
    "(d) The director shall not participate in the settlement of tax matters pursuant to this section, except as provided in subdivision (e).",
    "(e) (1) Any recommendation for settlement shall be approved or disapproved by the director within 45 days of the submission of that recommendation to the director. Any recommendation for settlement that is not either approved or disapproved by the director within 45 days of the submission of that recommendation shall be deemed approved.",
    "(2) Where the director disapproves a recommendation for settlement, at the discretion of the director and chief counsel, the matter shall be remanded to staff for further negotiation, and may be resubmitted to the director, in the same manner and subject to the same requirements as the initial submission.",
    "(f) All settlements entered into pursuant to this section shall be final and nonappealable, except upon a showing of fraud or misrepresentation with respect to a material fact.",
    "(g) Except as provided in subdivision (c), any settlement considered or entered into pursuant to this section shall constitute confidential tax information for purposes of Section 60609.",
    "(h) The Legislature finds that it is essential for fiscal purposes that the settlement program authorized by this section be expeditiously implemented. Accordingly, Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any determination, rule, notice, or guideline established or issued by the department in implementing and administering the settlement program authorized by this section.",
    "(i) The amendments made to this section by the act adding this subdivision shall apply to any settlements approved on or after January 1, 2024."]
  -- CA:7093.5@RTC7093.5.20235113
  | .ca7093x5 =>
    ["(a) It is the intent of the Legislature that the department, its staff, and the Attorney General pursue settlements as authorized under this section with respect to civil tax matters in dispute that are the subject of protests, appeals, or refund claims, consistent with a reasonable evaluation of the costs and risks associated with litigation of these matters.",
    "(b) (1) Except as provided in paragraph (2), no recommendation of settlement shall be submitted to the director for approval unless and until that recommendation has been submitted by the chief counsel to the Attorney General. Within 30 days of receiving that recommendation, the Attorney General shall review the recommendation and advise the chief counsel in writing of their conclusions as to whether the recommendation is reasonable from an overall perspective. The chief counsel shall, with each recommendation of settlement submitted to the director, also submit the Attorney General’s written conclusions obtained pursuant to this paragraph.",
    "(2) (A) A settlement of any civil tax matter in dispute involving a reduction of tax or penalties in settlement, the total of which reduction of tax and penalties in settlement does not exceed eleven thousand five hundred dollars ($11,500), may be approved by the director.",
    "(B) Beginning on July 1, 2029, and each fifth fiscal year thereafter, the department shall adjust the amount specified in subparagraph (A) by increasing that amount by a percentage amount equal to the increase in the California Consumer Price Index, as calculated by the Department of Finance, with the resulting amount rounded to the nearest one hundred dollars ($100). The first adjustment pursuant to this subparagraph shall be a percentage amount equal to the increase in the California Consumer Price Index from January 1, 2024, to January 1, 2029. Subsequent fifth fiscal year adjustments shall cover subsequent five-year periods. The incremental change shall be added to the previously adjusted amount.",
    "(c) Whenever a reduction of tax or penalties or total tax and penalties in settlement in excess of five hundred dollars ($500) is approved pursuant to this section, there shall be placed on file, for at least one year, in the office of the director a public record with respect to that settlement. The public record shall include all of the following information:",
    "(1) The name or names of the taxpayers who are parties to the settlement.",
    "(2) The total amount in dispute.",
    "(3) The amount agreed to pursuant to the settlement.",
    "(4) A summary of the reasons why the settlement is in the best interests of the State of California.",
    "(5) (A) For any settlement approved by the director, except those settlements approved pursuant to paragraph (2) of subdivision (b), the Attorney General’s conclusion as to whether the recommendation of settlement was reasonable from an overall perspective.",
    "(B) The public record shall not include any information that relates to any trade secret, patent, process, style of work, apparatus, business secret, or organizational structure that, if disclosed, would adversely affect the taxpayer or the national defense.",
    "(d) The director shall not participate in the settlement of tax matters pursuant to this section, except as provided in subdivision (e).",
    "(e) (1) Any recommendation for settlement shall be approved or disapproved by the director, within 45 days of the submission of that recommendation to the director. Any recommendation for settlement that is not either approved or disapproved by the director within 45 days of the submission of that recommendation shall be deemed approved.",
    "(2) Where the director disapproves a recommendation for settlement, at the discretion of the director and chief counsel, the matter shall be remanded to staff for further negotiation, and may be resubmitted to the director, in the same manner and subject to the same requirements as the initial submission.",
    "(f) All settlements entered into pursuant to this section shall be final and nonappealable, except upon a showing of fraud or misrepresentation with respect to a material fact.",
    "(g) Except as provided in subdivision (c), any settlement considered or entered into pursuant to this section shall constitute confidential tax information for purposes of Section 7056.",
    "(h) The Legislature finds that it is essential for fiscal purposes that the settlement program authorized by this section be expeditiously implemented. Accordingly, Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any determination, rule, notice, or guideline established or issued by the department in implementing and administering the settlement program authorized by this section.",
    "(i) The amendments made to this section by the act adding this subdivision shall apply to any settlements approved on or after January 1, 2024."]
  -- CA:9271@RTC9271.20235115
  | .ca9271 =>
    ["(a) It is the intent of the Legislature that the department, its staff, and the Attorney General pursue settlements as authorized under this section with respect to civil tax matters in dispute that are the subject of protests, appeals, or refund claims, consistent with a reasonable evaluation of the costs and risks associated with litigation of these matters.",
    "(b) (1) Except as provided in paragraph (2), no recommendation of settlement shall be submitted to the director for approval unless and until that recommendation has been submitted by the chief counsel to the Attorney General. Within 30 days of receiving that recommendation, the Attorney General shall review the recommendation and advise the chief counsel, in writing, of their conclusions as to whether the recommendation is reasonable from an overall perspective. The chief counsel shall, with each recommendation of settlement submitted to the director, also submit the Attorney General’s written conclusions obtained pursuant to this paragraph.",
    "(2) (A) A settlement of any civil tax matter in dispute involving a reduction of tax or penalties in settlement, the total of which reduction of tax and penalties in settlement does not exceed eleven thousand five hundred dollars ($11,500), may be approved by the director.",
    "(B) Beginning on July 1, 2029, and each fifth fiscal year thereafter, the department shall adjust the amount specified in subparagraph (A) by increasing that amount by a percentage amount equal to the increase in the California Consumer Price Index, as calculated by the Department of Finance, with the resulting amount rounded to the nearest one hundred dollars ($100). The first adjustment pursuant to this subparagraph shall be a percentage amount equal to the increase in the California Consumer Price Index from January 1, 2024, to January 1, 2029. Subsequent fifth fiscal year adjustments shall cover subsequent five-year periods. The incremental change shall be added to the previously adjusted amount.",
    "(c) Whenever a reduction of tax, or penalties, or total tax and penalties in settlement in excess of five hundred dollars ($500) is approved pursuant to this section, there shall be placed on file, for at least one year, in the office of the director a public record with respect to that settlement. The public record shall include all of the following information:",
    "(1) The name or names of the taxpayers who are parties to the settlement.",
    "(2) The total amount in dispute.",
    "(3) The amount agreed to pursuant to the settlement.",
    "(4) A summary of the reasons why the settlement is in the best interests of the State of California.",
    "(5) (A) For any settlement approved by the director, except those settlements approved pursuant to paragraph (2) of subdivision (b), the Attorney General’s conclusion as to whether the recommendation of settlement was reasonable from an overall perspective.",
    "(B) The public record shall not include any information that relates to any trade secret, patent, process, style of work, apparatus, business secret, or organizational structure that, if disclosed, would adversely affect the taxpayer or the national defense.",
    "(d) The director shall not participate in the settlement of tax matters pursuant to this section, except as provided in subdivision (e).",
    "(e) (1) Any recommendation for settlement shall be approved or disapproved by the director within 45 days of the submission of that recommendation to the director. Any recommendation for settlement that is not either approved or disapproved by the director within 45 days of the submission of that recommendation shall be deemed approved.",
    "(2) Where the director disapproves a recommendation for settlement, at the discretion of the director and chief counsel, the matter shall be remanded to staff for further negotiation, and may be resubmitted to the director, in the same manner and subject to the same requirements as the initial submission.",
    "(f) All settlements entered into pursuant to this section shall be final and nonappealable, except upon a showing of fraud or misrepresentation with respect to a material fact.",
    "(g) Except as provided in subdivision (c), any settlement considered or entered into pursuant to this section shall constitute confidential tax information for purposes of Section 9255.",
    "(h) The Legislature finds that it is essential for fiscal purposes that the settlement program authorized by this section be expeditiously implemented. Accordingly, Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any determination, rule, notice, or guideline established or issued by the department in implementing and administering the settlement program authorized by this section.",
    "(i) The amendments made to this section by the act adding this subdivision shall apply to any settlements approved on or after January 1, 2024."]
  -- CA:19442@RTC19442.20073091
  | .ca19442 =>
    ["(a) It is the intent of the Legislature that the Franchise Tax Board, its staff, and the Attorney General pursue settlements as authorized under this section with respect to civil tax matters in dispute that are the subject of protests, appeals, or refund claims, consistent with a reasonable evaluation of the costs and risks associated with litigation of these matters.",
    "(b) (1) Except as provided in paragraph (3) and subject to paragraph (2), the executive officer or chief counsel, if authorized by the executive officer, of the Franchise Tax Board may recommend to the Franchise Tax Board, itself, a settlement of any civil tax matter in dispute.",
    "(2) No recommendation of settlement shall be submitted to the Franchise Tax Board, itself, unless and until that recommendation has been submitted by the executive officer or chief counsel to the Attorney General. Within 30 days of receiving that recommendation, the Attorney General shall review the recommendation and advise in writing the executive officer or chief counsel of the Franchise Tax Board of his or her conclusions as to whether the recommendation is reasonable from an overall perspective. The executive officer or chief counsel shall, with each recommendation of settlement submitted to the Franchise Tax Board, itself, also submit the Attorney General’s written conclusions obtained pursuant to this paragraph.",
    "(3) (A) A settlement of any civil tax matter in dispute involving a reduction of tax or penalties in settlement, the total of which reduction of tax and penalties in settlement does not exceed seven thousand five hundred dollars ($7,500), may be approved by the executive officer and chief counsel, jointly. The executive officer shall notify the Franchise Tax Board, itself, of any settlement approved pursuant to this paragraph.",
    "(B) On January 1 of each calendar year beginning on or after January 1, 2004, the Franchise Tax Board shall increase the amount specified in subparagraph (A) to the amount computed under this subparagraph. That adjustment shall be made as follows:",
    "(i) The Department of Industrial Relations shall transmit annually to the Franchise Tax Board the percentage change in the California Consumer Price Index, as modified for rental equivalent homeownership for all items, from June of the prior calendar year to June of the current calendar year, no later than August 1 of the current calendar year.",
    "(ii) The Franchise Tax Board shall then:",
    "(I) Compute the percentage change in the California Consumer Price Index from the later of June 2003 or June of the calendar year prior to the last increase in the amount specified in subparagraph (A).",
    "(II) Compute the inflation adjustment factor by adding 100 percent to the percentage change so computed, and converting the resulting percentage to the decimal equivalent.",
    "(III) Multiply the amount specified in subparagraph (A) for the immediately preceding calendar year, as adjusted under this paragraph, by the inflation adjustment factor determined in subclause (II), and round off the resulting product to the nearest one hundred dollars ($100).",
    "(c) Whenever a reduction of tax or penalties or total tax and penalties in settlement in excess of five hundred dollars ($500) is approved pursuant to this section, there shall be placed on file in the office of the executive officer of the Franchise Tax Board a public record with respect to that settlement. The public record shall include all of the following information:",
    "(1) The name or names of the taxpayers who are parties to the settlement.",
    "(2) The total amount in dispute.",
    "(3) The amount agreed to pursuant to the settlement.",
    "(4) A summary of the reasons why the settlement is in the best interests of the State of California.",
    "(5) For any settlement approved by the Franchise Tax Board, itself, the Attorney General’s conclusion as to whether the recommendation of settlement was reasonable from an overall perspective.",
    "The public record shall not include any information that relates to any trade secret, patent, process, style of work, apparatus, business secret, or organizational structure, that if disclosed, would adversely affect the taxpayer or the national defense.",
    "(d) The members of the Franchise Tax Board shall not participate in the settlement of tax matters pursuant to this section, except as provided in subdivision (e).",
    "(e) (1) Any recommendation for settlement shall be approved or disapproved by the Franchise Tax Board, itself, within 45 days of the submission of that recommendation. Any recommendation for settlement that is not either approved or disapproved by the Franchise Tax Board, itself, within 45 days of the submission of that recommendation shall be deemed approved. Upon approval of a recommendation for settlement, the matter shall be referred back to the executive officer or chief counsel in accordance with the decision of the Franchise Tax Board.",
    "(2) Disapproval of a recommendation for settlement shall be made only by a majority vote of the Franchise Tax Board. Where the Franchise Tax Board disapproves a recommendation for settlement, the matter shall be remanded to Franchise Tax Board staff for further negotiation, and may be resubmitted to the Franchise Tax Board, in the same manner and subject to the same requirements as the initial submission, at the discretion of the executive officer or chief counsel.",
    "(f) (1) All settlements entered into pursuant to this section shall be final and nonappealable, except upon a showing of fraud or misrepresentation with respect to a material fact.",
    "(2) A settlement may include matters that may otherwise be included in an agreement under Section 19441.",
    "(3) Settlements pursuant to this section do not preclude assessments or refunds under Section 19059, 19060, or 19311 (relating to application of federal adjustments).",
    "(g) (1) Any proceedings undertaken by the Franchise Tax Board itself pursuant to a settlement as described in this section shall be conducted in a closed session or sessions.",
    "(2) Except as provided in subdivision (c), any settlement entered into pursuant to this section shall constitute confidential tax information for purposes of Article 2 (commencing with Section 19542) of Chapter 7.",
    "(3) Notwithstanding any other provision of law, no evidence of an offer of settlement made during settlement negotiations is admissible in any adjudicative proceeding or civil action, including, without limitation, any appeal to the board, whether as affirmative evidence, by way of impeachment, or for any other purpose, and no evidence of conduct or statements related to the settlement negotiations is admissible to prove liability for any tax, penalty, fee, or interest, except to the extent provided for in Section 1152 of the Evidence Code.",
    "(4) A settlement approved by the Franchise Tax Board, itself, shall be final and conclusive, to the same extent as an agreement under Section 19441 approved by the Franchise Tax Board, itself.",
    "(h) This section shall apply only to civil tax matters in dispute existing on or after the effective date of the act adding this subdivision.",
    "(i) The Legislature finds that it is essential for fiscal purposes that the settlement program authorized by this section be expeditiously implemented. Accordingly, Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any determination, rule, notice, or guideline established or issued by the Franchise Tax Board in implementing and administering the settlement program authorized by this section.",
    "(j) The amendments made to this section by Section 1 of Chapter 258 of the Statutes of 2002 shall apply to any settlements approved on or after January 1, 2003.",
    "(k) The amendments made to this section by the act adding this subdivision shall apply to any settlement negotiations entered into on or after the date of enactment, without regard to a taxable year."]
  -- CA:19441@RTC19441.199472638
  | .ca19441 =>
    ["(a) The Franchise Tax Board or any person authorized in writing by the Franchise Tax Board is authorized to enter into an agreement in writing with any person (or the person or estate for whom that person acts) in respect of any tax, interest, penalty, or addition to tax levied under Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part for any taxable period.",
    "(b) If the agreement is approved by the Franchise Tax Board, itself, within the time as may be stated in the agreement, or later agreed to, the agreement shall be final and conclusive, and except upon a showing of fraud or malfeasance, or misrepresentation of a material fact:",
    "(1) The case shall not be reopened as to the matters agreed upon or the agreement modified, by any officer, employee, or agent of the state, and",
    "(2) In any suit, action, or proceeding, the agreement, or any determination, assessment, collection, payment, abatement, refund, or credit made in accordance therewith, shall not be annulled, modified, set aside, or disregarded."]
  -- CA:19443@RTC19443.20101453
  | .ca19443 =>
    ["(a) (1) The Executive Officer and Chief Counsel of the Franchise Tax Board, jointly, or their delegates, may compromise any final tax liability in which the reduction of tax is seven thousand five hundred dollars ($7,500) or less.",
    "(2) Except as provided in paragraph (3), the Franchise Tax Board, upon recommendation by its executive officer and chief counsel, jointly, may compromise a final tax liability involving a reduction in tax in excess of seven thousand five hundred dollars ($7,500). Any recommendation for approval of an offer in compromise that is not either approved or disapproved by the Franchise Tax Board, itself, within 45 days of the submission of the recommendation shall be deemed approved.",
    "(3) The Franchise Tax Board, itself, may by resolution delegate to the executive officer and the chief counsel, jointly, the authority to compromise a final tax liability in which the reduction of tax is in excess of seven thousand five hundred dollars ($7,500) but less than ten thousand dollars ($10,000).",
    "(b) For purposes of this section, “a final tax liability” means any final tax liability arising under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) or related interest, additions to tax, penalties, or other amounts assessed under this part.",
    "(c) For an amount to be compromised under this section, the following conditions shall exist:",
    "(1) The taxpayer shall establish that the:",
    "(A) Amount offered in payment is the most that can be expected to be paid or collected from the taxpayer’s present assets or income, and",
    "(B) Taxpayer does not have reasonable prospects of acquiring increased income or assets that would enable the taxpayer to satisfy a greater amount of the liability than the amount offered, within a reasonable period of time.",
    "(2) The Franchise Tax Board shall have determined that acceptance of the compromise is in the best interest of the state.",
    "(d) A determination by the Franchise Tax Board that it would not be in the best interest of the state to accept an offer in compromise in satisfaction of a final tax liability shall not be subject to administrative appeal or judicial review.",
    "(e) When an offer in compromise is either accepted or rejected, or the terms and conditions of a compromise agreement are fulfilled, the Franchise Tax Board shall notify the taxpayer in writing.",
    "(f) In the case of a joint and several liability, the acceptance of an offer in compromise from one liable spouse shall not relieve the other spouse from paying the entire liability. However, the amount of the liability shall be reduced by the amount of the accepted offer.",
    "(g) Whenever a compromise of tax or penalties or total tax and penalties in excess of five hundred dollars ($500) is approved, there shall be placed on file for at least one year in the office of the Executive Officer of the Franchise Tax Board a public record with respect to that compromise. The public record shall include all of the following information:",
    "(1) The name of the taxpayer.",
    "(2) The amount of unpaid tax, and related penalties, additions to tax, interest, or other amounts involved.",
    "(3) The amount offered.",
    "(4) A summary of the reason why the compromise is in the best interest of the state.",
    "The public record shall not include any information that relates to any trade secret, patent, process, style of work, apparatus, business secret, or organizational structure, that if disclosed, would adversely affect the taxpayer or the national defense. No list shall be prepared and no releases distributed by the Franchise Tax Board in connection with these statements.",
    "(h) Any compromise made under this section may be rescinded, all compromised liabilities may be reestablished (without regard to any statute of limitations that otherwise may be applicable), and no portion of the amount offered in compromise refunded, if either of the following occurs:",
    "(1) The Franchise Tax Board determines that any person did any of the following acts regarding the making of the offer:",
    "(A) Concealed from the Franchise Tax Board any property belonging to the estate of any taxpayer or other person liable for the tax.",
    "(B) Received, withheld, destroyed, mutilated, or falsified any book, document, or record or made any false statement, relating to the estate or financial condition of the taxpayer or other person liable for the tax.",
    "(2) The taxpayer fails to either:",
    "(A) Comply with any of the terms and conditions relative to the offer.",
    "(B) File subsequent required returns and pay subsequent final tax liabilities within 20 days after the Franchise Tax Board issues notice and demand to the person stating that the continued failure to file or pay the tax may result in rescission of the compromise.",
    "(i) Notwithstanding any other provision of this section, if the Franchise Tax Board determines that any portion of an application for an offer in compromise or installment agreement submitted under this section or Section 19008 meets the requirements of clause (i) or (ii) of Section 6702(b)(2)(A) of the Internal Revenue Code, as modified by Section 19179, then the Franchise Tax Board may treat that portion as if it were never submitted and that portion shall not be subject to any further administrative or judicial review.",
    "(j) This section shall become operative on the effective date of Chapter 931 of the Statutes of 1999 without regard to the taxable year at issue."]
  -- CA:30459.15@RTC30459.15.202247435
  | .ca30459x15v202247435 =>
    ["(a) Beginning on January 1, 2007, the director of the department, or their delegates, may compromise any final tax liability.",
    "(b) For purposes of this section, “a final tax liability” means any final tax liability arising under Part 13 (commencing with Section 30001), or related interest, additions to tax, penalties, or other amounts assessed under this part.",
    "(c) Offers in compromise shall be considered only for liabilities that were generated by the following:",
    "(1) A business that has been discontinued or transferred, where the taxpayer making the offer no longer has a controlling interest or association with the transferred business or has a controlling interest or association with a similar type of business as the transferred or discontinued business.",
    "(2) A taxpayer that has purchased untaxed cigarettes or tobacco products from out-of-state vendors for the taxpayer’s own use or consumption.",
    "(3) Notwithstanding paragraph (1) or (2), a qualified final tax liability may be compromised regardless of whether the business has been discontinued or transferred or whether the taxpayer has a controlling interest or association with a similar type of business as the transferred or discontinued business. All other provisions of this section that apply to a final tax liability shall also apply to a qualified final tax liability, and a compromise shall not be made under this subdivision unless all other requirements of this section are met. For purposes of this subdivision, a “qualified final tax liability” means either of the following:",
    "(A) That part of a final tax liability, including related interest, additions to tax, penalties, or other amounts assessed under this part, arising from a transaction or transactions in which the department finds no evidence that the taxpayer collected cigarette or tobacco products tax reimbursement from the purchaser or other person and which was determined against the taxpayer under Article 2 (commencing with Section 30201), Article 3 (commencing with Section 30221), or Article 5 (commencing with Section 30261) of Chapter 4.",
    "(B) That part of a final tax liability for cigarette or tobacco products tax, including related interest, additions to tax, penalties, or other amounts assessed under this part, determined under Article 2 (commencing with Section 30201), Article 3 (commencing with Section 30221), and Article 5 (commencing with Section 30261) of Chapter 4 against a taxpayer who is a consumer that is not required to hold a license under Article 1 (commencing with Section 30140) of Chapter 3.",
    "(4) A qualified final tax liability may not be compromised with any of the following:",
    "(A) A taxpayer who previously received a compromise under paragraph (3) for a liability, or a part thereof, arising from a transaction or transactions that are substantially similar to the transaction or transactions attributable to the liability for which the taxpayer is making the offer.",
    "(B) A business that was transferred by a taxpayer who previously received a compromise under paragraph (3) and who has a controlling interest or association with the transferred business, when the liability for which the offer is made is attributable to a transaction or transactions substantially similar to the transaction or transactions for which the taxpayer’s liability was previously compromised.",
    "(C) A business in which a taxpayer who previously received a compromise under paragraph (3) has a controlling interest or association with a similar type of business for which the taxpayer received the compromise, when the liability of the business making the offer arose from a transaction or transactions substantially similar to the transaction or transactions for which the taxpayer’s liability was previously compromised.",
    "(d) The department may, in its discretion, enter into a written agreement that permits the taxpayer to pay the compromise in installments for a period not exceeding one year. The agreement may provide that such installments shall be paid by electronic funds transfers or any other means to facilitate the payment of each installment.",
    "(e) A taxpayer that has received a compromise under paragraph (3) of subdivision (c) may be required to enter into any collateral agreement that is deemed necessary for the protection of the interests of the state. A collateral agreement may include a provision that allows the department to reestablish the liability, or any portion thereof, if the taxpayer has sufficient annual income during the succeeding five-year period. The department shall establish criteria for determining “sufficient annual income” for purposes of this subdivision.",
    "(f) A taxpayer that has received a compromise under paragraph (3) of subdivision (c) shall file and pay by the due date all subsequently required cigarette and tobacco products tax reports or returns for a five-year period from the date the liability is compromised, or until the taxpayer is no longer required to file cigarette and tobacco products tax reports or returns, whichever period is earlier.",
    "(g) Offers in compromise shall not be considered under the following conditions:",
    "(1) The taxpayer has been convicted of felony tax evasion under this part during the liability period.",
    "(2) The taxpayer has filed a statement under paragraph (3) of subdivision (h) and continues to purchase untaxed cigarettes or tobacco products from out-of-state vendors for the taxpayer’s own use or consumption.",
    "(h) For amounts to be compromised under this section, the following conditions shall exist:",
    "(1) The taxpayer shall establish that:",
    "(A) The amount offered in payment is the most that can be expected to be paid or collected from the taxpayer’s present assets or income.",
    "(B) The taxpayer does not have reasonable prospects of acquiring increased income or assets that would enable the taxpayer to satisfy a greater amount of the liability than the amount offered, within a reasonable period of time.",
    "(2) The department shall have determined that acceptance of the compromise is in the best interest of the state.",
    "(3) For liabilities generated in the manner described in paragraph (2) of subdivision (c), the taxpayer shall file with the department a statement, under penalty of perjury, that the taxpayer will no longer purchase untaxed cigarettes or tobacco products from out-of-state vendors for the taxpayer’s own use or consumption.",
    "(i) A determination by the department that it would not be in the best interest of the state to accept an offer in compromise in satisfaction of a final tax liability shall not be subject to administrative appeal or judicial review.",
    "(j) (1) Offers for liabilities with a fraud or evasion penalty shall require a minimum offer of the unpaid tax and fraud or evasion penalty.",
    "(2) The minimum offer may be waived if it can be shown that the taxpayer making the offer was not the person responsible for perpetrating the fraud or evasion. This authorization to waive only applies to partnership accounts where the intent to commit fraud or evasion can be clearly attributed to a partner of the taxpayer.",
    "(k) When an offer in compromise is either accepted or rejected, or the terms and conditions of a compromise agreement are fulfilled, the department shall notify the taxpayer in writing. In the event an offer is rejected, the amount posted will either be applied to the liability or refunded, at the discretion of the taxpayer.",
    "(l) When more than one taxpayer is liable for the debt, such as with spouses or partnerships or other business combinations, including, but not limited to, taxpayers who are liable through dual determination or successor’s liability, the acceptance of an offer in compromise from one liable taxpayer shall reduce the amount of the liability of the other taxpayers by the amount of the accepted offer.",
    "(m) Whenever a compromise of tax or penalties or total tax and penalties in excess of five hundred dollars ($500) is approved, there shall be placed on file for at least one year in the office of the director of the department a public record with respect to that compromise. The public record shall include all of the following information:",
    "(1) The name of the taxpayer.",
    "(2) The amount of unpaid tax and related penalties, additions to tax, interest, or other amounts involved.",
    "(3) The amount offered.",
    "(4) A summary of the reason why the compromise is in the best interest of the state.",
    "The public record shall not include any information that relates to any trade secrets, patent, process, style of work, apparatus, business secret, or organizational structure, that if disclosed, would adversely affect the taxpayer or violate the confidentiality provisions of Section 30455. A list shall not be prepared and releases shall not be distributed by the department in connection with these statements.",
    "(n) A compromise made under this section may be rescinded, all compromised liabilities may be reestablished, without regard to any statute of limitations that otherwise may be applicable, and no portion of the amount offered in compromise refunded, if either of the following occurs:",
    "(1) The department determines that a person did any of the following acts regarding the making of the offer:",
    "(A) Concealed from the department property belonging to the estate of a taxpayer or other person liable for the tax.",
    "(B) Received, withheld, destroyed, mutilated, or falsified a book, document, or record, or made a false statement, relating to the estate or financial condition of the taxpayer or other person liable for the tax.",
    "(2) The taxpayer fails to comply with any of the terms and conditions relative to the offer.",
    "(o) A person who, in connection with an offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined not more than fifty thousand dollars ($50,000) or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:",
    "(1) Conceals from an officer or employee of this state property belonging to the estate of a taxpayer or other person liable in respect of the tax.",
    "(2) Receives, withholds, destroys, mutilates, or falsifies a book, document, or record, or makes a false statement, relating to the estate or financial condition of the taxpayer or other person liable in respect of the tax.",
    "(p) For purposes of this section, “person” means the taxpayer, a member of the taxpayer’s family, a corporation, agent, fiduciary, or representative of, or another individual or entity acting on behalf of, the taxpayer, or another corporation or entity owned or controlled by the taxpayer, directly or indirectly, or that owns or controls the taxpayer, directly or indirectly.",
    "(q) This section shall remain in effect only until January 1, 2028, and as of that date is repealed."]
  -- CA:30459.15@RTC30459.15.202247436
  | .ca30459x15v202247436 =>
    ["(a) The director of the department, or their delegates, may compromise any final tax liability.",
    "(b) For purposes of this section, “a final tax liability” means any final tax liability arising under Part 13 (commencing with Section 30001), or related interest, additions to tax, penalties, or other amounts assessed under this part.",
    "(c) Offers in compromise shall be considered only for liabilities that were generated by the following:",
    "(1) A business that has been discontinued or transferred, where the taxpayer making the offer no longer has a controlling interest or association with the transferred business or has a controlling interest or association with a similar type of business as the transferred or discontinued business.",
    "(2) A taxpayer that has purchased untaxed cigarettes or tobacco products from out-of-state vendors for the taxpayer’s own use or consumption.",
    "(d) Offers in compromise shall not be considered under the following conditions:",
    "(1) The taxpayer has been convicted of felony tax evasion under this part during the liability period.",
    "(2) The taxpayer has filed a statement under paragraph (3) of subdivision (e) and continues to purchase untaxed cigarettes or tobacco products from out-of-state vendors for the taxpayer’s own use or consumption.",
    "(e) For amounts to be compromised under this section, the following conditions shall exist:",
    "(1) The taxpayer shall establish that:",
    "(A) The amount offered in payment is the most that can be expected to be paid or collected from the taxpayer’s present assets or income.",
    "(B) The taxpayer does not have reasonable prospects of acquiring increased income or assets that would enable the taxpayer to satisfy a greater amount of the liability than the amount offered, within a reasonable period of time.",
    "(2) The department shall have determined that acceptance of the compromise is in the best interest of the state.",
    "(3) For liabilities generated in the manner described in paragraph (2) of subdivision (c), the taxpayer shall file with the department a statement, under penalty of perjury, that the taxpayer will no longer purchase untaxed cigarettes or tobacco products from out-of-state vendors for the taxpayer’s own use or consumption.",
    "(f) A determination by the department that it would not be in the best interest of the state to accept an offer in compromise in satisfaction of a final tax liability shall not be subject to administrative appeal or judicial review.",
    "(g) (1) Offers for liabilities with a fraud or evasion penalty shall require a minimum offer of the unpaid tax and fraud or evasion penalty.",
    "(2) The minimum offer may be waived if it can be shown that the taxpayer making the offer was not the person responsible for perpetrating the fraud or evasion. This authorization to waive only applies to partnership accounts where the intent to commit fraud or evasion can be clearly attributed to a partner of the taxpayer.",
    "(h) When an offer in compromise is either accepted or rejected, or the terms and conditions of a compromise agreement are fulfilled, the department shall notify the taxpayer in writing. In the event an offer is rejected, the amount posted will either be applied to the liability or refunded, at the discretion of the taxpayer.",
    "(i) When more than one taxpayer is liable for the debt, such as with spouses or partnerships or other business combinations, including, but not limited to, taxpayers who are liable through dual determination or successor’s liability, the acceptance of an offer in compromise from one liable taxpayer shall reduce the amount of the liability of the other taxpayers by the amount of the accepted offer.",
    "(j) Whenever a compromise of tax or penalties or total tax and penalties in excess of five hundred dollars ($500) is approved, there shall be placed on file for at least one year in the office of the director of the department a public record with respect to that compromise. The public record shall include all of the following information:",
    "(1) The name of the taxpayer.",
    "(2) The amount of unpaid tax and related penalties, additions to tax, interest, or other amounts involved.",
    "(3) The amount offered.",
    "(4) A summary of the reason why the compromise is in the best interest of the state.",
    "The public record shall not include any information that relates to any trade secrets, patent, process, style of work, apparatus, business secret, or organizational structure, that if disclosed, would adversely affect the taxpayer or violate the confidentiality provisions of Section 30455. A list shall not be prepared and releases shall not be distributed by the department in connection with these statements.",
    "(k) A compromise made under this section may be rescinded, all compromised liabilities may be reestablished, without regard to any statute of limitations that otherwise may be applicable, and no portion of the amount offered in compromise refunded, if either of the following occurs:",
    "(1) The department determines that a person did any of the following acts regarding the making of the offer:",
    "(A) Concealed from the department property belonging to the estate of a taxpayer or other person liable for the tax.",
    "(B) Received, withheld, destroyed, mutilated, or falsified a book, document, or record, or made a false statement, relating to the estate or financial condition of the taxpayer or other person liable for the tax.",
    "(2) The taxpayer fails to comply with any of the terms and conditions relative to the offer.",
    "(l) A person who, in connection with an offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined not more than fifty thousand dollars ($50,000) or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:",
    "(1) Conceals from an officer or employee of this state property belonging to the estate of a taxpayer or other person liable in respect of the tax.",
    "(2) Receives, withholds, destroys, mutilates, or falsifies a book, document, or record, or makes a false statement, relating to the estate or financial condition of the taxpayer or other person liable in respect of the tax.",
    "(m) For purposes of this section, “person” means the taxpayer, a member of the taxpayer’s family, a corporation, agent, fiduciary, or representative of, or another individual or entity acting on behalf of, the taxpayer, or another corporation or entity owned or controlled by the taxpayer, directly or indirectly, or that owns or controls the taxpayer, directly or indirectly.",
    "(n) This section shall become operative on January 1, 2028."]
  -- CA:32471.5@RTC32471.5.202247438
  | .ca32471x5v202247438 =>
    ["(a) The executive director and chief counsel of the board, or their delegates, may compromise any final tax liability pursuant to this section.",
    "(b) For purposes of this section, the following definitions apply:",
    "(1) “Board” means the State Board of Equalization or its delegates.",
    "(2) “Delegates” includes the California Department of Tax and Fee Administration.",
    "(3) “A final tax liability” means any final tax liability arising under Part 14 (commencing with Section 32001), or related interest, additions to tax, penalties, or other amounts assessed under this part.",
    "(c) (1) Offers in compromise shall be considered only for liabilities that were generated by a business that has been discontinued or transferred, where the taxpayer making the offer no longer has a controlling interest or association with the transferred business or has a controlling interest or association with a similar type of business as the transferred or discontinued business.",
    "(2) Notwithstanding paragraph (1), a qualified final tax liability may be compromised regardless of whether the business has been discontinued or transferred or whether the taxpayer has a controlling interest or association with a similar type of business as the transferred or discontinued business. All other provisions of this section that apply to a final tax liability shall also apply to a qualified final tax liability, and a compromise shall not be made under this subdivision unless all other requirements of this section are met. For purposes of this subdivision, a “qualified final tax liability” means that part of a final tax liability, including related interest, additions to tax, penalties, or other amounts assessed under this part, arising from a transaction or transactions in which the board finds no evidence that the taxpayer collected reimbursement or tax reimbursement from the purchaser or other person and which was determined against the taxpayer under Article 2 (commencing with Section 32271), Article 3 (commencing with Section 32291), or Article 4 (commencing with Section 32301) of Chapter 6.",
    "(3) A qualified final tax liability may not be compromised with any of the following:",
    "(A) A taxpayer who previously received a compromise under paragraph (2) for a liability, or a part thereof, arising from a transaction or transactions that are substantially similar to the transaction or transactions attributable to the liability for which the taxpayer is making the offer.",
    "(B) A business that was transferred by a taxpayer who previously received a compromise under paragraph (2) and who has a controlling interest or association with the transferred business, when the liability for which the offer is made is attributable to a transaction or transactions substantially similar to the transaction or transactions for which the taxpayer’s liability was previously compromised.",
    "(C) A business in which a taxpayer who previously received a compromise under paragraph (2) has a controlling interest or association with a similar type of business for which the taxpayer received the compromise, when the liability of the business making the offer arose from a transaction or transactions substantially similar to the transaction or transactions for which the taxpayer’s liability was previously compromised.",
    "(d) The board may, in its discretion, enter into a written agreement which permits the taxpayer to pay the compromise in installments for a period not exceeding one year. The agreement may provide that such installments shall be paid by electronic funds transfers or any other means to facilitate the payment of each installment.",
    "(e) The members of the State Board of Equalization shall not participate in any offer in compromise matters pursuant to this section.",
    "(f) A taxpayer that has received a compromise under paragraph (2) of subdivision (c) may be required to enter into any collateral agreement that is deemed necessary for the protection of the interests of the state. A collateral agreement may include a provision that allows the board to reestablish the liability, or any portion thereof, if the taxpayer has sufficient annual income during the succeeding five-year period. The board shall establish criteria for determining “sufficient annual income” for purposes of this subdivision.",
    "(g) A taxpayer that has received a compromise under paragraph (2) of subdivision (c) shall file and pay by the due date all subsequently required tax returns and reports for a five-year period from the date the liability is compromised, or until the taxpayer is no longer required to file tax returns and reports, whichever period is earlier.",
    "(h) Offers in compromise shall not be considered where the taxpayer has been convicted of felony tax evasion under this part during the liability period.",
    "(i) For amounts to be compromised under this section, the following conditions shall exist:",
    "(1) The taxpayer shall establish that:",
    "(A) The amount offered in payment is the most that can be expected to be paid or collected from the taxpayer’s present assets or income.",
    "(B) The taxpayer does not have reasonable prospects of acquiring increased income or assets that would enable the taxpayer to satisfy a greater amount of the liability than the amount offered, within a reasonable period of time.",
    "(2) The board shall have determined that acceptance of the compromise is in the best interest of the state.",
    "(j) A determination by the board that it would not be in the best interest of the state to accept an offer in compromise in satisfaction of a final tax liability shall not be subject to administrative appeal or judicial review.",
    "(k) (1) Offers for liabilities with a fraud or evasion penalty shall require a minimum offer of the unpaid tax and fraud or evasion penalty.",
    "(2) The minimum offer may be waived if it can be shown that the taxpayer making the offer was not the person responsible for perpetrating the fraud or evasion. This authorization to waive only applies to partnership accounts where the intent to commit fraud or evasion can be clearly attributed to a partner of the taxpayer.",
    "(l) When an offer in compromise is either accepted or rejected, or the terms and conditions of a compromise agreement are fulfilled, the board shall notify the taxpayer in writing. In the event an offer is rejected, the amount posted will either be applied to the liability or refunded, at the discretion of the taxpayer.",
    "(m) When more than one taxpayer is liable for the debt, such as with spouses or partnerships or other business combinations, including, but not limited to, taxpayers who are liable through dual determination or successor’s liability, the acceptance of an offer in compromise from one liable taxpayer shall reduce the amount of the liability of the other taxpayers by the amount of the accepted offer.",
    "(n) Whenever a compromise of tax or penalties or total tax and penalties in excess of five hundred dollars ($500) is approved, there shall be placed on file for at least one year in the office of the board a public record with respect to that compromise. The public record shall include all of the following information:",
    "(1) The name of the taxpayer.",
    "(2) The amount of unpaid tax and related penalties, additions to tax, interest, or other amounts involved.",
    "(3) The amount offered.",
    "(4) A summary of the reason why the compromise is in the best interest of the state.",
    "The public record shall not include any information that relates to any trade secrets, patent, process, style of work, apparatus, business secret, or organizational structure, that if disclosed, would adversely affect the taxpayer or violate the confidentiality provisions of Section 32455. A list shall not be prepared and releases shall not be distributed by the board in connection with these statements.",
    "(o) A compromise made under this section may be rescinded, all compromised liabilities may be reestablished, without regard to any statute of limitations that otherwise may be applicable, and no portion of the amount offered in compromise refunded, if either of the following occurs:",
    "(1) The board determines that a person did any of the following acts regarding the making of the offer:",
    "(A) Concealed from the board property belonging to the estate of a taxpayer or other person liable for the tax.",
    "(B) Received, withheld, destroyed, mutilated, or falsified a book, document, or record or made a false statement, relating to the estate or financial condition of the taxpayer or other person liable for the tax.",
    "(2) The taxpayer fails to comply with any of the terms and conditions relative to the offer.",
    "(p) A person who, in connection with an offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined not more than fifty thousand dollars ($50,000) or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:",
    "(1) Conceals from an officer or employee of this state property belonging to the estate of a taxpayer or other person liable in respect of the tax.",
    "(2) Receives, withholds, destroys, mutilates, or falsifies a book, document, or record, or makes a false statement, relating to the estate or financial condition of the taxpayer or other person liable in respect of the tax.",
    "(q) For purposes of this section, “person” means the taxpayer, a member of the taxpayer’s family, a corporation, agent, fiduciary, or representative of, or another individual or entity acting on behalf of, the taxpayer, or another corporation or entity owned or controlled by the taxpayer, directly or indirectly, or that owns or controls the taxpayer, directly or indirectly.",
    "(r) This section shall remain in effect only until January 1, 2028, and as of that date is repealed."]
  -- CA:32471.5@RTC32471.5.202247439
  | .ca32471x5v202247439 =>
    ["(a) The executive director and chief counsel of the board, or their delegates, may compromise any final tax liability pursuant to this section.",
    "(b) For purposes of this section, the following definitions apply:",
    "(1) “Board” means the State Board of Equalization or its delegates.",
    "(2) “Delegates” includes the California Department of Tax and Fee Administration.",
    "(3) “A final tax liability” means any final tax liability arising under Part 14 (commencing with Section 32001), or related interest, additions to tax, penalties, or other amounts assessed under this part.",
    "(c) Offers in compromise shall be considered only for liabilities that were generated by a business that has been discontinued or transferred, where the taxpayer making the offer no longer has a controlling interest or association with the transferred business or has a controlling interest or association with a similar type of business as the transferred or discontinued business.",
    "(d) Offers in compromise shall not be considered where the taxpayer has been convicted of felony tax evasion under this part during the liability period.",
    "(e) For amounts to be compromised under this section, the following conditions shall exist:",
    "(1) The taxpayer shall establish that:",
    "(A) The amount offered in payment is the most that can be expected to be paid or collected from the taxpayer’s present assets or income.",
    "(B) The taxpayer does not have reasonable prospects of acquiring increased income or assets that would enable the taxpayer to satisfy a greater amount of the liability than the amount offered, within a reasonable period of time.",
    "(2) The board shall have determined that acceptance of the compromise is in the best interest of the state.",
    "(f) A determination by the board that it would not be in the best interest of the state to accept an offer in compromise in satisfaction of a final tax liability shall not be subject to administrative appeal or judicial review.",
    "(g) (1) Offers for liabilities with a fraud or evasion penalty shall require a minimum offer of the unpaid tax and fraud or evasion penalty.",
    "(2) The minimum offer may be waived if it can be shown that the taxpayer making the offer was not the person responsible for perpetrating the fraud or evasion. This authorization to waive only applies to partnership accounts where the intent to commit fraud or evasion can be clearly attributed to a partner of the taxpayer.",
    "(h) When an offer in compromise is either accepted or rejected, or the terms and conditions of a compromise agreement are fulfilled, the board shall notify the taxpayer in writing. In the event an offer is rejected, the amount posted will either be applied to the liability or refunded, at the discretion of the taxpayer.",
    "(i) When more than one taxpayer is liable for the debt, such as with spouses or partnerships or other business combinations, including, but not limited to, taxpayers who are liable through dual determination or successor’s liability, the acceptance of an offer in compromise from one liable taxpayer shall reduce the amount of the liability of the other taxpayers by the amount of the accepted offer.",
    "(j) Whenever a compromise of tax or penalties or total tax and penalties in excess of five hundred dollars ($500) is approved, there shall be placed on file for at least one year in the office of the board a public record with respect to that compromise. The public record shall include all of the following information:",
    "(1) The name of the taxpayer.",
    "(2) The amount of unpaid tax and related penalties, additions to tax, interest, or other amounts involved.",
    "(3) The amount offered.",
    "(4) A summary of the reason why the compromise is in the best interest of the state.",
    "The public record shall not include any information that relates to any trade secrets, patent, process, style of work, apparatus, business secret, or organizational structure, that if disclosed, would adversely affect the taxpayer or violate the confidentiality provisions of Section 32455. A list shall not be prepared and releases shall not be distributed by the board in connection with these statements.",
    "(k) A compromise made under this section may be rescinded, all compromised liabilities may be reestablished, without regard to any statute of limitations that otherwise may be applicable, and no portion of the amount offered in compromise refunded, if either of the following occurs:",
    "(1) The board determines that a person did any of the following acts regarding the making of the offer:",
    "(A) Concealed from the board property belonging to the estate of a taxpayer or other person liable for the tax.",
    "(B) Received, withheld, destroyed, mutilated, or falsified a book, document, or record, or made a false statement, relating to the estate or financial condition of the taxpayer or other person liable for the tax.",
    "(2) The taxpayer fails to comply with any of the terms and conditions relative to the offer.",
    "(l) A person who, in connection with an offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined not more than fifty thousand dollars ($50,000) or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:",
    "(1) Conceals from an officer or employee of this state property belonging to the estate of a taxpayer or other person liable in respect of the tax.",
    "(2) Receives, withholds, destroys, mutilates, or falsifies a book, document, or record, or makes a false statement, relating to the estate or financial condition of the taxpayer or other person liable in respect of the tax.",
    "(m) For purposes of this section, “person” means the taxpayer, a member of the taxpayer’s family, a corporation, agent, fiduciary, or representative of, or another individual or entity acting on behalf of, the taxpayer, or another corporation or entity owned or controlled by the taxpayer, directly or indirectly, or that owns or controls the taxpayer, directly or indirectly.",
    "(n) This section shall become operative on January 1, 2028."]
  -- CA:38800@RTC38800.201115579
  | .ca38800 =>
    ["(a) (1) Beginning on January 1, 2007, the executive director and chief counsel of the board, or their delegates, may compromise any final tax liability where the reduction of tax is seven thousand five hundred dollars ($7,500) or less.",
    "(2) Except as provided in paragraph (3), the board, upon recommendation by its executive director and chief counsel, jointly, may compromise a final tax liability involving a reduction in tax in excess of seven thousand five hundred dollars ($7,500). Any recommendation for approval of an offer in compromise that is not either approved or disapproved within 45 days of the submission of the recommendation shall be deemed approved.",
    "(3) The board, itself, may by resolution delegate to the executive director and the chief counsel, jointly, the authority to compromise a final tax liability in which the reduction of tax is in excess of seven thousand five hundred dollars ($7,500), but less than ten thousand dollars ($10,000).",
    "(b) For purposes of this section, “a final tax liability” means any final tax liability arising under Part 18.5 (commencing with Section 38101), or related interest, additions to tax, penalties, or other amounts assessed under this part.",
    "(c) Offers in compromise shall be considered only for liabilities that were generated from persons who no longer harvest timber, or property owners that no longer harvest their property, except where the taxpayer making the offer has their primary residence located on the property that generated the timber tax liability.",
    "(d) Offers in compromise shall not be considered where the taxpayer has been convicted of felony tax evasion under this part during the liability period.",
    "(e) For amounts to be compromised under this section, the following conditions shall exist:",
    "(1) The taxpayer shall establish that:",
    "(A) The amount offered in payment is the most that can be expected to be paid or collected from the taxpayer’s present assets or income.",
    "(B) The taxpayer does not have reasonable prospects of acquiring increased income or assets that would enable the taxpayer to satisfy a greater amount of the liability than the amount offered, within a reasonable period of time.",
    "(2) The board shall have determined that acceptance of the compromise is in the best interest of the state.",
    "(f) A determination by the board that it would not be in the best interest of the state to accept an offer in compromise in satisfaction of a final tax liability shall not be subject to administrative appeal or judicial review.",
    "(g) (1) Offers for liabilities with a fraud or evasion penalty shall require a minimum offer of the unpaid tax and fraud or evasion penalty.",
    "(2) The minimum offer may be waived if it can be shown that the taxpayer making the offer was not the person responsible for perpetrating the fraud or evasion. This authorization to waive only applies to partnership accounts where the intent to commit fraud or evasion can be clearly attributed to a partner of the taxpayer.",
    "(h) When an offer in compromise is either accepted or rejected, or the terms and conditions of a compromise agreement are fulfilled, the board shall notify the taxpayer in writing. In the event an offer is rejected, the amount posted will either be applied to the liability or refunded, at the discretion of the taxpayer.",
    "(i) When more than one taxpayer is liable for the debt, such as with spouses or partnerships or other business combinations, including, but not limited to, taxpayers who are liable through dual determination or successor’s liability, the acceptance of an offer in compromise from one liable taxpayer shall reduce the amount of the liability of the other taxpayers by the amount of the accepted offer.",
    "(j) Whenever a compromise of tax or penalties or total tax and penalties in excess of five hundred dollars ($500) is approved, there shall be placed on file for at least one year in the office of the executive director of the board a public record with respect to that compromise. The public record shall include all of the following information:",
    "(1) The name of the taxpayer.",
    "(2) The amount of unpaid tax and related penalties, additions to tax, interest, or other amounts involved.",
    "(3) The amount offered.",
    "(4) A summary of the reason why the compromise is in the best interest of the state.",
    "The public record shall not include any information that relates to any trade secrets, patent, process, style of work, apparatus, business secret, or organizational structure, that if disclosed, would adversely affect the taxpayer or violate the confidentiality provisions of Section 38705. No list shall be prepared and no releases distributed by the board in connection with these statements.",
    "(k) Any compromise made under this section may be rescinded, all compromised liabilities may be reestablished, without regard to any statute of limitations that otherwise may be applicable, and no portion of the amount offered in compromise refunded, if either of the following occurs:",
    "(1) The board determines that any person did any of the following acts regarding the making of the offer:",
    "(A) Concealed from the board any property belonging to the estate of any taxpayer or other person liable for the tax.",
    "(B) Received, withheld, destroyed, mutilated, or falsified any book, document, or record or made any false statement, relating to the estate or financial condition of the taxpayer or other person liable for the tax.",
    "(2) The taxpayer fails to comply with any of the terms and conditions relative to the offer.",
    "(l) Any person who, in connection with any offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined not more than fifty thousand dollars ($50,000) or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:",
    "(1) Conceals from any officer or employee of this state any property belonging to the estate of a taxpayer or other person liable in respect of the tax.",
    "(2) Receives, withholds, destroys, mutilates, or falsifies any book, document, or record, or makes any false statement, relating to the estate or financial condition of the taxpayer or other person liable in respect of the tax.",
    "(m) For purposes of this section, “person” means the taxpayer, any member of the taxpayer’s family, any corporation, agent, fiduciary, or representative of, or any other individual or entity acting on behalf of, the taxpayer, or any other corporation or entity owned or controlled by the taxpayer, directly or indirectly, or that owns or controls the taxpayer, directly or indirectly."]
  -- CA:40211.5@RTC40211.5.201115580
  | .ca40211x5 =>
    ["(a) (1) Beginning on January 1, 2007, the executive director and chief counsel of the board, or their delegates, may compromise any final surcharge liability where the reduction of surcharges is seven thousand five hundred dollars ($7,500) or less.",
    "(2) Except as provided in paragraph (3), the board, upon recommendation by its executive director and chief counsel, jointly, may compromise a final surcharge liability involving a reduction in surcharges in excess of seven thousand five hundred dollars ($7,500). Any recommendation for approval of an offer in compromise that is not either approved or disapproved within 45 days of the submission of the recommendation shall be deemed approved.",
    "(3) The board, itself, may by resolution delegate to the executive director and the chief counsel, jointly, the authority to compromise a final surcharge liability in which the reduction of surcharges is in excess of seven thousand five hundred dollars ($7,500), but less than ten thousand dollars ($10,000).",
    "(b) For purposes of this section, “a final surcharge liability” means any final surcharge liability arising under Part 19 (commencing with Section 40001), or related interest, additions to surcharges, penalties, or other amounts assessed under this part.",
    "(c) Offers in compromise shall be considered only for liabilities that were generated from a business that has been discontinued or transferred, where the surcharge payer making the offer no longer has a controlling interest or association with the transferred business or has a controlling interest or association with a similar type of business as the transferred or discontinued business.",
    "(d) Offers in compromise shall not be considered where the surcharge payer has been convicted of felony tax evasion under this part during the liability period.",
    "(e) For amounts to be compromised under this section, the following conditions shall exist:",
    "(1) The surcharge payer shall establish that:",
    "(A) The amount offered in payment is the most that can be expected to be paid or collected from the surcharge payer’s present assets or income.",
    "(B) The surcharge payer does not have reasonable prospects of acquiring increased income or assets that would enable the surcharge payer to satisfy a greater amount of the liability than the amount offered, within a reasonable period of time.",
    "(2) The board shall have determined that acceptance of the compromise is in the best interest of the state.",
    "(f) A determination by the board that it would not be in the best interest of the state to accept an offer in compromise in satisfaction of a final surcharge liability shall not be subject to administrative appeal or judicial review.",
    "(g) (1) Offers for liabilities with a fraud or evasion penalty shall require a minimum offer of the unpaid surcharge and fraud or evasion penalty.",
    "(2) The minimum offer may be waived if it can be shown that the surcharge payer making the offer was not the person responsible for perpetrating the fraud or evasion. This authorization to waive only applies to partnership accounts where the intent to commit fraud or evasion can be clearly attributed to a partner of the surcharge payer.",
    "(h) When an offer in compromise is either accepted or rejected, or the terms and conditions of a compromise agreement are fulfilled, the board shall notify the surcharge payer in writing. In the event an offer is rejected, the amount posted will either be applied to the liability or refunded, at the discretion of the surcharge payer.",
    "(i) When more than one surcharge payer is liable for the debt, such as with spouses or partnerships or other business combinations, including, but not limited to, surcharge payers who are liable through dual determination or successor’s liability, the acceptance of an offer in compromise from one liable surcharge payer shall reduce the amount of the liability of the other surcharge payers by the amount of the accepted offer.",
    "(j) Whenever a compromise of surcharges or penalties or total surcharges and penalties in excess of five hundred dollars ($500) is approved, there shall be placed on file for at least one year in the office of the executive director of the board a public record with respect to that compromise. The public record shall include all of the following information:",
    "(1) The name of the surcharge payer.",
    "(2) The amount of unpaid surcharges and related penalties, additions to surcharges, interest, or other amounts involved.",
    "(3) The amount offered.",
    "(4) A summary of the reason why the compromise is in the best interest of the state.",
    "The public record shall not include any information that relates to any trade secrets, patent, process, style of work, apparatus, business secret, or organizational structure, that if disclosed, would adversely affect the surcharge payer or violate the confidentiality provisions of Section 40175. No list shall be prepared and no releases distributed by the board in connection with these statements.",
    "(k) Any compromise made under this section may be rescinded, all compromised liabilities may be reestablished, without regard to any statute of limitations that otherwise may be applicable, and no portion of the amount offered in compromise refunded, if either of the following occurs:",
    "(1) The board determines that any person did any of the following acts regarding the making of the offer:",
    "(A) Concealed from the board any property belonging to the estate of any surcharge payer or other person liable for the surcharge.",
    "(B) Received, withheld, destroyed, mutilated, or falsified any book, document, or record or made any false statement, relating to the estate or financial condition of the surcharge payer or other person liable for the surcharge.",
    "(2) The surcharge payer fails to comply with any of the terms and conditions relative to the offer.",
    "(l) Any person who, in connection with any offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined not more than fifty thousand dollars ($50,000) or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:",
    "(1) Conceals from any officer or employee of this state any property belonging to the estate of a surcharge payer or other person liable in respect of the surcharge.",
    "(2) Receives, withholds, destroys, mutilates, or falsifies any book, document, or record, or makes any false statement, relating to the estate or financial condition of the surcharge payer or other person liable in respect of the surcharge.",
    "(m) For purposes of this section, “person” means the taxpayer, any member of the surcharge payer’s family, any corporation, agent, fiduciary, or representative of, or any other individual or entity acting on behalf of, the surcharge payer, or any other corporation or entity owned or controlled by the surcharge payer, directly or indirectly, or that owns or controls the surcharge payer, directly or indirectly."]
  -- CA:41171.5@RTC41171.5.202247464
  | .ca41171x5v202247464 =>
    ["(a) Beginning on January 1, 2007, the director of the department, or their delegates, may compromise any final surcharge liability.",
    "(b) For purposes of this section, “a final surcharge liability” means any final surcharge liability arising under Part 20 (commencing with Section 41001), or related interest, additions to the surcharge, penalties, or other amounts assessed under this part.",
    "(c) (1) Offers in compromise shall be considered only for liabilities that were generated from a business that has been discontinued or transferred, where the surcharge payer making the offer no longer has a controlling interest or association with the transferred business or has a controlling interest or association with a similar type of business as the transferred or discontinued business.",
    "(2) Notwithstanding paragraph (1), a qualified final surcharge liability may be compromised regardless of whether the business has been discontinued or transferred or whether the surcharge payer has a controlling interest or association with a similar type of business as the transferred or discontinued business. All other provisions of this section that apply to a final surcharge liability shall also apply to a qualified final surcharge liability, and a compromise shall not be made under this subdivision unless all other requirements of this section are met. For purposes of this subdivision, a “qualified final surcharge liability” means either of the following:",
    "(A) That part of a final surcharge liability, including related interest, additions to the surcharge, penalties, or other amounts assessed under this part, arising from a transaction or transactions in which the department finds no evidence that the service supplier collected the surcharge from the service user or other person and which was determined against the service supplier under Article 3 (commencing with Section 41070), Article 4 (commencing with Section 41080), or Article 5 (commencing with Section 41085) of Chapter 4.",
    "(B) That part of a final surcharge liability, including related interest, additions to the surcharge, penalties, or other amounts assessed under this part, determined under Article 3 (commencing with Section 41070), Article 4 (commencing with Section 41080), and Article 5 (commencing with Section 41085) of Chapter 4 against a service user who is a consumer that is not required to register with the department under Article 3 (commencing with Section 41040) of Chapter 2.",
    "(3) A qualified final surcharge liability may not be compromised with any of the following:",
    "(A) A surcharge payer who previously received a compromise under paragraph (2) for a liability, or a part thereof, arising from a transaction or transactions that are substantially similar to the transaction or transactions attributable to the liability for which the surcharge payer is making the offer.",
    "(B) A business that was transferred by a surcharge payer who previously received a compromise under paragraph (2) and who has a controlling interest or association with the transferred business, when the liability for which the offer is made is attributable to a transaction or transactions substantially similar to the transaction or transactions for which the surcharge payer’s liability was previously compromised.",
    "(C) A business in which a surcharge payer who previously received a compromise under paragraph (2) has a controlling interest or association with a similar type of business for which the surcharge payer received the compromise, when the liability of the business making the offer arose from a transaction or transactions substantially similar to the transaction or transactions for which the surcharge payer’s liability was previously compromised.",
    "(d) The department may, in its discretion, enter into a written agreement that permits the surcharge payer to pay the compromise in installments for a period not exceeding one year. The agreement may provide that such installments shall be paid by electronic funds transfers or any other means to facilitate the payment of each installment.",
    "(e) A surcharge payer that has received a compromise under paragraph (2) of subdivision (c) may be required to enter into any collateral agreement that is deemed necessary for the protection of the interests of the state. A collateral agreement may include a provision that allows the department to reestablish the liability, or any portion thereof, if the surcharge payer has sufficient annual income during the succeeding five-year period. The department shall establish criteria for determining “sufficient annual income” for purposes of this subdivision.",
    "(f) A surcharge payer that has received a compromise under paragraph (2) of subdivision (c) shall file and pay by the due date all subsequently required emergency telephone users surcharge returns for a five-year period from the date the liability is compromised, or until the surcharge payer is no longer required to file emergency telephone users surcharge returns, whichever period is earlier.",
    "(g) Offers in compromise shall not be considered where the surcharge payer has been convicted of felony tax evasion under this part during the liability period.",
    "(h) For amounts to be compromised under this section, the following conditions shall exist:",
    "(1) The surcharge payer shall establish that:",
    "(A) The amount offered in payment is the most that can be expected to be paid or collected from the surcharge payer’s present assets or income.",
    "(B) The surcharge payer does not have reasonable prospects of acquiring increased income or assets that would enable the surcharge payer to satisfy a greater amount of the liability than the amount offered, within a reasonable period of time.",
    "(2) The department shall have determined that acceptance of the compromise is in the best interest of the state.",
    "(i) A determination by the department that it would not be in the best interest of the state to accept an offer in compromise in satisfaction of a final surcharge liability shall not be subject to administrative appeal or judicial review.",
    "(j) (1) Offers for liabilities with a fraud or evasion penalty shall require a minimum offer of the unpaid surcharge and fraud or evasion penalty.",
    "(2) The minimum offer may be waived if it can be shown that the surcharge payer making the offer was not the person responsible for perpetrating the fraud or evasion. This authorization to waive only applies to partnership accounts where the intent to commit fraud or evasion can be clearly attributed to a partner of the surcharge payer.",
    "(k) When an offer in compromise is either accepted or rejected, or the terms and conditions of a compromise agreement are fulfilled, the department shall notify the surcharge payer in writing. In the event an offer is rejected, the amount posted will either be applied to the liability or refunded, at the discretion of the surcharge payer.",
    "(l) When more than one surcharge payer is liable for the debt, such as with spouses or partnerships or other business combinations, including, but not limited to, surcharge payers who are liable through dual determination or successor’s liability, the acceptance of an offer in compromise from one liable surcharge payer shall reduce the amount of the liability of the other surcharge payers by the amount of the accepted offer.",
    "(m) Whenever a compromise of surcharges or penalties or total surcharges and penalties in excess of five hundred dollars ($500) is approved, there shall be placed on file for at least one year in the office of the director of the department a public record with respect to that compromise. The public record shall include all of the following information:",
    "(1) The name of the surcharge payer.",
    "(2) The amount of unpaid surcharges and related penalties, additions to surcharges, interest, or other amounts involved.",
    "(3) The amount offered.",
    "(4) A summary of the reason why the compromise is in the best interest of the state.",
    "The public record shall not include any information that relates to any trade secrets, patent, process, style of work, apparatus, business secret, or organizational structure, that if disclosed, would adversely affect the surcharge payer or violate the confidentiality provisions of Section 41132. A list shall not be prepared and releases shall not be distributed by the department in connection with these statements.",
    "(n) A compromise made under this section may be rescinded, all compromised liabilities may be reestablished, without regard to any statute of limitations that otherwise may be applicable, and no portion of the amount offered in compromise refunded, if either of the following occurs:",
    "(1) The department determines that a person did any of the following acts regarding the making of the offer:",
    "(A) Concealed from the department property belonging to the estate of a surcharge payer or other person liable for the surcharge.",
    "(B) Received, withheld, destroyed, mutilated, or falsified a book, document, or record or made a false statement, relating to the estate or financial condition of the surcharge payer or other person liable for the surcharge.",
    "(2) The surcharge payer fails to comply with any of the terms and conditions relative to the offer.",
    "(o) A person who, in connection with an offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined not more than fifty thousand dollars ($50,000) or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:",
    "(1) Conceals from an officer or employee of this state property belonging to the estate of a surcharge payer or other person liable in respect of the surcharge.",
    "(2) Receives, withholds, destroys, mutilates, or falsifies a book, document, or record, or makes a false statement, relating to the estate or financial condition of the surcharge payer or other person liable in respect of the surcharge.",
    "(p) For purposes of this section, “person” means the surcharge payer, a member of the surcharge payer’s family, a corporation, agent, fiduciary, or representative of, or another individual or entity acting on behalf of, the surcharge payer, or another corporation or entity owned or controlled by the surcharge payer, directly or indirectly, or that owns or controls the surcharge payer, directly or indirectly.",
    "(q) This section shall remain in effect only until January 1, 2028, and as of that date is repealed."]
  -- CA:41171.5@RTC41171.5.202247465
  | .ca41171x5v202247465 =>
    ["(a) The director of the department, or their delegates, may compromise any final surcharge liability.",
    "(b) For purposes of this section, “a final surcharge liability” means any final surcharge liability arising under Part 20 (commencing with Section 41001), or related interest, additions to the surcharge, penalties, or other amounts assessed under this part.",
    "(c) Offers in compromise shall be considered only for liabilities that were generated from a business that has been discontinued or transferred, where the surcharge payer making the offer no longer has a controlling interest or association with the transferred business or has a controlling interest or association with a similar type of business as the transferred or discontinued business.",
    "(d) Offers in compromise shall not be considered where the surcharge payer has been convicted of felony tax evasion under this part during the liability period.",
    "(e) For amounts to be compromised under this section, the following conditions shall exist:",
    "(1) The surcharge payer shall establish that:",
    "(A) The amount offered in payment is the most that can be expected to be paid or collected from the surcharge payer’s present assets or income.",
    "(B) The surcharge payer does not have reasonable prospects of acquiring increased income or assets that would enable the surcharge payer to satisfy a greater amount of the liability than the amount offered, within a reasonable period of time.",
    "(2) The department shall have determined that acceptance of the compromise is in the best interest of the state.",
    "(f) A determination by the department that it would not be in the best interest of the state to accept an offer in compromise in satisfaction of a final surcharge liability shall not be subject to administrative appeal or judicial review.",
    "(g) (1) Offers for liabilities with a fraud or evasion penalty shall require a minimum offer of the unpaid surcharge and fraud or evasion penalty.",
    "(2) The minimum offer may be waived if it can be shown that the surcharge payer making the offer was not the person responsible for perpetrating the fraud or evasion. This authorization to waive only applies to partnership accounts where the intent to commit fraud or evasion can be clearly attributed to a partner of the surcharge payer.",
    "(h) When an offer in compromise is either accepted or rejected, or the terms and conditions of a compromise agreement are fulfilled, the department shall notify the surcharge payer in writing. In the event an offer is rejected, the amount posted will either be applied to the liability or refunded, at the discretion of the surcharge payer.",
    "(i) When more than one surcharge payer is liable for the debt, such as with spouses or partnerships or other business combinations, including, but not limited to, surcharge payers who are liable through dual determination or successor’s liability, the acceptance of an offer in compromise from one liable surcharge payer shall reduce the amount of the liability of the other surcharge payers by the amount of the accepted offer.",
    "(j) Whenever a compromise of surcharges or penalties or total surcharges and penalties in excess of five hundred dollars ($500) is approved, there shall be placed on file for at least one year in the office of the director of the department a public record with respect to that compromise. The public record shall include all of the following information:",
    "(1) The name of the surcharge payer.",
    "(2) The amount of unpaid surcharges and related penalties, additions to surcharges, interest, or other amounts involved.",
    "(3) The amount offered.",
    "(4) A summary of the reason why the compromise is in the best interest of the state.",
    "The public record shall not include any information that relates to any trade secrets, patent, process, style of work, apparatus, business secret, or organizational structure, that if disclosed, would adversely affect the surcharge payer or violate the confidentiality provisions of Section 41132. A list shall not be prepared and releases shall not be distributed by the department in connection with these statements.",
    "(k) A compromise made under this section may be rescinded, all compromised liabilities may be reestablished, without regard to any statute of limitations that otherwise may be applicable, and no portion of the amount offered in compromise refunded, if either of the following occurs:",
    "(1) The department determines that a person did any of the following acts regarding the making of the offer:",
    "(A) Concealed from the department property belonging to the estate of a surcharge payer or other person liable for the surcharge.",
    "(B) Received, withheld, destroyed, mutilated, or falsified a book, document, or record, or made a false statement, relating to the estate or financial condition of the surcharge payer or other person liable for the surcharge.",
    "(2) The surcharge payer fails to comply with any of the terms and conditions relative to the offer.",
    "(l) A person who, in connection with an offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined not more than fifty thousand dollars ($50,000) or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:",
    "(1) Conceals from an officer or employee of this state property belonging to the estate of a surcharge payer or other person liable in respect of the surcharge.",
    "(2) Receives, withholds, destroys, mutilates, or falsifies a book, document, or record, or makes a false statement, relating to the estate or financial condition of the surcharge payer or other person liable in respect of the surcharge.",
    "(m) For purposes of this section, “person” means the surcharge payer, a member of the surcharge payer’s family, a corporation, agent, fiduciary, or representative of, or another individual or entity acting on behalf of, the surcharge payer, or another corporation or entity owned or controlled by the surcharge payer, directly or indirectly, or that owns or controls the surcharge payer, directly or indirectly.",
    "(n) This section shall become operative on January 1, 2028."]
  -- CA:43522.5@RTC43522.5.201115583
  | .ca43522x5 =>
    ["(a) (1) Beginning on January 1, 2007, the executive director and chief counsel of the board, or their delegates, may compromise any final tax liability where the reduction of tax is seven thousand five hundred dollars ($7,500) or less.",
    "(2) Except as provided in paragraph (3), the board, upon recommendation by its executive director and chief counsel, jointly, may compromise a final tax liability involving a reduction in tax in excess of seven thousand five hundred dollars ($7,500). Any recommendation for approval of an offer in compromise that is not either approved or disapproved within 45 days of the submission of the recommendation shall be deemed approved.",
    "(3) The board, itself, may by resolution delegate to the executive director and the chief counsel, jointly, the authority to compromise a final tax liability in which the reduction of tax is in excess of seven thousand five hundred dollars ($7,500), but less than ten thousand dollars ($10,000).",
    "(b) For purposes of this section, “a final tax liability” means any final tax liability arising under Part 22 (commencing with Section 43001), or related interest, additions to tax, penalties, or other amounts assessed under this part.",
    "(c) Offers in compromise shall be considered only for liabilities that were generated from a business that has been discontinued or transferred, where the taxpayer making the offer no longer has a controlling interest or association with the transferred business or has a controlling interest or association with a similar type of business as the transferred or discontinued business.",
    "(d) Offers in compromise shall not be considered where the taxpayer has been convicted of felony tax evasion under this part during the liability period.",
    "(e) For amounts to be compromised under this section, the following conditions shall exist:",
    "(1) The taxpayer shall establish that:",
    "(A) The amount offered in payment is the most that can be expected to be paid or collected from the taxpayer’s present assets or income.",
    "(B) The taxpayer does not have reasonable prospects of acquiring increased income or assets that would enable the taxpayer to satisfy a greater amount of the liability than the amount offered, within a reasonable period of time.",
    "(2) The board shall have determined that acceptance of the compromise is in the best interest of the state.",
    "(f) A determination by the board that it would not be in the best interest of the state to accept an offer in compromise in satisfaction of a final tax liability shall not be subject to administrative appeal or judicial review.",
    "(g) (1) Offers for liabilities with a fraud or evasion penalty shall require a minimum offer of the unpaid tax and fraud or evasion penalty.",
    "(2) The minimum offer may be waived if it can be shown that the taxpayer making the offer was not the person responsible for perpetrating the fraud or evasion. This authorization to waive only applies to partnership accounts where the intent to commit fraud or evasion can be clearly attributed to a partner of the taxpayer.",
    "(h) When an offer in compromise is either accepted or rejected, or the terms and conditions of a compromise agreement are fulfilled, the board shall notify the taxpayer in writing. In the event an offer is rejected, the amount posted will either be applied to the liability or refunded, at the discretion of the taxpayer.",
    "(i) When more than one taxpayer is liable for the debt, such as with spouses or partnerships or other business combinations, including, but not limited to, taxpayers who are liable through dual determination or successor’s liability, the acceptance of an offer in compromise from one liable taxpayer shall reduce the amount of the liability of the other taxpayers by the amount of the accepted offer.",
    "(j) Whenever a compromise of tax or penalties or total tax and penalties in excess of five hundred dollars ($500) is approved, there shall be placed on file for at least one year in the office of the executive director of the board a public record with respect to that compromise. The public record shall include all of the following information:",
    "(1) The name of the taxpayer.",
    "(2) The amount of unpaid tax and related penalties, additions to tax, interest, or other amounts involved.",
    "(3) The amount offered.",
    "(4) A summary of the reason why the compromise is in the best interest of the state.",
    "The public record shall not include any information that relates to any trade secrets, patent, process, style of work, apparatus, business secret, or organizational structure, that if disclosed, would adversely affect the taxpayer or violate the confidentiality provisions of Section 43651. No list shall be prepared and no releases distributed by the board in connection with these statements.",
    "(k) Any compromise made under this section may be rescinded, all compromised liabilities may be reestablished, without regard to any statute of limitations that otherwise may be applicable, and no portion of the amount offered in compromise refunded, if either of the following occurs:",
    "(1) The board determines that any person did any of the following acts regarding the making of the offer:",
    "(A) Concealed from the board any property belonging to the estate of any taxpayer or other person liable for the tax.",
    "(B) Received, withheld, destroyed, mutilated, or falsified any book, document, or record or made any false statement, relating to the estate or financial condition of the taxpayer or other person liable for the tax.",
    "(2) The taxpayer fails to comply with any of the terms and conditions relative to the offer.",
    "(l) Any person who, in connection with any offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined not more than fifty thousand dollars ($50,000) or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:",
    "(1) Conceals from any officer or employee of this state any property belonging to the estate of a taxpayer or other person liable in respect of the tax.",
    "(2) Receives, withholds, destroys, mutilates, or falsifies any book, document, or record, or makes any false statement, relating to the estate or financial condition of the taxpayer or other person liable in respect of the tax.",
    "(m) For purposes of this section, “person” means the taxpayer, any member of the taxpayer’s family, any corporation, agent, fiduciary, or representative of, or any other individual or entity acting on behalf of, the taxpayer, or any other corporation or entity owned or controlled by the taxpayer, directly or indirectly, or that owns or controls the taxpayer, directly or indirectly."]
  -- CA:45867.5@RTC45867.5.201115585
  | .ca45867x5 =>
    ["(a) (1) Beginning on January 1, 2007, the executive director and chief counsel of the board, or their delegates, may compromise any final fee liability where the reduction of fees is seven thousand five hundred dollars ($7,500) or less.",
    "(2) Except as provided in paragraph (3), the board, upon recommendation by its executive director and chief counsel, jointly, may compromise a final fee liability involving a reduction in fees in excess of seven thousand five hundred dollars ($7,500). Any recommendation for approval of an offer in compromise that is not either approved or disapproved within 45 days of the submission of the recommendation shall be deemed approved.",
    "(3) The board, itself, may by resolution delegate to the executive director and the chief counsel, jointly, the authority to compromise a final fee liability in which the reduction of fees is in excess of seven thousand five hundred dollars ($7,500), but less than ten thousand dollars ($10,000).",
    "(b) For purposes of this section, “a final fee liability” means any final fee liability arising under Part 23 (commencing with Section 45001), or related interest, additions to fees, penalties, or other amounts assessed under this part.",
    "(c) Offers in compromise shall be considered only for liabilities that were generated from a business that has been discontinued or transferred, where the fee payer making the offer no longer has a controlling interest or association with the transferred business or has a controlling interest or association with a similar type of business as the transferred or discontinued business.",
    "(d) Offers in compromise shall not be considered where the fee payer has been convicted of felony tax evasion under this part during the liability period.",
    "(e) For amounts to be compromised under this section, the following conditions shall exist:",
    "(1) The fee payer shall establish that:",
    "(A) The amount offered in payment is the most that can be expected to be paid or collected from the fee payer’s present assets or income.",
    "(B) The fee payer does not have reasonable prospects of acquiring increased income or assets that would enable the fee payer to satisfy a greater amount of the liability than the amount offered, within a reasonable period of time.",
    "(2) The board shall have determined that acceptance of the compromise is in the best interest of the state.",
    "(f) A determination by the board that it would not be in the best interest of the state to accept an offer in compromise in satisfaction of a final fee liability shall not be subject to administrative appeal or judicial review.",
    "(g) (1) Offers for liabilities with a fraud or evasion penalty shall require a minimum offer of the unpaid fee and fraud or evasion penalty.",
    "(2) The minimum offer may be waived if it can be shown that the fee payer making the offer was not the person responsible for perpetrating the fraud or evasion. This authorization to waive only applies to partnership accounts where the intent to commit fraud or evasion can be clearly attributed to a partner of the fee payer.",
    "(h) When an offer in compromise is either accepted or rejected, or the terms and conditions of a compromise agreement are fulfilled, the board shall notify the fee payer in writing. In the event an offer is rejected, the amount posted will either be applied to the liability or refunded, at the discretion of the fee payer.",
    "(i) When more than one fee payer is liable for the debt, such as with spouses or partnerships or other business combinations, including, but not limited to, fee payers who are liable through dual determination or successor’s liability, the acceptance of an offer in compromise from one liable fee payer shall reduce the amount of the liability of the other fee payers by the amount of the accepted offer.",
    "(j) Whenever a compromise of fees or penalties or total fees and penalties in excess of five hundred dollars ($500) is approved, there shall be placed on file for at least one year in the office of the executive director of the board a public record with respect to that compromise. The public record shall include all of the following information:",
    "(1) The name of the fee payer.",
    "(2) The amount of unpaid fees and related penalties, additions to fee, interest, or other amounts involved.",
    "(3) The amount offered.",
    "(4) A summary of the reason why the compromise is in the best interest of the state.",
    "The public record shall not include any information that relates to any trade secrets, patent, process, style of work, apparatus, business secret, or organizational structure, that if disclosed, would adversely affect the fee payer or violate the confidentiality provisions of Section 45855. No list shall be prepared and no releases distributed by the board in connection with these statements.",
    "(k) Any compromise made under this section may be rescinded, all compromised liabilities may be reestablished, without regard to any statute of limitations that otherwise may be applicable, and no portion of the amount offered in compromise refunded, if either of the following occurs:",
    "(1) The board determines that any person did any of the following acts regarding the making of the offer:",
    "(A) Concealed from the board any property belonging to the estate of any fee payer or other person liable for the fee.",
    "(B) Received, withheld, destroyed, mutilated, or falsified any book, document, or record or made any false statement, relating to the estate or financial condition of the fee payer or other person liable for the fee.",
    "(2) The fee payer fails to comply with any of the terms and conditions relative to the offer.",
    "(l) Any person who, in connection with any offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined not more than fifty thousand dollars ($50,000) or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:",
    "(1) Conceals from any officer or employee of this state any property belonging to the estate of a fee payer or other person liable in respect of the fee.",
    "(2) Receives, withholds, destroys, mutilates, or falsifies any book, document, or record, or makes any false statement, relating to the estate or financial condition of the fee payer or other person liable in respect of the fee.",
    "(m) For purposes of this section, “person” means the fee payer, any member of the fee payer’s family, any corporation, agent, fiduciary, or representative of, or any other individual or entity acting on behalf of, the fee payer, or any other corporation or entity owned or controlled by the fee payer, directly or indirectly, or that owns or controls the fee payer, directly or indirectly."]
  -- CA:46628@RTC46628.202247488
  | .ca46628v202247488 =>
    ["(a) Beginning on January 1, 2007, the director of the department, or their delegates, may compromise any final fee liability.",
    "(b) For purposes of this section, “a final fee liability” means any final fee liability arising under Part 24 (commencing with Section 46001), or related interest, additions to fees, penalties, or other amounts assessed under this part.",
    "(c) (1) Offers in compromise shall be considered only for liabilities that were generated from a business that has been discontinued or transferred, where the feepayer making the offer no longer has a controlling interest or association with the transferred business or has a controlling interest or association with a similar type of business as the transferred or discontinued business.",
    "(2) Notwithstanding paragraph (1), a qualified final fee liability may be compromised regardless of whether the business has been discontinued or transferred or whether the feepayer has a controlling interest or association with a similar type of business as the transferred or discontinued business. All other provisions of this section that apply to a final fee liability shall also apply to a qualified final fee liability, and a compromise shall not be made under this subdivision unless all other requirements of this section are met. For purposes of this subdivision, a “qualified final fee liability” means any of the following:",
    "(A) That part of a final fee liability, including related interest, additions to fees, penalties, or other amounts assessed under this part, arising from a transaction or transactions in which the department finds no evidence that the marine terminal operator or operator of a pipeline collected the oil spill prevention and administration fee from the owner of the petroleum products or crude oil or other person and which was determined against the feepayer under Article 2 (commencing with Section 46201), Article 3 (commencing with Section 46251), or Article 5 (commencing with Section 46351) of Chapter 3.",
    "(B) A final fee liability, including related interest, additions to fees, penalties, or other amounts assessed under this part, arising under Article 6 (commencing with Section 46451) of Chapter 4.",
    "(C) That part of a final fee liability, including related interest, additions to fees, penalties, or other amounts assessed under this part, determined under Article 2 (commencing with Section 46201), Article 3 (commencing with Section 46251), and Article 5 (commencing with Section 46351) of Chapter 3 against an owner of crude oil or petroleum products that is not required to register with the department under Article 2 (commencing with Section 46101) of Chapter 2.",
    "(3) A qualified final fee liability may not be compromised with any of the following:",
    "(A) A feepayer who previously received a compromise under paragraph (2) for a liability, or a part thereof, arising from a transaction or transactions that are substantially similar to the transaction or transactions attributable to the liability for which the feepayer is making the offer.",
    "(B) A business that was transferred by a feepayer who previously received a compromise under paragraph (2) and who has a controlling interest or association with the transferred business, when the liability for which the offer is made is attributable to a transaction or transactions substantially similar to the transaction or transactions for which the feepayer’s liability was previously compromised.",
    "(C) A business in which a feepayer who previously received a compromise under paragraph (2) has a controlling interest or association with a similar type of business for which the feepayer received the compromise, when the liability of the business making the offer arose from a transaction or transactions substantially similar to the transaction or transactions for which the feepayer’s liability was previously compromised.",
    "(d) The department may, in its discretion, enter into a written agreement that permits the feepayer to pay the compromise in installments for a period not exceeding one year. The agreement may provide that such installments shall be paid by electronic funds transfers or any other means to facilitate the payment of each installment.",
    "(e) A feepayer that has received a compromise under paragraph (2) of subdivision (c) may be required to enter into any collateral agreement that is deemed necessary for the protection of the interests of the state. A collateral agreement may include a provision that allows the department to reestablish the liability, or any portion thereof, if the feepayer has sufficient annual income during the succeeding five-year period. The department shall establish criteria for determining “sufficient annual income” for purposes of this subdivision.",
    "(f) A feepayer that has received a compromise under paragraph (2) of subdivision (c) shall file and pay by the due date all subsequently required oil spill prevention and administration fee returns for a five-year period from the date the liability is compromised, or until the feepayer is no longer required to file oil spill prevention and administration fee returns, whichever period is earlier.",
    "(g) Offers in compromise shall not be considered where the feepayer has been convicted of felony tax evasion under this part during the liability period.",
    "(h) For amounts to be compromised under this section, the following conditions shall exist:",
    "(1) The feepayer shall establish that:",
    "(A) The amount offered in payment is the most that can be expected to be paid or collected from the feepayer’s present assets or income.",
    "(B) The feepayer does not have reasonable prospects of acquiring increased income or assets that would enable the feepayer to satisfy a greater amount of the liability than the amount offered, within a reasonable period of time.",
    "(2) The department shall have determined that acceptance of the compromise is in the best interest of the state.",
    "(i) A determination by the department that it would not be in the best interest of the state to accept an offer in compromise in satisfaction of a final fee liability shall not be subject to administrative appeal or judicial review.",
    "(j) (1) Offers for liabilities with a fraud or evasion penalty shall require a minimum offer of the unpaid fee and fraud or evasion penalty.",
    "(2) The minimum offer may be waived if it can be shown that the feepayer making the offer was not the person responsible for perpetrating the fraud or evasion. This authorization to waive only applies to partnership accounts where the intent to commit fraud or evasion can be clearly attributed to a partner of the feepayer.",
    "(k) When an offer in compromise is either accepted or rejected, or the terms and conditions of a compromise agreement are fulfilled, the department shall notify the feepayer in writing. In the event an offer is rejected, the amount posted will either be applied to the liability or refunded, at the discretion of the feepayer.",
    "(l) When more than one feepayer is liable for the debt, such as with spouses or partnerships or other business combinations, including, but not limited to, feepayers who are liable through dual determination or successor’s liability, the acceptance of an offer in compromise from one liable feepayer shall reduce the amount of the liability of the other feepayers by the amount of the accepted offer.",
    "(m) Whenever a compromise of fees or penalties or total fees and penalties in excess of five hundred dollars ($500) is approved, there shall be placed on file for at least one year in the office of the director of the department a public record with respect to that compromise. The public record shall include all of the following information:",
    "(1) The name of the feepayer.",
    "(2) The amount of unpaid fees and related penalties, additions to fees, interest, or other amounts involved.",
    "(3) The amount offered.",
    "(4) A summary of the reason why the compromise is in the best interest of the state.",
    "The public record shall not include any information that relates to any trade secrets, patent, process, style of work, apparatus, business secret, or organizational structure, that if disclosed, would adversely affect the feepayer or violate the confidentiality provisions of Section 46751. A list shall not be prepared and releases shall not be distributed by the department in connection with these statements.",
    "(n) A compromise made under this section may be rescinded, all compromised liabilities may be reestablished, without regard to any statute of limitations that otherwise may be applicable, and no portion of the amount offered in compromise refunded, if either of the following occurs:",
    "(1) The department determines that a person did any of the following acts regarding the making of the offer:",
    "(A) Concealed from the department property belonging to the estate of a feepayer or other person liable for the fee.",
    "(B) Received, withheld, destroyed, mutilated, or falsified a book, document, or record or made a false statement, relating to the estate or financial condition of the feepayer or other person liable for the fee.",
    "(2) The feepayer fails to comply with any of the terms and conditions relative to the offer.",
    "(o) A person who, in connection with an offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined not more than fifty thousand dollars ($50,000) or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:",
    "(1) Conceals from an officer or employee of this state property belonging to the estate of a feepayer or other person liable in respect of the fee.",
    "(2) Receives, withholds, destroys, mutilates, or falsifies a book, document, or record, or makes a false statement, relating to the estate or financial condition of the feepayer or other person liable in respect of the fee.",
    "(p) For purposes of this section, “person” means the feepayer, a member of the feepayer’s family, a corporation, agent, fiduciary, or representative of, or another individual or entity acting on behalf of, the feepayer, or another corporation or entity owned or controlled by the feepayer, directly or indirectly, or that owns or controls the feepayer, directly or indirectly.",
    "(q) This section shall remain in effect only until January 1, 2028, and as of that date is repealed."]
  -- CA:46628@RTC46628.202247489
  | .ca46628v202247489 =>
    ["(a) The director of the department, or their delegates, may compromise any final fee liability.",
    "(b) For purposes of this section, “a final fee liability” means any final fee liability arising under Part 24 (commencing with Section 46001), or related interest, additions to fees, penalties, or other amounts assessed under this part.",
    "(c) Offers in compromise shall be considered only for liabilities that were generated from a business that has been discontinued or transferred, where the feepayer making the offer no longer has a controlling interest or association with the transferred business or has a controlling interest or association with a similar type of business as the transferred or discontinued business.",
    "(d) Offers in compromise shall not be considered where the feepayer has been convicted of felony tax evasion under this part during the liability period.",
    "(e) For amounts to be compromised under this section, the following conditions shall exist:",
    "(1) The feepayer shall establish that:",
    "(A) The amount offered in payment is the most that can be expected to be paid or collected from the feepayer’s present assets or income.",
    "(B) The feepayer does not have reasonable prospects of acquiring increased income or assets that would enable the feepayer to satisfy a greater amount of the liability than the amount offered, within a reasonable period of time.",
    "(2) The department shall have determined that acceptance of the compromise is in the best interest of the state.",
    "(f) A determination by the department that it would not be in the best interest of the state to accept an offer in compromise in satisfaction of a final fee liability shall not be subject to administrative appeal or judicial review.",
    "(g) (1) Offers for liabilities with a fraud or evasion penalty shall require a minimum offer of the unpaid fee and fraud or evasion penalty.",
    "(2) The minimum offer may be waived if it can be shown that the feepayer making the offer was not the person responsible for perpetrating the fraud or evasion. This authorization to waive only applies to partnership accounts where the intent to commit fraud or evasion can be clearly attributed to a partner of the feepayer.",
    "(h) When an offer in compromise is either accepted or rejected, or the terms and conditions of a compromise agreement are fulfilled, the department shall notify the feepayer in writing. In the event an offer is rejected, the amount posted will either be applied to the liability or refunded, at the discretion of the feepayer.",
    "(i) When more than one feepayer is liable for the debt, such as with spouses or partnerships or other business combinations, including, but not limited to, feepayers who are liable through dual determination or successor’s liability, the acceptance of an offer in compromise from one liable feepayer shall reduce the amount of the liability of the other feepayers by the amount of the accepted offer.",
    "(j) Whenever a compromise of fees or penalties or total fees and penalties in excess of five hundred dollars ($500) is approved, there shall be placed on file for at least one year in the office of the director of the department a public record with respect to that compromise. The public record shall include all of the following information:",
    "(1) The name of the feepayer.",
    "(2) The amount of unpaid fees and related penalties, additions to fees, interest, or other amounts involved.",
    "(3) The amount offered.",
    "(4) A summary of the reason why the compromise is in the best interest of the state.",
    "The public record shall not include any information that relates to any trade secrets, patent, process, style of work, apparatus, business secret, or organizational structure, that if disclosed, would adversely affect the feepayer or violate the confidentiality provisions of Section 40175. A list shall not be prepared and releases shall not be distributed by the department in connection with these statements.",
    "(k) A compromise made under this section may be rescinded, all compromised liabilities may be reestablished, without regard to any statute of limitations that otherwise may be applicable, and no portion of the amount offered in compromise refunded, if either of the following occurs:",
    "(1) The department determines that a person did any of the following acts regarding the making of the offer:",
    "(A) Concealed from the department property belonging to the estate of a feepayer or other person liable for the fee.",
    "(B) Received, withheld, destroyed, mutilated, or falsified a book, document, or record, or made a false statement, relating to the estate or financial condition of the feepayer or other person liable for the fee.",
    "(2) The feepayer fails to comply with any of the terms and conditions relative to the offer.",
    "(l) A person who, in connection with an offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined not more than fifty thousand dollars ($50,000) or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:",
    "(1) Conceals from an officer or employee of this state property belonging to the estate of a feepayer or other person liable in respect of the fee.",
    "(2) Receives, withholds, destroys, mutilates, or falsifies a book, document, or record, or makes a false statement, relating to the estate or financial condition of the feepayer or other person liable in respect of the fee.",
    "(m) For purposes of this section, “person” means the feepayer, a member of the feepayer’s family, a corporation, agent, fiduciary, or representative of, or another individual or entity acting on behalf of, the feepayer, or another corporation or entity owned or controlled by the feepayer, directly or indirectly, or that owns or controls the feepayer, directly or indirectly.",
    "(n) This section shall become operative on January 1, 2028."]
  -- CA:50156.18@RTC50156.18.202247497
  | .ca50156x18v202247497 =>
    ["(a) Beginning January 1, 2003, the director the department, or their delegates, may compromise any final fee liability.",
    "(b) For purposes of this section, “a final fee liability” means any final fee liability arising under Part 26 (commencing with Section 50101), or related interest, additions to the fee, penalties, or other amounts assessed under this part.",
    "(c) (1) Offers in compromise shall be considered only for liabilities that were generated from a business that has been discontinued or transferred, where the feepayer making the offer no longer has a controlling interest or association with the transferred business or has a controlling interest or association with a similar type of business as the transferred or discontinued business.",
    "(2) Notwithstanding paragraph (1), a qualified final fee liability may be compromised regardless of whether the business has been discontinued or transferred or whether the feepayer has a controlling interest or association with a similar type of business as the transferred or discontinued business. All other provisions of this section that apply to a final fee liability shall also apply to a qualified final fee liability, and a compromise shall not be made under this subdivision unless all other requirements of this section are met. For purposes of this subdivision, a “qualified final fee liability” means that part of a final fee liability, including related interest, additions to the fee, penalties, or other amounts assessed under this part, arising from a transaction or transactions in which the department finds no evidence that the owner of the underground storage tank collected underground storage tank maintenance fee reimbursement from the operator of the underground storage tank or other person and which was determined against the feepayer under Article 2 (commencing with Section 50113) or Article 3 (commencing with Section 50114) of Chapter 3.",
    "(3) A qualified final fee liability may not be compromised with any of the following:",
    "(A) A feepayer who previously received a compromise under paragraph (2) for a liability, or a part thereof, arising from a transaction or transactions that are substantially similar to the transaction or transactions attributable to the liability for which the feepayer is making the offer.",
    "(B) A business that was transferred by a feepayer who previously received a compromise under paragraph (2) and who has a controlling interest or association with the transferred business, when the liability for which the offer is made is attributable to a transaction or transactions substantially similar to the transaction or transactions for which the feepayer’s liability was previously compromised.",
    "(C) A business in which a feepayer who previously received a compromise under paragraph (2) has a controlling interest or association with a similar type of business for which the feepayer received the compromise, when the liability of the business making the offer arose from a transaction or transactions substantially similar to the transaction or transactions for which the feepayer’s liability was previously compromised.",
    "(d) The department may, in its discretion, enter into a written agreement that permits the feepayer to pay the compromise in installments for a period not exceeding one year. The agreement may provide that such installments shall be paid by electronic funds transfers or any other means to facilitate the payment of each installment.",
    "(e) A feepayer that has received a compromise under paragraph (2) of subdivision (c) may be required to enter into any collateral agreement that is deemed necessary for the protection of the interests of the state. A collateral agreement may include a provision that allows the department to reestablish the liability, or any portion thereof, if the feepayer has sufficient annual income during the succeeding five-year period. The department shall establish criteria for determining “sufficient annual income” for purposes of this subdivision.",
    "(f) A feepayer that has received a compromise under paragraph (2) of subdivision (c) shall file and pay by the due date all subsequently required underground storage tank maintenance fee returns for a five-year period from the date the liability is compromised, or until the feepayer is no longer required to file underground storage tank maintenance fee returns, whichever period is earlier.",
    "(g) For amounts to be compromised under this section, the following conditions shall exist:",
    "(1) The feepayer shall establish that:",
    "(A) The amount offered in payment is the most that can be expected to be paid or collected from the feepayer’s present assets or income.",
    "(B) The feepayer does not have reasonable prospects of acquiring increased income or assets that would enable the feepayer to satisfy a greater amount of the liability than the amount offered, within a reasonable period of time.",
    "(2) The department shall have determined that acceptance of the compromise is in the best interest of the state.",
    "(h) A determination by the department that it would not be in the best interest of the state to accept an offer in compromise in satisfaction of a final fee liability shall not be subject to administrative appeal or judicial review.",
    "(i) When an offer in compromise is either accepted or rejected, or the terms and conditions of a compromise agreement are fulfilled, the department shall notify the feepayer in writing. In the event an offer is rejected, the amount posted will either be applied to the liability or refunded, at the discretion of the feepayer.",
    "(j) When more than one feepayer is liable for the debt, such as with spouses or partnerships or other business combinations, the acceptance of an offer in compromise from one liable feepayer shall not relieve the other feepayers from paying the entire liability. However, the amount of the liability shall be reduced by the amount of the accepted offer.",
    "(k) Whenever a compromise of the fee or penalties or total fees and penalties in excess of five hundred dollars ($500) is approved, there shall be placed on file for at least one year in the office of the director of the department a public record with respect to that compromise. The public record shall include all of the following information:",
    "(1) The name of the feepayer.",
    "(2) The amount of unpaid fees and related penalties, additions to fees, interest, or other amounts involved.",
    "(3) The amount offered.",
    "(4) A summary of the reason why the compromise is in the best interest of the state.",
    "The public record shall not include any information that relates to any trade secrets, patent, process, style of work, apparatus, business secret, or organizational structure, that if disclosed, would adversely affect the feepayer or violate the confidentiality provisions of Chapter 8 (commencing with Section 50159). A list shall not be prepared and releases shall not be distributed by the department in connection with these statements.",
    "(l) A compromise made under this section may be rescinded, all compromised liabilities may be reestablished (without regard to any statute of limitations that otherwise may be applicable), and no portion of the amount offered in compromise refunded, if either of the following occurs:",
    "(1) The department determines that a person did any of the following acts regarding the making of the offer:",
    "(A) Concealed from the department property belonging to the estate of a feepayer or other person liable for the fee.",
    "(B) Received, withheld, destroyed, mutilated, or falsified a book, document, or record or made a false statement, relating to the estate or financial condition of the feepayer or other person liable for the fee.",
    "(2) The feepayer fails to comply with any of the terms and conditions relative to the offer.",
    "(m) A person who, in connection with an offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined not more than fifty thousand dollars ($50,000) or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:",
    "(1) Conceals from an officer or employee of this state property belonging to the estate of a feepayer or other person liable in respect of the fee.",
    "(2) Receives, withholds, destroys, mutilates, or falsifies a book, document, or record, or makes a false statement, relating to the estate or financial condition of the feepayer or other person liable in respect of the fee.",
    "(n) For purposes of this section, “person” means the feepayer, a member of the feepayer’s family, a corporation, agent, fiduciary, or representative of, or another individual or entity acting on behalf of, the feepayer, or another corporation or entity owned or controlled by the feepayer, directly or indirectly, or that owns or controls the feepayer, directly or indirectly.",
    "(o) This section shall remain in effect only until January 1, 2028, and as of that date is repealed."]
  -- CA:50156.18@RTC50156.18.202247498
  | .ca50156x18v202247498 =>
    ["(a) The director of the department, or their delegates, may compromise any final fee liability.",
    "(b) For purposes of this section, “a final fee liability” means any final fee liability arising under Part 26 (commencing with Section 50101), or related interest, additions to the fee, penalties, or other amounts assessed under this part.",
    "(c) Offers in compromise shall be considered only for liabilities that were generated from a business that has been discontinued or transferred, where the feepayer making the offer no longer has a controlling interest or association with the transferred business or has a controlling interest or association with a similar type of business as the transferred or discontinued business.",
    "(d) For amounts to be compromised under this section, the following conditions shall exist:",
    "(1) The feepayer shall establish that:",
    "(A) The amount offered in payment is the most that can be expected to be paid or collected from the feepayer’s present assets or income.",
    "(B) The feepayer does not have reasonable prospects of acquiring increased income or assets that would enable the feepayer to satisfy a greater amount of the liability than the amount offered, within a reasonable period of time.",
    "(2) The department shall have determined that acceptance of the compromise is in the best interest of the state.",
    "(e) A determination by the department that it would not be in the best interest of the state to accept an offer in compromise in satisfaction of a final fee liability shall not be subject to administrative appeal or judicial review.",
    "(f) When an offer in compromise is either accepted or rejected, or the terms and conditions of a compromise agreement are fulfilled, the department shall notify the feepayer in writing. In the event an offer is rejected, the amount posted will either be applied to the liability or refunded, at the discretion of the feepayer.",
    "(g) When more than one feepayer is liable for the debt, such as with spouses or partnerships or other business combinations, the acceptance of an offer in compromise from one liable feepayer shall not relieve the other feepayers from paying the entire liability. However, the amount of the liability shall be reduced by the amount of the accepted offer.",
    "(h) Whenever a compromise of the fee or penalties or total fees and penalties in excess of five hundred dollars ($500) is approved, there shall be placed on file for a least one year in the office of the director of the department a public record with respect to that compromise. The public record shall include all of the following information:",
    "(1) The name of the feepayer.",
    "(2) The amount of unpaid fees and related penalties, additions to fees, interest, or other amounts involved.",
    "(3) The amount offered.",
    "(4) A summary of the reason why the compromise is in the best interest of the state.",
    "The public record shall not include any information that relates to any trade secrets, patent, process, style of work, apparatus, business secret, or organizational structure, that if disclosed, would adversely affect the feepayer or violate the confidentiality provisions of Chapter 8 (commencing with Section 50159). A list shall not be prepared and releases shall not be distributed by the department in connection with these statements.",
    "(i) A compromise made under this section may be rescinded, all compromised liabilities may be reestablished (without regard to any statute of limitations that otherwise may be applicable), and no portion of the amount offered in compromise refunded, if either of the following occurs:",
    "(1) The department determines that a person did any of the following acts regarding the making of the offer:",
    "(A) Concealed from the department property belonging to the estate of a feepayer or other person liable for the fee.",
    "(B) Received, withheld, destroyed, mutilated, or falsified a book, document, or record, or made any false statement, relating to the estate or financial condition of the feepayer or other person liable for the fee.",
    "(2) The feepayer fails to comply with any of the terms and conditions relative to the offer.",
    "(j) A person who, in connection with an offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined not more than fifty thousand dollars ($50,000) or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:",
    "(1) Conceals from an officer or employee of this state property belonging to the estate of a feepayer or other person liable in respect of the fee.",
    "(2) Receives, withholds, destroys, mutilates, or falsifies a book, document, or record, or makes a false statement, relating to the estate or financial condition of the feepayer or other person liable in respect of the fee.",
    "(k) For purposes of this section, “person” means the feepayer, a member of the feepayer’s family, a corporation, agent, fiduciary, or representative of, or another individual or entity acting on behalf of, the feepayer, or another corporation or entity owned or controlled by the feepayer, directly or indirectly, or that owns or controls the feepayer, directly or indirectly.",
    "(l) This section shall become operative on January 1, 2028."]
  -- CA:55332.5@RTC55332.5.2022474107
  | .ca55332x5v2022474107 =>
    ["(a) Beginning on January 1, 2007, the director of the department, or their delegates, may compromise any final fee liability.",
    "(b) For purposes of this section, “a final fee liability” means any final fee liability arising under Part 30 (commencing with Section 55001), or related interest, additions to fees, penalties, or other amounts assessed under this part.",
    "(c) (1) Offers in compromise shall be considered only for liabilities that were generated from a business that has been discontinued or transferred, where the feepayer making the offer no longer has a controlling interest or association with the transferred business or has a controlling interest or association with a similar type of business as the transferred or discontinued business.",
    "(2) Notwithstanding paragraph (1), a qualified final fee liability may be compromised regardless of whether the business has been discontinued or transferred or whether the feepayer has a controlling interest or association with a similar type of business as the transferred or discontinued business. All other provisions of this section that apply to a final fee liability shall also apply to a qualified final fee liability, and a compromise shall not be made under this subdivision unless all other requirements of this section are met. For purposes of this subdivision, a “qualified final fee liability” means that part of a final fee liability, including related interest, additions to fees, penalties, or other amounts assessed under this part, arising from a transaction or transactions in which the department finds no evidence that the feepayer collected the fee from the purchaser or other person and which was determined against the feepayer under Article 2 (commencing with Section 55061) or Article 3 (commencing with Section 55081) of Chapter 3.",
    "(3) A qualified final fee liability may not be compromised with any of the following:",
    "(A) A feepayer who previously received a compromise under paragraph (2) for a liability, or a part thereof, arising from a transaction or transactions that are substantially similar to the transaction or transactions attributable to the liability for which the feepayer is making the offer.",
    "(B) A business that was transferred by a feepayer who previously received a compromise under paragraph (2) and who has a controlling interest or association with the transferred business, when the liability for which the offer is made is attributable to a transaction or transactions substantially similar to the transaction or transactions for which the feepayer’s liability was previously compromised.",
    "(C) A business in which a feepayer who previously received a compromise under paragraph (2) has a controlling interest or association with a similar type of business for which the feepayer received the compromise, when the liability of the business making the offer arose from a transaction or transactions substantially similar to the transaction or transactions for which the feepayer’s liability was previously compromised.",
    "(d) The department may, in its discretion, enter into a written agreement that permits the feepayer to pay the compromise in installments for a period not exceeding one year. The agreement may provide that such installments shall be paid by electronic funds transfers or any other means to facilitate the payment of each installment.",
    "(e) A feepayer that has received a compromise under paragraph (2) of subdivision (c) may be required to enter into any collateral agreement that is deemed necessary for the protection of the interests of the state. A collateral agreement may include a provision that allows the department to reestablish the liability, or any portion thereof, if the feepayer has sufficient annual income during the succeeding five-year period. The department shall establish criteria for determining “sufficient annual income” for purposes of this subdivision.",
    "(f) A feepayer that has received a compromise under paragraph (2) of subdivision (c) shall file and pay by the due date all subsequently required returns for a five-year period from the date the liability is compromised, or until the feepayer is no longer required to file returns, whichever period is earlier.",
    "(g) Offers in compromise shall not be considered where the feepayer has been convicted of felony tax evasion under this part during the liability period.",
    "(h) For amounts to be compromised under this section, the following conditions shall exist:",
    "(1) The feepayer shall establish that:",
    "(A) The amount offered in payment is the most that can be expected to be paid or collected from the feepayer’s present assets or income.",
    "(B) The feepayer does not have reasonable prospects of acquiring increased income or assets that would enable the feepayer to satisfy a greater amount of the liability than the amount offered, within a reasonable period of time.",
    "(2) The department shall have determined that acceptance of the compromise is in the best interest of the state.",
    "(i) A determination by the department that it would not be in the best interest of the state to accept an offer in compromise in satisfaction of a final fee liability shall not be subject to administrative appeal or judicial review.",
    "(j) (1) Offers for liabilities with a fraud or evasion penalty shall require a minimum offer of the unpaid fee and fraud or evasion penalty.",
    "(2) The minimum offer may be waived if it can be shown that the feepayer making the offer was not the person responsible for perpetrating the fraud or evasion. This authorization to waive only applies to partnership accounts where the intent to commit fraud or evasion can be clearly attributed to a partner of the feepayer.",
    "(k) When an offer in compromise is either accepted or rejected, or the terms and conditions of a compromise agreement are fulfilled, the department shall notify the feepayer in writing. In the event an offer is rejected, the amount posted will either be applied to the liability or refunded, at the discretion of the feepayer.",
    "(l) When more than one feepayer is liable for the debt, such as with spouses or partnerships or other business combinations, including, but not limited to, feepayers who are liable through dual determination or successor’s liability, the acceptance of an offer in compromise from one liable feepayer shall reduce the amount of the liability of the other feepayers by the amount of the accepted offer.",
    "(m) Whenever a compromise of fees or penalties or total fees and penalties in excess of five hundred dollars ($500) is approved, there shall be placed on file for at least one year in the office of the director of the department a public record with respect to that compromise. The public record shall include all of the following information:",
    "(1) The name of the feepayer.",
    "(2) The amount of unpaid fees and related penalties, additions to fees, interest, or other amounts involved.",
    "(3) The amount offered.",
    "(4) A summary of the reason why the compromise is in the best interest of the state.",
    "The public record shall not include any information that relates to any trade secrets, patent, process, style of work, apparatus, business secret, or organizational structure, that if disclosed, would adversely affect the feepayer or violate the confidentiality provisions of Section 55381. A list shall not be prepared and releases shall not be distributed by the department in connection with these statements.",
    "(n) A compromise made under this section may be rescinded, all compromised liabilities may be reestablished, without regard to any statute of limitations that otherwise may be applicable, and no portion of the amount offered in compromise refunded, if either of the following occurs:",
    "(1) The department determines that a person did any of the following acts regarding the making of the offer:",
    "(A) Concealed from the department property belonging to the estate of a feepayer or other person liable for the fee.",
    "(B) Received, withheld, destroyed, mutilated, or falsified a book, document, or record or made a false statement, relating to the estate or financial condition of the feepayer or other person liable for the fee.",
    "(2) The feepayer fails to comply with any of the terms and conditions relative to the offer.",
    "(o) A person who, in connection with an offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined not more than fifty thousand dollars ($50,000) or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:",
    "(1) Conceals from an officer or employee of this state property belonging to the estate of a feepayer or other person liable in respect of the fee.",
    "(2) Receives, withholds, destroys, mutilates, or falsifies a book, document, or record, or makes a false statement, relating to the estate or financial condition of the feepayer or other person liable in respect of the fee.",
    "(p) For purposes of this section, “person” means the feepayer, a member of the feepayer’s family, a corporation, agent, fiduciary, or representative of, or another individual or entity acting on behalf of, the feepayer, or another corporation or entity owned or controlled by the feepayer, directly or indirectly, or that owns or controls the feepayer, directly or indirectly.",
    "(q) This section shall remain in effect only until January 1, 2028, and as of that date is repealed."]
  -- CA:55332.5@RTC55332.5.2022474108
  | .ca55332x5v2022474108 =>
    ["(a) The director of the department, or their delegates, may compromise any final fee liability.",
    "(b) For purposes of this section, “a final fee liability” means any final fee liability arising under Part 30 (commencing with Section 55001), or related interest, additions to fees, penalties, or other amounts assessed under this part.",
    "(c) Offers in compromise shall be considered only for liabilities that were generated from a business that has been discontinued or transferred, where the feepayer making the offer no longer has a controlling interest or association with the transferred business or has a controlling interest or association with a similar type of business as the transferred or discontinued business.",
    "(d) Offers in compromise shall not be considered where the feepayer has been convicted of felony tax evasion under this part during the liability period.",
    "(e) For amounts to be compromised under this section, the following conditions shall exist:",
    "(1) The feepayer shall establish that:",
    "(A) The amount offered in payment is the most that can be expected to be paid or collected from the feepayer’s present assets or income.",
    "(B) The feepayer does not have reasonable prospects of acquiring increased income or assets that would enable the feepayer to satisfy a greater amount of the liability than the amount offered, within a reasonable period of time.",
    "(2) The department shall have determined that acceptance of the compromise is in the best interest of the state.",
    "(f) A determination by the department that it would not be in the best interest of the state to accept an offer in compromise in satisfaction of a final fee liability shall not be subject to administrative appeal or judicial review.",
    "(g) (1) Offers for liabilities with a fraud or evasion penalty shall require a minimum offer of the unpaid fee and fraud or evasion penalty.",
    "(2) The minimum offer may be waived if it can be shown that the feepayer making the offer was not the person responsible for perpetrating the fraud or evasion. This authorization to waive only applies to partnership accounts where the intent to commit fraud or evasion can be clearly attributed to a partner of the feepayer.",
    "(h) When an offer in compromise is either accepted or rejected, or the terms and conditions of a compromise agreement are fulfilled, the department shall notify the feepayer in writing. In the event an offer is rejected, the amount posted will either be applied to the liability or refunded, at the discretion of the feepayer.",
    "(i) When more than one feepayer is liable for the debt, such as with spouses or partnerships or other business combinations, including, but not limited to, feepayers who are liable through dual determination or successor’s liability, the acceptance of an offer in compromise from one liable feepayer shall reduce the amount of the liability of the other feepayers by the amount of the accepted offer.",
    "(j) Whenever a compromise of fees or penalties or total fees and penalties in excess of five hundred dollars ($500) is approved, there shall be placed on file for at least one year in the office of the director of the department a public record with respect to that compromise. The public record shall include all of the following information:",
    "(1) The name of the feepayer.",
    "(2) The amount of unpaid fees and related penalties, additions to fees, interest, or other amounts involved.",
    "(3) The amount offered.",
    "(4) A summary of the reason why the compromise is in the best interest of the state.",
    "The public record shall not include any information that relates to any trade secrets, patent, process, style of work, apparatus, business secret, or organizational structure, that if disclosed, would adversely affect the feepayer or violate the confidentiality provisions of Section 55381. A list shall not be prepared and releases shall not be distributed by the department in connection with these statements.",
    "(k) A compromise made under this section may be rescinded, all compromised liabilities may be reestablished, without regard to any statute of limitations that otherwise may be applicable, and no portion of the amount offered in compromise refunded, if either of the following occurs:",
    "(1) The department determines that a person did any of the following acts regarding the making of the offer:",
    "(A) Concealed from the department property belonging to the estate of a feepayer or other person liable for the fee.",
    "(B) Received, withheld, destroyed, mutilated, or falsified a book, document, or record, or made any false statement, relating to the estate or financial condition of the feepayer or other person liable for the fee.",
    "(2) The feepayer fails to comply with any of the terms and conditions relative to the offer.",
    "(l) A person who, in connection with an offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined not more than fifty thousand dollars ($50,000) or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:",
    "(1) Conceals from an officer or employee of this state property belonging to the estate of a feepayer or other person liable in respect of the fee.",
    "(2) Receives, withholds, destroys, mutilates, or falsifies a book, document, or record, or makes a false statement, relating to the estate or financial condition of the feepayer or other person liable in respect of the fee.",
    "(m) For purposes of this section, “person” means the feepayer, a member of the feepayer’s family, a corporation, agent, fiduciary, or representative of, or another individual or entity acting on behalf of, the feepayer, or another corporation or entity owned or controlled by the feepayer, directly or indirectly, or that owns or controls the feepayer, directly or indirectly.",
    "(n) This section shall become operative on January 1, 2028."]
  -- CA:60637@RTC60637.2022474117
  | .ca60637v2022474117 =>
    ["(a) Beginning on January 1, 2007, the director of the department, or their delegates, may compromise any final tax liability.",
    "(b) For purposes of this section, “a final tax liability” means any final tax liability arising under Part 31 (commencing with Section 60001), or related interest, additions to tax, penalties, or other amounts assessed under this part.",
    "(c) (1) Offers in compromise shall be considered only for liabilities that were generated from a business that has been discontinued or transferred, where the taxpayer making the offer no longer has a controlling interest or association with the transferred business or has a controlling interest or association with a similar type of business as the transferred or discontinued business.",
    "(2) Notwithstanding paragraph (1), a qualified final tax liability may be compromised regardless of whether the business has been discontinued or transferred or whether the taxpayer has a controlling interest or association with a similar type of business as the transferred or discontinued business. All other provisions of this section that apply to a final tax liability shall also apply to a qualified final tax liability, and a compromise shall not be made under this subdivision unless all other requirements of this section are met. For purposes of this subdivision, a “qualified final tax liability” means any of the following:",
    "(A) That part of a final tax liability, including related interest, additions to tax, penalties, or other amounts assessed under this part, arising from a transaction or transactions in which the department finds no evidence that the supplier collected diesel fuel tax reimbursement from the purchaser or other person and which was determined by the department against the taxpayer under Article 2 (commencing with Section 60301), Article 3 (commencing with Section 60310), Article 5 (commencing with Section 60350), or Article 6 (commencing with Section 60360) of Chapter 6.",
    "(B) A final tax liability, including related interest, additions to tax, penalties, or other amounts assessed under this part, arising under Article 6 (commencing with Section 60471) of Chapter 7.",
    "(C) That part of a final tax liability for diesel fuel tax, including related interest, additions to tax, penalties, or other amounts assessed under this part, determined under Article 2 (commencing with Section 60301), Article 3 (commencing with Section 60310), Article 5 (commencing with Section 60350), and Article 6 (commencing with Section 60360) of Chapter 6 against an exempt bus operator, government entity, or qualified highway vehicle operator who used dyed diesel fuel on the highway.",
    "(3) A qualified final tax liability may not be compromised with any of the following:",
    "(A) A taxpayer who previously received a compromise under paragraph (2) for a liability, or a part thereof, arising from a transaction or transactions that are substantially similar to the transaction or transactions attributable to the liability for which the taxpayer is making the offer.",
    "(B) A business that was transferred by a taxpayer who previously received a compromise under paragraph (2) and who has a controlling interest or association with the transferred business, when the liability for which the offer is made is attributable to a transaction or transactions substantially similar to the transaction or transactions for which the taxpayer’s liability was previously compromised.",
    "(C) A business in which a taxpayer who previously received a compromise under paragraph (2) has a controlling interest or association with a similar type of business for which the taxpayer received the compromise, when the liability of the business making the offer arose from a transaction or transactions substantially similar to the transaction or transactions for which the taxpayer’s liability was previously compromised.",
    "(d) The department may, in its discretion, enter into a written agreement that permits the taxpayer to pay the compromise in installments for a period not exceeding one year. The agreement may provide that such installments shall be paid by electronic funds transfers or any other means to facilitate the payment of each installment.",
    "(e) A taxpayer that has received a compromise under paragraph (2) of subdivision (c) may be required to enter into any collateral agreement that is deemed necessary for the protection of the interests of the state. A collateral agreement may include a provision that allows the department to reestablish the liability, or any portion thereof, if the taxpayer has sufficient annual income during the succeeding five-year period. The department shall establish criteria for determining “sufficient annual income” for purposes of this subdivision.",
    "(f) A taxpayer that has received a compromise under paragraph (2) of subdivision (c) shall file and pay by the due date all subsequently required returns for a five-year period from the date the liability is compromised, or until the taxpayer is no longer required to file returns, whichever period is earlier.",
    "(g) Offers in compromise shall not be considered where the taxpayer has been convicted of felony tax evasion under this part during the liability period.",
    "(h) For amounts to be compromised under this section, the following conditions shall exist:",
    "(1) The taxpayer shall establish that:",
    "(A) The amount offered in payment is the most that can be expected to be paid or collected from the taxpayer’s present assets or income.",
    "(B) The taxpayer does not have reasonable prospects of acquiring increased income or assets that would enable the taxpayer to satisfy a greater amount of the liability than the amount offered, within a reasonable period of time.",
    "(2) The department shall have determined that acceptance of the compromise is in the best interest of the state.",
    "(i) A determination by the department that it would not be in the best interest of the state to accept an offer in compromise in satisfaction of a final tax liability shall not be subject to administrative appeal or judicial review.",
    "(j) (1) Offers for liabilities with a fraud or evasion penalty shall require a minimum offer of the unpaid tax and fraud or evasion penalty.",
    "(2) The minimum offer may be waived if it can be shown that the taxpayer making the offer was not the person responsible for perpetrating the fraud or evasion. This authorization to waive only applies to partnership accounts where the intent to commit fraud or evasion can be clearly attributed to a partner of the taxpayer.",
    "(k) When an offer in compromise is either accepted or rejected, or the terms and conditions of a compromise agreement are fulfilled, the department shall notify the taxpayer in writing. In the event an offer is rejected, the amount posted will either be applied to the liability or refunded, at the discretion of the taxpayer.",
    "(l) When more than one taxpayer is liable for the debt, such as with spouses or partnerships or other business combinations, including, but not limited to, taxpayers who are liable through dual determination or successor’s liability, the acceptance of an offer in compromise from one liable taxpayer shall reduce the amount of the liability of the other taxpayers by the amount of the accepted offer.",
    "(m) Whenever a compromise of tax or penalties or total tax and penalties in excess of five hundred dollars ($500) is approved, there shall be placed on file for at least one year in the office of the director of the department a public record with respect to that compromise. The public record shall include all of the following information:",
    "(1) The name of the taxpayer.",
    "(2) The amount of unpaid tax and related penalties, additions to tax, interest, or other amounts involved.",
    "(3) The amount offered.",
    "(4) A summary of the reason why the compromise is in the best interest of the state.",
    "The public record shall not include any information that relates to any trade secrets, patent, process, style of work, apparatus, business secret, or organizational structure, that if disclosed, would adversely affect the taxpayer or violate the confidentiality provisions of Section 60609. A list shall not be prepared and releases shall not be distributed by the department in connection with these statements.",
    "(n) A compromise made under this section may be rescinded, all compromised liabilities may be reestablished, without regard to any statute of limitations that otherwise may be applicable, and no portion of the amount offered in compromise refunded, if either of the following occurs:",
    "(1) The department determines that a person did any of the following acts regarding the making of the offer:",
    "(A) Concealed from the department property belonging to the estate of a taxpayer or other person liable for the tax.",
    "(B) Received, withheld, destroyed, mutilated, or falsified a book, document, or record or made a false statement, relating to the estate or financial condition of the taxpayer or other person liable for the tax.",
    "(2) The taxpayer fails to comply with any of the terms and conditions relative to the offer.",
    "(o) A person who, in connection with an offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined not more than fifty thousand dollars ($50,000) or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:",
    "(1) Conceals from an officer or employee of this state property belonging to the estate of a taxpayer or other person liable in respect of the tax.",
    "(2) Receives, withholds, destroys, mutilates, or falsifies a book, document, or record, or makes a false statement, relating to the estate or financial condition of the taxpayer or other person liable in respect of the tax.",
    "(p) For purposes of this section, “person” means the taxpayer, a member of the taxpayer’s family, a corporation, agent, fiduciary, or representative of, or another individual or entity acting on behalf of, the taxpayer, or another corporation or entity owned or controlled by the taxpayer, directly or indirectly, or that owns or controls the taxpayer, directly or indirectly.",
    "(q) This section shall remain in effect only until January 1, 2028, and as of that date is repealed."]
  -- CA:60637@RTC60637.2022474118
  | .ca60637v2022474118 =>
    ["(a) The director of the department, or their delegates, may compromise any final tax liability.",
    "(b) For purposes of this section, “a final tax liability” means any final tax liability arising under Part 31 (commencing with Section 60001), or related interest, additions to tax, penalties, or other amounts assessed under this part.",
    "(c) Offers in compromise shall be considered only for liabilities that were generated from a business that has been discontinued or transferred, where the taxpayer making the offer no longer has a controlling interest or association with the transferred business or has a controlling interest or association with a similar type of business as the transferred or discontinued business.",
    "(d) Offers in compromise shall not be considered where the taxpayer has been convicted of felony tax evasion under this part during the liability period.",
    "(e) For amounts to be compromised under this section, the following conditions shall exist:",
    "(1) The taxpayer shall establish that:",
    "(A) The amount offered in payment is the most that can be expected to be paid or collected from the taxpayer’s present assets or income.",
    "(B) The taxpayer does not have reasonable prospects of acquiring increased income or assets that would enable the taxpayer to satisfy a greater amount of the liability than the amount offered, within a reasonable period of time.",
    "(2) The department shall have determined that acceptance of the compromise is in the best interest of the state.",
    "(f) A determination by the department that it would not be in the best interest of the state to accept an offer in compromise in satisfaction of a final tax liability shall not be subject to administrative appeal or judicial review.",
    "(g) (1) Offers for liabilities with a fraud or evasion penalty shall require a minimum offer of the unpaid tax and fraud or evasion penalty.",
    "(2) The minimum offer may be waived if it can be shown that the taxpayer making the offer was not the person responsible for perpetrating the fraud or evasion. This authorization to waive only applies to partnership accounts where the intent to commit fraud or evasion can be clearly attributed to a partner of the taxpayer.",
    "(h) When an offer in compromise is either accepted or rejected, or the terms and conditions of a compromise agreement are fulfilled, the department shall notify the taxpayer in writing. In the event an offer is rejected, the amount posted will either be applied to the liability or refunded, at the discretion of the taxpayer.",
    "(i) When more than one taxpayer is liable for the debt, such as with spouses or partnerships or other business combinations, including, but not limited to, taxpayers who are liable through dual determination or successor’s liability, the acceptance of an offer in compromise from one liable taxpayer shall reduce the amount of the liability of the other taxpayers by the amount of the accepted offer.",
    "(j) Whenever a compromise of tax or penalties or total tax and penalties in excess of five hundred dollars ($500) is approved, there shall be placed on file for at least one year in the office of the director of the department a public record with respect to that compromise. The public record shall include all of the following information:",
    "(1) The name of the taxpayer.",
    "(2) The amount of unpaid tax and related penalties, additions to tax, interest, or other amounts involved.",
    "(3) The amount offered.",
    "(4) A summary of the reason why the compromise is in the best interest of the state.",
    "The public record shall not include any information that relates to any trade secrets, patent, process, style of work, apparatus, business secret, or organizational structure, that if disclosed, would adversely affect the taxpayer or violate the confidentiality provisions of Section 60609. A list shall not be prepared and releases shall not be distributed by the department in connection with these statements.",
    "(k) A compromise made under this section may be rescinded, all compromised liabilities may be reestablished, without regard to any statute of limitations that otherwise may be applicable, and no portion of the amount offered in compromise refunded, if either of the following occurs:",
    "(1) The department determines that any person did any of the following acts regarding the making of the offer:",
    "(A) Concealed from the department property belonging to the estate of a taxpayer or other person liable for the tax.",
    "(B) Received, withheld, destroyed, mutilated, or falsified a book, document, or record, or made any false statement, relating to the estate or financial condition of the taxpayer or other person liable for the tax.",
    "(2) The taxpayer fails to comply with any of the terms and conditions relative to the offer.",
    "(l) A person who, in connection with an offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined not more than fifty thousand dollars ($50,000) or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:",
    "(1) Conceals from an officer or employee of this state property belonging to the estate of a taxpayer or other person liable in respect of the tax.",
    "(2) Receives, withholds, destroys, mutilates, or falsifies a book, document, or record, or makes a false statement, relating to the estate or financial condition of the taxpayer or other person liable in respect of the tax.",
    "(m) For purposes of this section, “person” means the taxpayer, a member of the taxpayer’s family, a corporation, agent, fiduciary, or representative of, or another individual or entity acting on behalf of, the taxpayer, or another corporation or entity owned or controlled by the taxpayer, directly or indirectly, or that owns or controls the taxpayer, directly or indirectly.",
    "(n) This section shall become operative on January 1, 2028."]
  -- CA:7093.6@RTC7093.6.202247410
  | .ca7093x6v202247410 =>
    ["(a) Beginning January 1, 2003, the director of the department, or their delegates, may compromise any final tax liability.",
    "(b) For purposes of this section, “a final tax liability” means any final tax liability arising under Part 1 (commencing with Section 6001), Part 1.5 (commencing with Section 7200), Part 1.6 (commencing with Section 7251), and Part 1.7 (commencing with Section 7280) or related interest, additions to tax, penalties, or other amounts assessed under this part.",
    "(c) (1) Offers in compromise shall be considered only for liabilities that were generated from a business that has been discontinued or transferred, where the taxpayer making the offer no longer has a controlling interest or association with the transferred business or has a controlling interest or association with a similar type of business as the transferred or discontinued business.",
    "(2) Notwithstanding paragraph (1), a qualified final tax liability may be compromised regardless of whether the business has been discontinued or transferred or whether the taxpayer has a controlling interest or association with a similar type of business as the transferred or discontinued business. All other provisions of this section that apply to a final tax liability shall also apply to a qualified final tax liability, and a compromise shall not be made under this subdivision unless all other requirements of this section are met. For purposes of this subdivision, a “qualified final tax liability” means any of the following:",
    "(A) That part of a final tax liability, including related interest, additions to tax, penalties, or other amounts assessed under this part, arising from a transaction or transactions in which the department finds no evidence that the taxpayer collected sales tax reimbursement or use tax from the purchaser or other person and which was determined against the taxpayer under Article 2 (commencing with Section 6481), Article 3 (commencing with Section 6511), and Article 5 (commencing with Section 6561) of Chapter 5.",
    "(B) A final tax liability, including related interest, additions to tax, penalties, or other amounts assessed under this part, arising under Article 7 (commencing with Section 6811) of Chapter 6.",
    "(C) That part of a final tax liability for use tax, including related interest, additions to tax, penalties, or other amounts assessed under this part, determined under Article 2 (commencing with Section 6481), Article 3 (commencing with Section 6511), and Article 5 (commencing with Section 6561) of Chapter 5, against a taxpayer who is a consumer that is not required to hold a permit under Section 6066.",
    "(3) A qualified final tax liability may not be compromised with any of the following:",
    "(A) A taxpayer who previously received a compromise under paragraph (2) for a liability, or a part thereof, arising from a transaction or transactions that are substantially similar to the transaction or transactions attributable to the liability for which the taxpayer is making the offer.",
    "(B) A business that was transferred by a taxpayer who previously received a compromise under paragraph (2) and who has a controlling interest or association with the transferred business, when the liability for which the offer is made is attributable to a transaction or transactions substantially similar to the transaction or transactions for which the taxpayer’s liability was previously compromised.",
    "(C) A business in which a taxpayer who previously received a compromise under paragraph (2) has a controlling interest or association with a similar type of business for which the taxpayer received the compromise, when the liability of the business making the offer arose from a transaction or transactions substantially similar to the transaction or transactions for which the taxpayer’s liability was previously compromised.",
    "(d) The department may, in its discretion, enter into a written agreement that permits the taxpayer to pay the compromise in installments for a period not exceeding one year. The agreement may provide that the installments shall be paid by electronic funds transfers or any other means to facilitate the payment of each installment.",
    "(e) A taxpayer that has received a compromise under paragraph (2) of subdivision (c) may be required to enter into any collateral agreement that is deemed necessary for the protection of the interests of the state. A collateral agreement may include a provision that allows the department to reestablish the liability, or any portion thereof, if the taxpayer has sufficient annual income during the succeeding five-year period. The department shall establish criteria for determining “sufficient annual income” for purposes of this subdivision.",
    "(f) A taxpayer that has received a compromise under paragraph (2) of subdivision (c) shall file and pay by the due date all subsequently required sales and use tax returns for a five-year period from the date the liability is compromised, or until the taxpayer is no longer required to file sales and use tax returns, whichever period is earlier.",
    "(g) For amounts to be compromised under this section, the following conditions shall exist:",
    "(1) The taxpayer shall establish that:",
    "(A) The amount offered in payment is the most that can be expected to be paid or collected from the taxpayer’s present assets or income.",
    "(B) The taxpayer does not have reasonable prospects of acquiring increased income or assets that would enable the taxpayer to satisfy a greater amount of the liability than the amount offered, within a reasonable period of time.",
    "(2) The department shall have determined that acceptance of the compromise is in the best interest of the state.",
    "(h) A determination by the department that it would not be in the best interest of the state to accept an offer in compromise in satisfaction of a final tax liability shall not be subject to administrative appeal or judicial review.",
    "(i) When an offer in compromise is either accepted or rejected, or the terms and conditions of a compromise agreement are fulfilled, the department shall notify the taxpayer in writing. In the event an offer is rejected, the amount posted will either be applied to the liability or refunded, at the discretion of the taxpayer.",
    "(j) When more than one taxpayer is liable for the debt, such as with spouses or partnerships or other business combinations, the acceptance of an offer in compromise from one liable taxpayer shall not relieve the other taxpayers from paying the entire liability. However, the amount of the liability shall be reduced by the amount of the accepted offer.",
    "(k) Whenever a compromise of tax or penalties or total tax and penalties in excess of five hundred dollars ($500) is approved, there shall be placed on file for at least one year in the office of the director of the department a public record with respect to that compromise. The public record shall include all of the following information:",
    "(1) The name of the taxpayer.",
    "(2) The amount of unpaid tax and related penalties, additions to tax, interest, or other amounts involved.",
    "(3) The amount offered.",
    "(4) A summary of the reason why the compromise is in the best interest of the state.",
    "The public record shall not include any information that relates to any trade secrets, patent, process, style of work, apparatus, business secret, or organizational structure, that if disclosed, would adversely affect the taxpayer or violate the confidentiality provisions of Section 7056. A list shall not be prepared and releases shall not be distributed by the department in connection with these statements.",
    "(l) A compromise made under this section may be rescinded, all compromised liabilities may be reestablished (without regard to any statute of limitations that otherwise may be applicable), and no portion of the amount offered in compromise refunded, if either of the following occurs:",
    "(1) The department determines that a person did any of the following acts regarding the making of the offer:",
    "(A) Concealed from the department property belonging to the estate of a taxpayer or other person liable for the tax.",
    "(B) Received, withheld, destroyed, mutilated, or falsified a book, document, or record, or made a false statement, relating to the estate or financial condition of the taxpayer or other person liable for the tax.",
    "(2) The taxpayer fails to comply with any of the terms and conditions relative to the offer.",
    "(m) A person who, in connection with an offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined not more than fifty thousand dollars ($50,000) or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:",
    "(1) Conceals from an officer or employee of this state property belonging to the estate of a taxpayer or other person liable in respect of the tax.",
    "(2) Receives, withholds, destroys, mutilates, or falsifies a book, document, or record, or makes a false statement, relating to the estate or financial condition of the taxpayer or other person liable in respect of the tax.",
    "(n) For purposes of this section, “person” means the taxpayer, a member of the taxpayer’s family, a corporation, agent, fiduciary, or representative of, or another individual or entity acting on behalf of, the taxpayer, or another corporation or entity owned or controlled by the taxpayer, directly or indirectly, or that owns or controls the taxpayer, directly or indirectly.",
    "(o) This section shall remain in effect only until January 1, 2028, and as of that date is repealed."]
  -- CA:7093.6@RTC7093.6.202247411
  | .ca7093x6v202247411 =>
    ["(a) The director of the department, or their delegates, may compromise any final tax liability.",
    "(b) For purposes of this section, “a final tax liability” means any final tax liability arising under Part 1 (commencing with Section 6001), Part 1.5 (commencing with Section 7200), Part 1.6 (commencing with Section 7251), and Part 1.7 (commencing with Section 7280) or related interest, additions to tax, penalties, or other amounts assessed under this part.",
    "(c) Offers in compromise shall be considered only for liabilities that were generated from a business that has been discontinued or transferred, where the taxpayer making the offer no longer has a controlling interest or association with the transferred business or has a controlling interest or association with a similar type of business as the transferred or discontinued business.",
    "(d) For amounts to be compromised under this section, the following conditions shall exist:",
    "(1) The taxpayer shall establish that:",
    "(A) The amount offered in payment is the most that can be expected to be paid or collected from the taxpayer’s present assets or income.",
    "(B) The taxpayer does not have reasonable prospects of acquiring increased income or assets that would enable the taxpayer to satisfy a greater amount of the liability than the amount offered, within a reasonable period of time.",
    "(2) The department shall have determined that acceptance of the compromise is in the best interest of the state.",
    "(e) A determination by the department that it would not be in the best interest of the state to accept an offer in compromise in satisfaction of a final tax liability shall not be subject to administrative appeal or judicial review.",
    "(f) When an offer in compromise is either accepted or rejected, or the terms and conditions of a compromise agreement are fulfilled, the department shall notify the taxpayer in writing. In the event an offer is rejected, the amount posted will either be applied to the liability or refunded, at the discretion of the taxpayer.",
    "(g) When more than one taxpayer is liable for the debt, such as with spouses or partnerships or other business combinations, the acceptance of an offer in compromise from one liable taxpayer shall not relieve the other taxpayers from paying the entire liability. However, the amount of the liability shall be reduced by the amount of the accepted offer.",
    "(h) Whenever a compromise of tax or penalties or total tax and penalties in excess of five hundred dollars ($500) is approved, there shall be placed on file for at least one year in the office of the director of the department a public record with respect to that compromise. The public record shall include all of the following information:",
    "(1) The name of the taxpayer.",
    "(2) The amount of unpaid tax and related penalties, additions to tax, interest, or other amounts involved.",
    "(3) The amount offered.",
    "(4) A summary of the reason why the compromise is in the best interest of the state.",
    "The public record shall not include any information that relates to trade secrets, patent, process, style of work, apparatus, business secret, or organizational structure, that if disclosed, would adversely affect the taxpayer or violate the confidentiality provisions of Section 7056. No list shall be prepared and no releases distributed by the department in connection with these statements.",
    "(i) A compromise made under this section may be rescinded, all compromised liabilities may be reestablished (without regard to any statute of limitations that otherwise may be applicable), and no portion of the amount offered in compromise refunded, if either of the following occurs:",
    "(1) The department determines that a person did any of the following acts regarding the making of the offer:",
    "(A) Concealed from the department property belonging to the estate of a taxpayer or other person liable for the tax.",
    "(B) Received, withheld, destroyed, mutilated, or falsified a book, document, or record, or made a false statement, relating to the estate or financial condition of the taxpayer or other person liable for the tax.",
    "(2) The taxpayer fails to comply with any of the terms and conditions relative to the offer.",
    "(j) A person who, in connection with an offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined not more than fifty thousand dollars ($50,000) or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:",
    "(1) Conceals from an officer or employee of this state property belonging to the estate of a taxpayer or other person liable in respect of the tax.",
    "(2) Receives, withholds, destroys, mutilates, or falsifies a book, document, or record, or makes a false statement, relating to the estate or financial condition of the taxpayer or other person liable in respect of the tax.",
    "(k) For purposes of this section, “person” means the taxpayer, a member of the taxpayer’s family, a corporation, agent, fiduciary, or representative of, or another individual or entity acting on behalf of, the taxpayer, or another corporation or entity owned or controlled by the taxpayer, directly or indirectly, or that owns or controls the taxpayer, directly or indirectly.",
    "(l) This section shall become operative on January 1, 2028."]
  -- CA:9278@RTC9278.202247425
  | .ca9278v202247425 =>
    ["(a) Beginning January 1, 2003, the director of the department, or their delegates, may compromise any final tax liability.",
    "(b) For purposes of this section, “a final tax liability” means any final tax liability arising under Part 3 (commencing with Section 8601), or related interest, additions to tax, penalties, or other amounts assessed under this part.",
    "(c) (1) Offers in compromise shall be considered only for liabilities that were generated from a business that has been discontinued or transferred, where the taxpayer making the offer no longer has a controlling interest or association with the transferred business or has a controlling interest or association with a similar type of business as the transferred or discontinued business.",
    "(2) Notwithstanding paragraph (1), a qualified final tax liability may be compromised regardless of whether the business has been discontinued or transferred or whether the taxpayer has a controlling interest or association with a similar type of business as the transferred or discontinued business. All other provisions of this section that apply to a final tax liability shall also apply to a qualified final tax liability, and a compromise shall not be made under this subdivision unless all other requirements of this section are met. For purposes of this subdivision, a “qualified final tax liability” means either of the following:",
    "(A) That part of a final tax liability, including related interest, additions to tax, penalties or other amounts assessed under this part, arising from a transaction or transactions in which the department finds no evidence that the vendor collected use fuel tax reimbursement from the purchaser or other person and which was determined against the vendor under Article 2 (commencing with Section 8776), Article 3 (commencing with Section 8801), or Article 5 (commencing with Section 8851) of Chapter 4.",
    "(B) A final tax liability, including related interest, additions to tax, penalties or other amounts assessed under this part, arising under Article 4.5 (commencing with Section 9021) of Chapter 5.",
    "(3) A qualified final tax liability may not be compromised with any of the following:",
    "(A) A taxpayer who previously received a compromise under paragraph (2) for a liability, or a part thereof, arising from a transaction or transactions that are substantially similar to the transaction or transactions attributable to the liability for which the taxpayer is making the offer.",
    "(B) A business that was transferred by a taxpayer who previously received a compromise under paragraph (2) and who has a controlling interest or association with the transferred business, when the liability for which the offer is made is attributable to a transaction or transactions substantially similar to the transaction or transactions for which the taxpayer’s liability was previously compromised.",
    "(C) A business in which a taxpayer who previously received a compromise under paragraph (2) has a controlling interest or association with a similar type of business for which the taxpayer received the compromise, when the liability of the business making the offer arose from a transaction or transactions substantially similar to the transaction or transactions for which the taxpayer’s liability was previously compromised.",
    "(d) The department may, in its discretion, enter into a written agreement that permits the taxpayer to pay the compromise in installments for a period not exceeding one year. The agreement may provide that the installments shall be paid by electronic funds transfers or any other means to facilitate the payment of each installment.",
    "(e) A taxpayer that has received a compromise under paragraph (2) of subdivision (c) may be required to enter into any collateral agreement that is deemed necessary for the protection of the interests of the state. A collateral agreement may include a provision that allows the department to reestablish the liability, or any portion thereof, if the taxpayer has sufficient annual income during the succeeding five-year period. The department shall establish criteria for determining “sufficient annual income” for purposes of this subdivision.",
    "(f) A taxpayer that has received a compromise under paragraph (2) of subdivision (c) shall file and pay by the due date all subsequently required use fuel tax returns for a five-year period from the date the liability is compromised, or until the taxpayer is no longer required to file use fuel tax returns, whichever period is earlier.",
    "(g) For amounts to be compromised under this section, the following conditions shall exist:",
    "(1) The taxpayer shall establish that:",
    "(A) The amount offered in payment is the most that can be expected to be paid or collected from the taxpayer’s present assets or income.",
    "(B) The taxpayer does not have reasonable prospects of acquiring increased income or assets that would enable the taxpayer to satisfy a greater amount of the liability than the amount offered, within a reasonable period of time.",
    "(2) The department shall have determined that acceptance of the compromise is in the best interest of the state.",
    "(h) A determination by the department that it would not be in the best interest of the state to accept an offer in compromise in satisfaction of a final tax liability shall not be subject to administrative appeal or judicial review.",
    "(i) When an offer in compromise is either accepted or rejected, or the terms and conditions of a compromise agreement are fulfilled, the department shall notify the taxpayer in writing. In the event an offer is rejected, the amount posted will either be applied to the liability or refunded, at the discretion of the taxpayer.",
    "(j) When more than one taxpayer is liable for the debt, such as with spouses or partnerships or other business combinations, the acceptance of an offer in compromise from one liable taxpayer shall not relieve the other taxpayers from paying the entire liability. However, the amount of the liability shall be reduced by the amount of the accepted offer.",
    "(k) Whenever a compromise of tax or penalties or total tax and penalties in excess of five hundred dollars ($500) is approved, there shall be placed on file for at least one year in the office of the director of the department a public record with respect to that compromise. The public record shall include all of the following information:",
    "(1) The name of the taxpayer.",
    "(2) The amount of unpaid tax and related penalties, additions to tax, interest, or other amounts involved.",
    "(3) The amount offered.",
    "(4) A summary of the reason why the compromise is in the best interest of the state.",
    "The public record shall not include any information that relates to any trade secrets, patent, process, style of work, apparatus, business secret, or organizational structure, that if disclosed, would adversely affect the taxpayer or violate the confidentiality provisions of Section 9255. A list shall not be prepared and releases shall not be distributed by the department in connection with these statements.",
    "(l) A compromise made under this section may be rescinded, all compromised liabilities may be reestablished (without regard to any statute of limitations that otherwise may be applicable), and no portion of the amount offered in compromise refunded, if either of the following occurs:",
    "(1) The department determines that a person did any of the following acts regarding the making of the offer:",
    "(A) Concealed from the department property belonging to the estate of a taxpayer or other person liable for the tax.",
    "(B) Received, withheld, destroyed, mutilated, or falsified a book, document, or record, or made a false statement, relating to the estate or financial condition of the taxpayer or other person liable for the tax.",
    "(2) The taxpayer fails to comply with any of the terms and conditions relative to the offer.",
    "(m) A person who, in connection with an offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined not more than fifty thousand dollars ($50,000) or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:",
    "(1) Conceals from an officer or employee of this state property belonging to the estate of a taxpayer or other person liable in respect of the tax.",
    "(2) Receives, withholds, destroys, mutilates, or falsifies a book, document, or record, or makes a false statement, relating to the estate or financial condition of the taxpayer or other person liable in respect of the tax.",
    "(n) For purposes of this section, “person” means the taxpayer, a member of the taxpayer’s family, a corporation, agent, fiduciary, or representative of, or another individual or entity acting on behalf of, the taxpayer, or another corporation or entity owned or controlled by the taxpayer, directly or indirectly, or that owns or controls the taxpayer, directly or indirectly.",
    "(o) This section shall remain in effect only until January 1, 2028, and as of that date is repealed."]
  -- CA:9278@RTC9278.202247426
  | .ca9278v202247426 =>
    ["(a) The director of the department, or their delegates, may compromise any final tax liability.",
    "(b) For purposes of this section, “a final tax liability” means any final tax liability arising under Part 3 (commencing with Section 8601), or related interest, additions to tax, penalties, or other amounts assessed under this part.",
    "(c) Offers in compromise shall be considered only for liabilities that were generated from a business that has been discontinued or transferred, where the taxpayer making the offer no longer has a controlling interest or association with the transferred business or has a controlling interest or association with a similar type of business as the transferred or discontinued business.",
    "(d) For amounts to be compromised under this section, the following conditions shall exist:",
    "(1) The taxpayer shall establish that:",
    "(A) The amount offered in payment is the most that can be expected to be paid or collected from the taxpayer’s present assets or income.",
    "(B) The taxpayer does not have reasonable prospects of acquiring increased income or assets that would enable the taxpayer to satisfy a greater amount of the liability than the amount offered, within a reasonable period of time.",
    "(2) The department shall have determined that acceptance of the compromise is in the best interest of the state.",
    "(e) A determination by the department that it would not be in the best interest of the state to accept an offer in compromise in satisfaction of a final tax liability shall not be subject to administrative appeal or judicial review.",
    "(f) When an offer in compromise is either accepted or rejected, or the terms and conditions of a compromise agreement are fulfilled, the department shall notify the taxpayer in writing. In the event an offer is rejected, the amount posted will either be applied to the liability or refunded, at the discretion of the taxpayer.",
    "(g) When more than one taxpayer is liable for the debt, such as with spouses or partnerships or other business combinations, the acceptance of an offer in compromise from one liable taxpayer shall not relieve the other taxpayers from paying the entire liability. However, the amount of the liability shall be reduced by the amount of the accepted offer.",
    "(h) Whenever a compromise of tax or penalties or total tax and penalties in excess of five hundred dollars ($500) is approved, there shall be placed on file for at least one year in the office of the director of the department a public record with respect to that compromise. The public record shall include all of the following information:",
    "(1) The name of the taxpayer.",
    "(2) The amount of unpaid tax and related penalties, additions to tax, interest, or other amounts involved.",
    "(3) The amount offered.",
    "(4) A summary of the reason why the compromise is in the best interest of the state.",
    "The public record shall not include any information that relates to any trade secrets, patent, process, style of work, apparatus, business secret, or organizational structure, that if disclosed, would adversely affect the taxpayer or violate the confidentiality provisions of Section 9255. No list shall be prepared and no releases distributed by the department in connection with these statements.",
    "(i) A compromise made under this section may be rescinded, all compromised liabilities may be reestablished (without regard to any statute of limitations that otherwise may be applicable), and no portion of the amount offered in compromise refunded, if either of the following occurs:",
    "(1) The department determines that a person did any of the following acts regarding the making of the offer:",
    "(A) Concealed from the department property belonging to the estate of a taxpayer or other person liable for the tax.",
    "(B) Received, withheld, destroyed, mutilated, or falsified a book, document, or record, or made a false statement, relating to the estate or financial condition of the taxpayer or other person liable for the tax.",
    "(2) The taxpayer fails to comply with any of the terms and conditions relative to the offer.",
    "(j) A person who, in connection with an offer or compromise under this section, or offer of that compromise to enter into that agreement, willfully does either of the following shall be guilty of a felony and, upon conviction, shall be fined not more than fifty thousand dollars ($50,000) or imprisoned pursuant to subdivision (h) of Section 1170 of the Penal Code, or both, together with the costs of investigation and prosecution:",
    "(1) Conceals from an officer or employee of this state property belonging to the estate of a taxpayer or other person liable in respect of the tax.",
    "(2) Receives, withholds, destroys, mutilates, or falsifies a book, document, or record, or makes a false statement, relating to the estate or financial condition of the taxpayer or other person liable in respect of the tax.",
    "(k) For purposes of this section, “person” means the taxpayer, a member of the taxpayer’s family, a corporation, agent, fiduciary, or representative of, or another individual or entity acting on behalf of, the taxpayer, or another corporation or entity owned or controlled by the taxpayer, directly or indirectly, or that owns or controls the taxpayer, directly or indirectly.",
    "(l) This section shall become operative on January 1, 2028."]
  -- CA:19321@RTC19321.19933126
  | .ca19321 =>
    ["A refund claim upon which action has become final shall not thereafter be considered a refund claim within the meaning of Section 19306 except to the extent it has been allowed."]
  -- CA:19323@RTC19323.199993124
  | .ca19323 =>
    ["(a) If the Franchise Tax Board disallows any claim for refund, it shall notify the taxpayer accordingly and provide an explanation for the disallowance.",
    "(b) The amendments made by the act adding this subdivision shall apply to disallowances after the 180th day after the effective date of the act adding this subdivision."]
  -- CA:19324@RTC19324.19933126
  | .ca19324 =>
    ["(a) Except as provided in subdivision (b), at the expiration of 90 days from the mailing of the notice, the Franchise Tax Board’s action upon the claim is final unless within the 90-day period the taxpayer appeals in writing from the action of the Franchise Tax Board to the board.",
    "(b) If within the period set forth in Section 19384 for filing a suit for refund the Franchise Tax Board receives information which it determines clearly establishes that a disallowed claim should have been allowed, in whole or in part, the Franchise Tax Board shall credit the amount of the overpayment against any taxes due from the taxpayer under this part and the balance shall be refunded to the taxpayer."]
  -- CA:19331@RTC19331.19933126
  | .ca19331 =>
    ["If the Franchise Tax Board fails to mail notice of action on any refund claim within six months after the claim is filed, the taxpayer may prior to mailing of notice of action on the refund claim consider the claim disallowed and appeal to the board. For substitution of the 120-day period for the six-month period contained in this section in a Title 11 case, see Section 505(a)(2) of Title 11 of the United States Code."]
  -- CA:19333@RTC19333.19933126
  | .ca19333 =>
    ["The board shall hear and determine the appeal and thereafter shall forthwith notify the taxpayer and the Franchise Tax Board of its determination and the reasons therefor."]
  -- CA:19334@RTC19334.19933126
  | .ca19334 =>
    ["The determination of the board is final upon the expiration of 30 days from the date of the determination unless within the 30-day period, the taxpayer or Franchise Tax Board files a petition for rehearing with the board. In that event the determination becomes final upon the expiration of 30 days from the date the board issues its opinion on the petition."]
  -- CA:19342@RTC19342.19933126
  | .ca19342 =>
    ["If the Franchise Tax Board disallows interest on any claim for refund, it shall notify the taxpayer accordingly."]
  -- CA:19343@RTC19343.19933126
  | .ca19343 =>
    ["At the expiration of 90 days from the mailing of the notice specified in Section 19342, the Franchise Tax Board’s action upon the disallowance of the interest shall be final unless within the 90-day period, the taxpayer appeals in writing from the action of the Franchise Tax Board to the board."]
  -- CA:19345@RTC19345.19933126
  | .ca19345 =>
    ["The board shall hear and determine the same and thereafter shall forthwith notify the taxpayer and the Franchise Tax Board of its determination and the reasons therefor."]
  -- CA:19346@RTC19346.19933126
  | .ca19346 =>
    ["The determination is final upon the expiration of 30 days from the date of the determination unless within the 30-day period, the taxpayer or Franchise Tax Board files a petition for rehearing with the board. In that event the determination becomes final upon the expiration of 30 days from the date the board issues its opinion upon the petition."]
  -- CA:19332@RTC19332.19933126
  | .ca19332 =>
    ["Two copies of the appeal and two copies of any supporting documents shall be addressed and mailed to the State Board of Equalization at Sacramento, California. Upon receipt of the appeal, the board shall provide one copy of the appeal and one copy of any supporting documents to the Franchise Tax Board at Sacramento, California."]
  -- CA:19344@RTC19344.19933126
  | .ca19344 =>
    ["Two copies of the appeal and two copies of any supporting documents shall be addressed and mailed to the State Board of Equalization at Sacramento, California. Upon receipt of the appeal, the board shall provide one copy of the appeal and one copy of any supporting documents to the Franchise Tax Board at Sacramento, California."]
  -- CA:19335@RTC19335.19933126
  | .ca19335 =>
    ["If, with or after the filing of a protest or an appeal to the State Board of Equalization pursuant to Article 3 (commencing with Section 19031) of Chapter 4, a taxpayer pays the tax protested before the Franchise Tax Board acts upon the protest, or the board upon the appeal, the Franchise Tax Board or board shall treat the protest or the appeal as a claim for refund or an appeal from the denial of a claim for refund filed under this article."]
  -- CA:19347@RTC19347.19996052
  | .ca19347 =>
    ["Within 90 days after the mailing of the notice of the Franchise Tax Board’s action disallowing interest upon any refund claim, or, in the case of an appeal to the board from the disallowance of interest on any refund claim, within the 90 days after the board’s determination (including the issuance of a decision, opinion, or dismissal) of the appeal becomes final pursuant to Section 19346, the taxpayer may bring an action against the Franchise Tax Board on the grounds set forth for interest in the claim for the recovery of the interest."]
  -- CA:19348@RTC19348.19933126
  | .ca19348 =>
    ["If the Franchise Tax Board fails to mail notice of action of disallowance of interest on any refund claim within six months after the interest was claimed, the taxpayer may, prior to mailing notice of action of disallowance of interest on the refund claim, consider the interest disallowed and bring an action against the Franchise Tax Board on the grounds set forth for interest in the claim for the recovery of the interest."]
  -- CA:19382@RTC19382.19933126
  | .ca19382 =>
    ["Except as provided in Section 19385, after payment of the tax and denial by the Franchise Tax Board of a claim for refund, any taxpayer claiming that the tax computed and assessed is void in whole or in part may bring an action, upon the grounds set forth in that claim for refund, against the Franchise Tax Board for the recovery of the whole or any part of the amount paid."]
  -- CA:19384@RTC19384.19996053
  | .ca19384 =>
    ["The action provided by Section 19382 shall be filed within four years from the last date prescribed for filing the return or within one year from the date the tax was paid, or within 90 days after (a) notice of action by the Franchise Tax Board upon any claim for refund, or (b) the determination (including the issuance of a decision, opinion, or dismissal) by the State Board of Equalization on an appeal from the action of the Franchise Tax Board on a claim for refund becomes final pursuant to Section 19334, whichever period expires the later."]
  -- CA:19385@RTC19385.19933126
  | .ca19385 =>
    ["If the Franchise Tax Board fails to mail notice of action on any refund claim within six months after the claim was filed, the taxpayer may, prior to mailing of notice of action on the refund claim, consider the claim disallowed and bring an action against the Franchise Tax Board on the grounds set forth in the claim for the recovery of the whole or any part of the amount claimed as an overpayment. For substitution of the 120-day period for the six-month period contained in this section in a Title 11 case, see Section 505(a)(2) of Title 11 of the United States Code."]
  -- CA:19390@RTC19390.19933126
  | .ca19390 =>
    ["Failure to begin an action within the time specified in this article shall be a bar against the recovery of taxes."]
  -- CA:19383@RTC19383.19933126
  | .ca19383 =>
    ["The credit of an overpayment of any tax in satisfaction of any tax liability shall, for the purpose of any suit for refund of the tax liability so satisfied, be deemed to be a payment in respect of the tax liability at the time the credit is allowed."]
  -- CA:19387@RTC19387.19933126
  | .ca19387 =>
    ["Whenever an action is commenced against the Franchise Tax Board under this article, a copy of the complaint and the summons shall be served upon the Franchise Tax Board or the executive officer. A second copy of the complaint and the summons shall be furnished to the Franchise Tax Board, but this requirement is not jurisdictional."]
  -- CA:19388@RTC19388.19933126
  | .ca19388 =>
    ["Any action against the Franchise Tax Board under this article shall be commenced and tried in any city or city and county in which the Attorney General maintains an office."]
  -- CA:19389@RTC19389.19933126
  | .ca19389 =>
    ["The Attorney General or the counsel for the Franchise Tax Board of California shall defend the action."]
  -- CA:19381@RTC19381.19933126
  | .ca19381 =>
    ["No injunction or writ of mandate or other legal or equitable process shall issue in any suit, action, or proceeding in any court against this state or against any officer of this state to prevent or enjoin the assessment or collection of any tax under this part; provided, however, that any individual after protesting a notice or notices of deficiency assessment issued because of his or her alleged residence in this state and after appealing from the action of the Franchise Tax Board to the State Board of Equalization, may within 60 days after the action of the State Board of Equalization becomes final commence an action, on the grounds set forth in his or her protest, in the Superior Court of the County of Sacramento, in the County of Los Angeles or in the City and County of San Francisco against the Franchise Tax Board to determine the fact of his or her residence in this state during the year or years set forth in the notice or notices of deficiency assessment. No tax based solely upon the residence of such an individual shall be collected from that individual until 60 days after the action of the State Board of Equalization becomes final and, if he or she commences an action pursuant to this section, during the pendency of the action, other than by way of or under the jeopardy assessment provisions of this part."]
  -- CA:19301@RTC19301.199760535
  | .ca19301 =>
    ["(a) If the Franchise Tax Board or the board, as the case may be, finds that there has been an overpayment of any liability imposed under Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part by a taxpayer for any year for any reason, the amount of the overpayment may be credited against any amount then due from the taxpayer and the balance shall be refunded to the taxpayer.",
    "(b) In the case of a joint return filed under Section 18521, the amount of the overpayment may be credited against the amount then due from both taxpayers and the balance shall be refunded to both taxpayers in the names under which the return was paid.",
    "(c) In the case of a corporation, the balance shall be refunded to the taxpayer or its successor through reorganization, merger, or consolidation, or to its shareholders upon dissolution."]
  -- CA:19302@RTC19302.199472635
  | .ca19302 =>
    ["If the Franchise Tax Board determines that the taxpayer paid an amount not required to be paid under this part, the Franchise Tax Board shall set forth that fact in its records and may either credit the amount on any amounts then due and payable under this part from the taxpayer by whom the amount was paid or refund the amount or the balance to the taxpayer or the taxpayer’s successors, administrators, or executors."]
  -- CA:19392@RTC19392.199760537
  | .ca19392 =>
    ["If judgment is rendered against the Franchise Tax Board, the amount thereof shall first be credited against any taxes and interest due from the taxpayer and the remainder refunded to the taxpayer or his or her trust or estate, or in the case of a corporation, its successor through reorganization, merger, or consolidation, or its stockholders upon dissolution, by the Treasurer on warrants drawn by the Controller."]
  -- CA:19431@RTC19431.19933126
  | .ca19431 =>
    ["If a tax has been illegally levied against a taxpayer, the Franchise Tax Board shall set forth on its records the reasons therefor and thereafter shall authorize the cancellation of the tax."]
  -- CA:19303@RTC19303.2006901
  | .ca19303 =>
    ["The Franchise Tax Board shall revise returns required to be filed pursuant to Article 1 (commencing with Section 18501) of Chapter 2 of Part 10.2 of Division 2 to allow a taxpayer, who is an individual, to designate more than one account at financial institutions for direct deposit of the taxpayer’s refund."]
  -- CA:19304@RTC19304.20257221
  | .ca19304 =>
    ["(a) The Franchise Tax Board shall revise taxpayer form instructions, for returns required to be filed, pursuant to Article 1 (commencing with Section 18501) of Chapter 2, to include information about the ability of a taxpayer to directly deposit a portion of the refund into the Golden State Scholarshare College Savings Trust or into the California ABLE Program Trust.",
    "(b) The Scholarshare Investment Board shall provide the Franchise Tax Board with a description of the Golden State Scholarshare College Savings Trust on or before a specified date provided by the Franchise Tax Board. The length of the description shall be five lines or less.",
    "(c) The California ABLE Act Board shall provide the Franchise Tax Board with a description of the California ABLE Program Trust on or before a specified date provided by the Franchise Tax Board. The length of the description shall be five lines or less.",
    "(d) The Franchise Tax Board shall revise the taxpayer form instructions in the most cost-effective manner.",
    "(e) For purposes of this section, “Golden State Scholarshare College Savings Trust” has the meaning set forth in subdivision (e) of Section 69980 of the Education Code.",
    "(f) For purposes of this section, “California ABLE Program Trust” has the meaning set forth in Section 4875 of the Welfare and Institutions Code."]
  -- CA:19002@RTC19002.2025735
  | .ca19002 =>
    ["(a) The amount withheld under Article 5 (commencing with Section 18661) of Chapter 2 or Section 13020 of the Unemployment Insurance Code during any calendar year shall be allowed to the recipient of the income as a credit against the tax for the taxable year with respect to which the amount was withheld.",
    "(b) In the case of a partnership, limited liability company classified as a partnership for California income tax purposes, or S corporation filing a group return as agent for electing nonresident partners or shareholders in accordance with Section 18535, for purposes of this part, the amount withheld under Article 5 (commencing with Section 18661) of Chapter 2 during any taxable year shall be allowed as a credit attributable to the partnership, limited liability company, or S corporation on the group return for the taxable year with respect to which that amount was withheld.",
    "(c) (1) For purposes of Section 19306, any tax actually deducted and withheld during any calendar year under Article 5 (commencing with Section 18661) of Chapter 2 or Section 13020 of the Unemployment Insurance Code shall, in respect of the recipient of the income, be deemed to have been paid on the last day prescribed for filing the return under Article 1 (commencing with Section 18501) or Article 2 (commencing with Section 18601) of Chapter 2 (without regard to any extension of time for filing the return), with respect to which the tax is allowable as a credit under subdivision (a) or (b).",
    "(2) For purposes of Sections 19306 and 19340, any amount paid as estimated tax under Section 19025 or 19136 of this code or Section 13043 of the Unemployment Insurance Code for any taxable year shall be deemed to have been paid on the last day prescribed for filing the return under Article 1 (commencing with Section 18501) or Article 2 (commencing with Section 18601) of Chapter 2 (without regard to any extension of time for filing the return).",
    "(d) Notwithstanding subdivision (b) or (c), for purposes of Section 19306 with respect to any tax deducted and withheld under Article 5 (commencing with Section 18661) of Chapter 2 or Section 13020 of the Unemployment Insurance Code both of the following shall apply:",
    "(1) If a return is filed before the due date for that return, the return shall be considered filed on the due date.",
    "(2) If a tax with respect to an amount paid is paid before the due date for that return, the tax shall be considered paid on the due date.",
    "(e) If any overpayment of income tax is claimed as a credit against estimated tax for the succeeding taxable year, that amount shall be considered as a payment of estimated tax in accordance with Section 19007, for the succeeding taxable year, and no claim for credit or refund of the overpayment shall be allowed for the taxable year in which the overpayment arises.",
    "(f) In the case of a nonresident alien electing to file in a group return pursuant to Section 18537, the amount withheld under Article 5 (commencing with Section 18661) of Chapter 2 or Section 13020 of the Unemployment Insurance Code during any calendar year shall be allowed to the recipient of the income as a credit against the tax for the taxable year with respect to which the amount was withheld."]
  -- CA:19007@RTC19007.19933126
  | .ca19007 =>
    ["Payment of the estimated tax, or any installment thereof, shall be considered payment on account of the taxes imposed under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) for the taxable year."]
  -- CA:19307@RTC19307.19933126
  | .ca19307 =>
    ["For purposes of Section 19306, a return filed within four years from the last day prescribed for filing the return showing a credit allowable by Section 19002 or estimated tax paid pursuant to Section 19023, 19024, or 19136 in excess of the tax due, shall be considered a claim for refund of the excess if the amount thereof is more than one dollar ($1). No refund of tax withheld or estimated tax paid shall be allowed to an employee or taxpayer who fails to file a return for the taxable year in respect of which the tax withheld or estimated tax was allowable as a credit."]
  -- CA:19354@RTC19354.20023747
  | .ca19354 =>
    ["If the amount allowable as a credit under Section 19002 (relating to credit for tax withheld) and the amount, if any, allowable as a refundable tax credit (including the Child and Dependent Care Credit allowable under Section 17052.6) exceeds the tax imposed by Part 10 (commencing with Section 17001), against which the credits are allowable, the amount of the excess shall be considered an overpayment."]
  -- CA:19362@RTC19362.19933126
  | .ca19362 =>
    ["The Franchise Tax Board is authorized to prescribe regulations providing for the crediting against the estimated tax for any taxable year of the amount determined by the taxpayer or the Franchise Tax Board to be an overpayment of the tax for a preceding taxable year."]
  -- CA:19363@RTC19363.200086234
  | .ca19363 =>
    ["Credits or refunds of overpayments of estimated tax shall be made by the Franchise Tax Board as provided in this article. Any amount paid as estimated tax for any taxable year shall be deemed to have been paid on the last day prescribed for filing the return for the taxable year (determined without regard to any extension of time for filing the return)."]
  -- CA:19364@RTC19364.200086235
  | .ca19364 =>
    ["If any overpayment of tax is claimed as a credit against estimated tax for the succeeding taxable year, that amount shall be considered as payment of the tax for the succeeding year (whether or not claimed as a credit in the return of estimated tax for that succeeding year), and no claim for credit or refund of that overpayment shall be allowed for the taxable year in which the overpayment arises."]
  -- CA:19066@RTC19066.19933126
  | .ca19066 =>
    ["(a) For the purposes of Sections 19057, 19058, and 19065, a return of tax imposed under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) except a return required by Article 5 (commencing with Section 18661) of Chapter 2 (relating to withholding), filed before the last day prescribed by law for filing (determined without regard to any extension of time for filing the return), shall be considered as filed on that day. For purposes of Section 19306, payment of any portion of the tax made before the last day prescribed for the payment of the tax shall be considered made on the last day.",
    "(b) For purposes of this section, if a return required by Article 5 (commencing with Section 18661) of Chapter 2 (relating to withholding) or a return of tax imposed by Section 13020 of the Unemployment Insurance Code (relating to withholding tax on wages), for any period ending with or within a calendar year is filed before April 15 of the succeeding calendar year, that return shall be considered filed on April 15 of that calendar year."]
  -- CA:19351@RTC19351.19933126
  | .ca19351 =>
    ["The provisions of Section 19066, which are applicable in determining the period of limitation on credit or refund, shall be applicable in determining the date of payment for purposes of Sections 19340, 19341, 19363, and 19391."]
  -- CA:19355@RTC19355.19933126
  | .ca19355 =>
    ["Any action of the Franchise Tax Board in refunding the excess of tax withheld under Section 18662 or 18666 or estimated tax paid pursuant to Section 19136 or any action of the Employment Development Department in refunding to the employer the excess tax withheld under Section 13020 of the Unemployment Insurance Code shall not constitute a determination of the correctness of the return of the taxpayer for purposes of this part."]
  -- CA:19361@RTC19361.19933126
  | .ca19361 =>
    ["In the case of an overpayment of tax imposed by Section 18662 or 18666, refund or credit shall be made to the employer or to the withholding agent, as the case may be, only to the extent that the amount of the overpayment was not deducted and withheld by the employer or withholding agent. No interest shall be allowed on the overpayment."]
  -- CA:19365@RTC19365.20023532
  | .ca19365 =>
    ["(a) (1) A corporation electing to be treated as an “S corporation” for a taxable year beginning in 2002 under Chapter 4.5 (commencing with Section 23800) of Part 11 may file an application for the transfer of an overpayment with respect to payments of estimated tax for taxable years beginning in 2002 to the personal income tax accounts of its shareholders. An application under this subdivision shall not constitute a claim for credit or refund.",
    "(2) An application under this subdivision shall be verified in the manner prescribed by Section 18621 in the case of the taxpayer, and shall be filed in the manner and form prescribed by the Franchise Tax Board. The application shall set forth all of the following:",
    "(A) The amount the “S corporation” estimates as its tax liability under this part for the taxable year, which shall not be less than the greater of 11/2 percent of its net income or the applicable minimum franchise tax.",
    "(B) The amount and date of the estimated tax paid during the taxable year.",
    "(C) For each shareholder affected, his or her name, social security account number, address, and percentage of ownership, and any changes in that percentage of ownership for the S corporation’s taxable year, the amount of each overpayment to be transferred, and the date the amount was paid.",
    "(D) Any other information for purposes of carrying out this section as may be required by the Franchise Tax Board.",
    "(b) (1) Within a period of 45 days from the date on which an application for a transfer is filed under subdivision (a), the Franchise Tax Board shall make, to the extent it deems practicable in that period, a limited examination of the application to discover omissions and errors therein, and shall determine the final amount of the transfers upon the basis of the application and the examination, except that the Franchise Tax Board may disallow, without further action, any application which it finds contains material omissions or errors which it deems cannot be corrected within the 45-day period.",
    "(2) The Franchise Tax Board, within the 45-day period referred to in paragraph (1), may credit the amount of the overpayment against any liability on the part of the taxpayer under Part 11 (commencing with Section 23001).",
    "(3) In the event the amount available for transfer is less than requested by the taxpayer, the overpayment amount shall be allocated among the shareholders on a pro rata basis based on their percentage of ownership stated on the application.",
    "(4) For purposes of Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), and this part, the transferred amounts shall be treated as if they had been estimated tax payments paid by the respective shareholders on the date originally paid by the corporation.",
    "(5) No application under subdivision (a) shall be allowed unless the amount to be transferred equals or exceeds five hundred dollars ($500).",
    "(6) Each S corporation which files an application for transfer of overpayments under subdivision (a) shall furnish to each person who is a shareholder at any time during the taxable year a statement showing amounts and dates of the overpayments being transferred to that person’s personal income tax account."]
  -- CA:19393@RTC19393.20211144
  | .ca19393 =>
    ["(a) Except as provided in subdivision (b), for the purposes of the tax imposed under Chapter 2 (commencing with Section 23101) of Part 11, if any deduction, credit, or exclusion provided for in Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) is finally adjudged discriminatory against a national banking association contrary to Section 548 of Title 12 of the United States Code, or is for any reason finally adjudged invalid or discriminatory under the California Constitution, or the laws or the Constitution of the United States, the tax of the favored taxpayer shall be recomputed by the Franchise Tax Board for the taxable year in question, as of the time of allowance of the deduction, credit, or exclusion, by disallowing the deduction, credit, or exclusion, and any difference between the amount of the tax as recomputed and the amount of the tax as originally computed shall be subject to the provisions hereof relating to original computations.",
    "(b) Subdivision (a) shall not apply to a taxpayer for the invalidation of any provision of Section 17053.98, 17053.99, or 23698 amended or added by the act that added this subdivision."]
  -- CA:19394@RTC19394.20073813
  | .ca19394 =>
    ["If the fee provided under Section 17942 is finally adjudged to be discriminatory or unfairly apportioned under the California Constitution, or the laws or the Constitution of the United States, the fee of a disfavored taxpayer that files, or has filed, a timely claim for refund within the period allowed by this part asserting discrimination or unfair apportionment shall be recomputed by the Franchise Tax Board for the taxable year in question, as of the time of allowance of the recomputation, only to the extent necessary to remedy the discrimination or unfair apportionment that is not otherwise relieved by Section 19393 and the amount of the fee, as originally computed, shall be subject to the provisions hereof relating to original computations."]
  -- CA:19306@RTC19306.200154312
  | .ca19306 =>
    ["(a) No credit or refund shall be allowed or made after a period ending four years from the date the return was filed (if filed within the time prescribed by Section 18567 or 18604, whichever is applicable), four years from the last day prescribed for filing the return (determined without regard to any extension of time for filing the return), or after one year from the date of the overpayment, whichever period expires later, unless before the expiration of that period a claim therefor is filed by the taxpayer, or unless before the expiration of that period the Franchise Tax Board allows a credit, makes a refund, or mails a notice of proposed overpayment on a preprinted form prescribed by the Franchise Tax Board.",
    "(b) The amendments to this section by the act adding this subdivision shall be applied to all claims and refunds, without regard to taxable year, for which the statute of limitations has not expired on the date that this act takes effect."]
  -- CA:19316@RTC19316.200280715
  | .ca19316 =>
    ["(a) In the case of an individual taxpayer under the Personal Income Tax Law (Part 10 (commencing with Section 17001)), the running of any period specified in Section 19306, 19308, 19311, 19312, or 19313 shall be suspended during any period during which that individual taxpayer is “financially disabled” as defined in subdivision (b). The financial disability of an individual taxpayer shall be established in accordance with those procedures and requirements specified by the Franchise Tax Board.",
    "(b) (1) For purposes of this section, except as otherwise provided in paragraph (2), an individual taxpayer is “financially disabled” if that individual taxpayer is unable to manage his or her financial affairs by reason of a medically determinable physical or mental impairment that is either deemed to be a terminal impairment or is expected to last for a continuous period of not less than 12 months.",
    "(2) An individual taxpayer shall not be considered to be “financially disabled” for any period during which that individual’s spouse or any other person is legally authorized to act on that individual’s behalf in financial matters.",
    "(c) This section applies to periods of disability commencing before, on, or after the effective date of the act adding this section, but does not apply to any claim or refund that (without regard to this section) is barred by the operation or rule of law, including res judicata, as of the effective date of the act adding this section."]
  -- CA:19065@RTC19065.19933126
  | .ca19065 =>
    ["If any taxpayer agrees with the United States Commissioner of Internal Revenue for an extension or renewals thereof of the period for proposing and assessing deficiencies in federal income taxes for any year, the period for mailing a notice of a proposed deficiency shall be four years after the return was filed or six months after the date of the expiration of the agreed period for assessing deficiencies in the federal income tax, whichever period expires the later."]
  -- CA:19067@RTC19067.199993115
  | .ca19067 =>
    ["(a) Where before the expiration of the time prescribed for the mailing of a notice of a proposed deficiency assessment, the taxpayer consents in writing to an assessment after that time, the assessment may be made at any time prior to the expiration of the period agreed upon. The period agreed upon may be extended by subsequent agreements in writing made before the expiration of the period previously agreed upon.",
    "(b) The Franchise Tax Board shall notify the taxpayer of the taxpayer’s right to refuse to extend the expiration of the time prescribed for the mailing of a notice of a proposed deficiency assessment, or to limit that extension to a particular period of time, on each occasion when the taxpayer is requested to provide the taxpayer’s consent.",
    "(c) The amendments made by the act adding this subdivision shall apply to any request to extend the expiration of the time prescribed for the mailing of a notice of a proposed deficiency assessment made after December 31, 2000."]
  -- CA:19308@RTC19308.19933126
  | .ca19308 =>
    ["The period within which a claim for credit or refund may be filed, or credit or refund allowed or made if no claim is filed, shall be the period within which the Franchise Tax Board may mail a notice of proposed deficiency assessment under the same circumstances, if either of the following apply:",
    "(a) The taxpayer has, within the period prescribed in Section 19306, agreed in writing, under Article 3 (commencing with Section 19031) of Chapter 4, to extend the time within which the Franchise Tax Board may propose a deficiency assessment.",
    "(b) The taxpayer has agreed with the United States Commissioner of Internal Revenue for an extension (or renewals thereof) of the period for proposing and assessing deficiencies in federal income tax for any year."]
  -- CA:19309@RTC19309.19933126
  | .ca19309 =>
    ["Section 19306 shall apply to any claim filed, or credit or refund allowed or made, before the execution of an agreement pursuant to Section 19308."]
  -- CA:19063@RTC19063.19933126
  | .ca19063 =>
    ["(a) In the case of any tax imposed by Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) with respect to any person, the period for assessing a deficiency attributable to any partnership item of a federally registered partnership shall not expire before the later of the following:",
    "(1) The date which is five years after the date on which the partnership return of the federally registered partnership for the partnership taxable year in which the item arose was filed (or later, if the date prescribed for filing the return).",
    "(2) If the name or address of the person does not appear on the partnership return, the date which is one year after the date on which the information is furnished to the Franchise Tax Board in the manner and at the place as it may prescribe.",
    "(b) For purposes of this section, “partnership item” means both of the following:",
    "(1) Any item required to be taken into account for the partnership taxable year under any provision of subchapter K of Chapter 1 of Title 26 of the Internal Revenue Code to the extent that regulations prescribed by the Franchise Tax Board provide that for purposes of this part that item is more appropriately determined at the partnership level than at the partner level.",
    "(2) Any other item to the extent affected by an item described in paragraph (1).",
    "(c) The extensions referred to in subsection (c)(4) of Section 6501 of the Internal Revenue Code, insofar as they relate to partnership items, may, with respect to any person, be consented by either of the following:",
    "(1) Except to the extent the Franchise Tax Board is otherwise notified by the partnership, by a general partner of the partnership.",
    "(2) By any person authorized to do so by the partnership in writing.",
    "(d) For purposes of this section, “federally registered partnership” means, with respect to any partnership taxable year, any partnership for which either of the following apply:",
    "(1) Interests have been offered for sale at any time during that taxable year or a prior taxable year in any offering required to be registered with the Securities and Exchange Commission.",
    "(2) At any time during that taxable year or a prior taxable year, was subject to the annual reporting requirements of the Securities and Exchange Commission which relate to the protection of investors in the partnership."]
  -- CA:19313@RTC19313.19933126
  | .ca19313 =>
    ["(a) In the case of any tax imposed by Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) with respect to any person, the period for filing a claim for credit or refund of any overpayment attributable to any partnership item of a federally registered partnership shall not expire before the later of the following:",
    "(1) The date which is five years after the date prescribed by law (including extensions thereof) for filing the partnership return for the partnership taxable year in which the item arose.",
    "(2) If an agreement under Section 6501(c)(4) of the Internal Revenue Code of 1954 extending the period for the assessment of any deficiency attributable to the partnership item is made before the date specified in paragraph (1), the date six months after the expiration of the extension.",
    "In any case to which the preceding sentence applies, the amount of the credit or refund may exceed the portion of the tax paid within the period provided in Section 19306 or 19308, whichever is applicable.",
    "(b) For purposes of this subdivision, “partnership item” and “federally registered partnership” have the same meanings as when used in Section 19063."]
  -- CA:19312@RTC19312.19933126
  | .ca19312 =>
    ["Insofar as the claim for credit or refund relates to an overpayment on account of the deductibility, under Section 24348 of this code or Section 166 of the Internal Revenue Code, of a debt as one which became worthless, or a loss from worthlessness of a security under Section 24347 or 24348 of this code or Section 165(g) or 166 of the Internal Revenue Code, or an erroneous inclusion of an amount attributable to the recovery of a bad debt, prior tax or delinquency amount, under Section 111 of the Internal Revenue Code due to an adjustment of a bad debt deduction under Section 24348 of this code or Section 166 of the Internal Revenue Code, or a loss deduction from worthlessness of a security under Section 24347 of this code or Section 165(g) of the Internal Revenue Code, in lieu of the period of limitations prescribed in Section 19306, the period shall be seven years from the date prescribed by law for filing the return for the year with respect to which the claim is made."]
  -- CA:19350@RTC19350.19933126
  | .ca19350 =>
    ["If a credit or refund of any part of an overpayment would be barred under Section 19306, except for Section 19312, no interest shall be allowed or paid with respect to that part of the overpayment for any period beginning after the expiration of the period of limitation provided in Section 19306 for filing claim for credit or refund of that part of the overpayment and ending at the expiration of six months after the date on which the claim was filed or, in case no claim was filed and the overpayment was found by the board, ending at the time the appeal was filed with the board."]
  -- CA:19311.5@RTC19311.5.20083056
  | .ca19311x5 =>
    ["(a) If any taxes paid to another state result in an allowable credit under Section 18001, 18002, 18003, 18004, 18005, or 18006, a claim for credit or refund of an overpayment of income tax attributable to a credit allowable under any of these sections may be filed within one year from the date tax is paid to the other state or within the period provided in Section 19306, whichever period expires later.",
    "(b) This section shall apply to taxes paid to another state on or after January 1, 2009."]
  -- CA:19110@RTC19110.201650110
  | .ca19110 =>
    ["(a) When the correction of an erroneous inclusion or deduction of an item or items in the computation of income of a trust, estate, parent, or spouse for any year results in an overpayment for that year by the trust, estate, parent, or spouse, and also results in a deficiency for the same year for a grantor of the trust or beneficiary of the estate or trust, or child of the parent, or spouse of the child, or the spouse of the spouse, the overpayment, if the period within which credit for the overpayment may be allowed has not expired, shall be credited on the deficiency, if the period within which the deficiency may be proposed has not expired, and the balance, if any, shall be credited or refunded. No interest shall be assessed on the portion of the deficiency as is extinguished by the credit for the period of time subsequent to the date the overpayment was made.",
    "(b) When the correction of an erroneous inclusion or deduction of an item or items in the computation of income of a grantor of a trust, beneficiary of an estate or trust, a child, or spouse of the child, or a spouse for any year results in an overpayment for that year by the grantor, beneficiary, child, or spouse, and also results in a deficiency for the same year for the grantor’s or beneficiary’s trust, the beneficiary’s estate, the child’s parent, or spouse of the child, or the beneficiary’s spouse, the overpayment, if the period within which credit for the overpayment may be allowed has not expired, shall be credited on the deficiency, if the period within which the deficiency may be proposed has not expired, and the balance, if any, shall be credited or refunded. No interest shall be assessed on the portion of the deficiency as is extinguished by the credit for the period of time subsequent to the date the overpayment was made.",
    "(c) Subdivisions (a) and (b) are not intended, nor shall they be construed as a limitation on the Franchise Tax Board’s right to offset or recoup barred assessments against overpayments."]
  -- CA:19314@RTC19314.199472637
  | .ca19314 =>
    ["(a) Notwithstanding any statute of limitations otherwise provided for in this part, any overpayment due a taxpayer for any year, shall be allowed as an offset in computing any deficiency in tax, for the same or any other year, if the overpayment results from any of the following:",
    "(1) A transfer of items of income or deductions or both to or from another year for the same taxpayer.",
    "(2) A transfer of items of income or deductions or both for the same year for a related taxpayer described in Section 19110.",
    "(3) A transfer of items of income or deductions, or both, to or from another taxpayer for the same or different years if the items of income or deductions are transferred between affiliated taxpayers whose tax is determined under Chapter 17 (commencing with Section 25101) of Part 11.",
    "(b) The offset provided under subdivision (a) shall not be allowed after the expiration of seven years from the due date of the return or returns on which the overpayment is determined.",
    "(c) No refund shall be allowed under subdivision (a) unless before the period set forth in Section 19306 a claim therefor is filed by the taxpayer or unless before the expiration of that period the Franchise Tax Board has allowed a credit or made a refund."]
end TaxLaw.StateProcedureUrgentHearingLaw
