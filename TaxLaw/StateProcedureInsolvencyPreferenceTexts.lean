import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.StateProcedureInsolvencyPreferenceLaw
open Lean

inductive Code where
  | ca19253
  | ca30321
  | ca32386
  | ca38531
  | ca40157
  | ca41124
  | ca43446
  | ca45607
  | ca46462
  | ca50138
  | ca55207
  | ca6756
  | ca11596
  | ca38631
  | ca40121
  | ca41107
  | ca60581
  | ca6981
  | ca9196
  | ca32440
  | ca43491
  | ca45801
  | ca46551
  | ca50151
  | ca55281
  | ca8191
  | ca30421
  | ca30361
  | ca60521
  | ca46501
  | ca40111
  | ca11551
  | ca55221
  | ca41100
  | ca32401
  | ca38601
  | ca43451
  | ca45651
  | ca50139
  | ca8126
  | ca9151
  | ca6901
  | ca30361x5
  | ca43451x5
  | ca45651x5
  | ca46501x5
  | ca50139x5
  | ca60521x5
  | ca6901x5
  | ca8127x5
  | ca9151x5
  | ca55221x5
  | ca19322
  | ca6904
  | ca19322x1
  | ca11553
  | ca30178
  | ca30362
  | ca32402
  | ca38602
  | ca40112
  | ca41101
  | ca43452
  | ca45652
  | ca46502
  | ca50140
  | ca55222
  | ca60522
  | ca9152
  | ca6902
  | ca8128
  | ca30362x2
  | ca32402x3
  | ca40112x3
  | ca41101x3
  | ca43452x3
  | ca45652x3
  | ca46502x3
  | ca50140x3
  | ca55222x3
  | ca60522x3
  | ca6902x6
  | ca9152x3
  | ca19221
  | ca30322
  | ca32363
  | ca38532
  | ca40158
  | ca41124x1
  | ca43413
  | ca45451
  | ca46421
  | ca50123
  | ca55141
  | ca60445
  | ca7872
  | ca8996
  | ca6757
  | ca19222
  | ca32364
  | ca38525
  | ca43414
  | ca45452
  | ca46422
  | ca50124
  | ca55142
  | ca6740
  | ca30459x5
  | ca32475
  | ca40215
  | ca41175
  | ca43526
  | ca45871
  | ca46626
  | ca50156x15
  | ca55336
  | ca60633x2
  | ca9275
  | ca7097
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .ca19253 => "19253"
  | .ca30321 => "30321"
  | .ca32386 => "32386"
  | .ca38531 => "38531"
  | .ca40157 => "40157"
  | .ca41124 => "41124"
  | .ca43446 => "43446"
  | .ca45607 => "45607"
  | .ca46462 => "46462"
  | .ca50138 => "50138"
  | .ca55207 => "55207"
  | .ca6756 => "6756"
  | .ca11596 => "11596"
  | .ca38631 => "38631"
  | .ca40121 => "40121"
  | .ca41107 => "41107"
  | .ca60581 => "60581"
  | .ca6981 => "6981"
  | .ca9196 => "9196"
  | .ca32440 => "32440"
  | .ca43491 => "43491"
  | .ca45801 => "45801"
  | .ca46551 => "46551"
  | .ca50151 => "50151"
  | .ca55281 => "55281"
  | .ca8191 => "8191"
  | .ca30421 => "30421"
  | .ca30361 => "30361"
  | .ca60521 => "60521"
  | .ca46501 => "46501"
  | .ca40111 => "40111"
  | .ca11551 => "11551"
  | .ca55221 => "55221"
  | .ca41100 => "41100"
  | .ca32401 => "32401"
  | .ca38601 => "38601"
  | .ca43451 => "43451"
  | .ca45651 => "45651"
  | .ca50139 => "50139"
  | .ca8126 => "8126"
  | .ca9151 => "9151"
  | .ca6901 => "6901"
  | .ca30361x5 => "30361.5"
  | .ca43451x5 => "43451.5"
  | .ca45651x5 => "45651.5"
  | .ca46501x5 => "46501.5"
  | .ca50139x5 => "50139.5"
  | .ca60521x5 => "60521.5"
  | .ca6901x5 => "6901.5"
  | .ca8127x5 => "8127.5"
  | .ca9151x5 => "9151.5"
  | .ca55221x5 => "55221.5"
  | .ca19322 => "19322"
  | .ca6904 => "6904"
  | .ca19322x1 => "19322.1"
  | .ca11553 => "11553"
  | .ca30178 => "30178"
  | .ca30362 => "30362"
  | .ca32402 => "32402"
  | .ca38602 => "38602"
  | .ca40112 => "40112"
  | .ca41101 => "41101"
  | .ca43452 => "43452"
  | .ca45652 => "45652"
  | .ca46502 => "46502"
  | .ca50140 => "50140"
  | .ca55222 => "55222"
  | .ca60522 => "60522"
  | .ca9152 => "9152"
  | .ca6902 => "6902"
  | .ca8128 => "8128"
  | .ca30362x2 => "30362.2"
  | .ca32402x3 => "32402.3"
  | .ca40112x3 => "40112.3"
  | .ca41101x3 => "41101.3"
  | .ca43452x3 => "43452.3"
  | .ca45652x3 => "45652.3"
  | .ca46502x3 => "46502.3"
  | .ca50140x3 => "50140.3"
  | .ca55222x3 => "55222.3"
  | .ca60522x3 => "60522.3"
  | .ca6902x6 => "6902.6"
  | .ca9152x3 => "9152.3"
  | .ca19221 => "19221"
  | .ca30322 => "30322"
  | .ca32363 => "32363"
  | .ca38532 => "38532"
  | .ca40158 => "40158"
  | .ca41124x1 => "41124.1"
  | .ca43413 => "43413"
  | .ca45451 => "45451"
  | .ca46421 => "46421"
  | .ca50123 => "50123"
  | .ca55141 => "55141"
  | .ca60445 => "60445"
  | .ca7872 => "7872"
  | .ca8996 => "8996"
  | .ca6757 => "6757"
  | .ca19222 => "19222"
  | .ca32364 => "32364"
  | .ca38525 => "38525"
  | .ca43414 => "43414"
  | .ca45452 => "45452"
  | .ca46422 => "46422"
  | .ca50124 => "50124"
  | .ca55142 => "55142"
  | .ca6740 => "6740"
  | .ca30459x5 => "30459.5"
  | .ca32475 => "32475"
  | .ca40215 => "40215"
  | .ca41175 => "41175"
  | .ca43526 => "43526"
  | .ca45871 => "45871"
  | .ca46626 => "46626"
  | .ca50156x15 => "50156.15"
  | .ca55336 => "55336"
  | .ca60633x2 => "60633.2"
  | .ca9275 => "9275"
  | .ca7097 => "7097"

def Code.words : Code → List String
  -- CA:19253@RTC19253.19933126
  | .ca19253 =>
    ["The amounts required to be paid by any person under this part together with interest and penalties shall be satisfied first in any of the following cases:",
    "(a) Whenever the person is insolvent.",
    "(b) Whenever the person makes a voluntary assignment of assets.",
    "(c) Whenever the estate of the person in the hands of executors, administrators, or heirs is insufficient to pay all the debts due from the deceased.",
    "(d) Whenever the estate and effects of an absconding, concealed, or absent person required to pay any amount under this part are levied upon by process of law.",
    "This section does not give the state a preference over any lien or security interest which was recorded or perfected prior to the time when the state records or files its lien as provided in Section 7171 of the Government Code.",
    "The preference given to the state by this section shall be subordinate to the preferences given to claims for personal services by Sections 1204 and 1206 of the Code of Civil Procedure."]
  -- CA:30321@RTC30321.198060053
  | .ca30321 =>
    ["The amounts required to be paid by any person under this part together with interest and penalties shall be satisfied first in any of the following cases:",
    "(a) Whenever the person is insolvent.",
    "(b) Whenever the person makes a voluntary assignment of his assets.",
    "(c) Whenever the estate of the person in the hands of executors, administrators, or heirs is insufficient to pay all the debts due from the deceased.",
    "(d) Whenever the estate and effects of an absconding, concealed, or absent person required to pay any amount under this part are levied upon by process of law.",
    "This section does not give the state a preference over any lien or security interest which was recorded or perfected prior to the time when the state records or files its lien as provided in Section 7171 of the Government Code.",
    "The preference given to the state by this section shall be subordinate to the preferences given to claims for personal services by Sections 1204 and 1206 of the Code of Civil Procedure."]
  -- CA:32386@RTC32386.198060062
  | .ca32386 =>
    ["The amounts required to be paid by any person under this part together with interest and penalties shall be satisfied first in any of the following cases:",
    "(a) Whenever the person is insolvent.",
    "(b) Whenever the person makes a voluntary assignment of his assets.",
    "(c) Whenever the estate of the person in the hands of executors, administrators, or heirs is insufficient to pay all the debts due from the deceased.",
    "(d) Whenever the estate and effects of an absconding, concealed, or absent person required to pay any amount under this part are levied upon by process of law.",
    "This section does not give the state a preference over a lien or security interest which was recorded or perfected prior to the time when the state records or files its lien as provided in Section 7171 of the Government Code.",
    "The preference given to the state by this section is subordinate to the preferences given to claims for personal services by Sections 1204 and 1206 of the Code of Civil Procedure."]
  -- CA:38531@RTC38531.198060062.3
  | .ca38531 =>
    ["The amounts required to be paid by any person under this part together with interest and penalties shall be satisfied first in any of the following cases:",
    "(a) Whenever the person is insolvent.",
    "(b) Whenever the person makes a voluntary assignment of his assets.",
    "(c) Whenever the estate of the person in the hands of executors, administrators, or heirs is insufficient to pay all the debts due from the deceased.",
    "(d) Whenever the estate and effects of an absconding, concealed, or absent person required to pay any amount under this part are levied upon by process of law.",
    "This section does not give the state a preference over any lien or security interest which was recorded or perfected prior to the time when the state records or files its lien as provided in Section 7171 of the Government Code.",
    "The preference given to the state by this section shall be subordinate to the preferences given to claims for personal services by Sections 1204 and 1206 of the Code of Civil Procedure."]
  -- CA:40157@RTC40157.1982158928
  | .ca40157 =>
    ["The amounts required to be paid by any person under this part together with interest and penalties shall be satisfied first in any of the following cases:",
    "(a) Whenever the person is insolvent.",
    "(b) Whenever the person makes a voluntary assignment of his or her assets.",
    "(c) Whenever the estate of the person in the hands of executors, administrators, or heirs is insufficient to pay all the debts due from the deceased.",
    "(d) Whenever the estate and effects of an absconding, concealed, or absent person required to pay any amount under this part are levied upon by process of law.",
    "This section does not give the state a preference over any lien or security interest which was recorded or perfected prior to the time when the state records or files its lien as provided in Section 7171 of the Government Code.",
    "The preference given to the state by this section shall be subordinate to the preferences given to claims for personal services by Sections 1204 and 1206 of the Code of Civil Procedure."]
  -- CA:41124@RTC41124.1982158930
  | .ca41124 =>
    ["The amounts required to be paid by any person under this part together with interest and penalties shall be satisfied first in any of the following cases:",
    "(a) Whenever the person is insolvent.",
    "(b) Whenever the person makes a voluntary assignment of his or her assets.",
    "(c) Whenever the estate of the person in the hands of executors, administrators, or heirs is insufficient to pay all the debts due from the deceased.",
    "(d) Whenever the estate and effects of an absconding, concealed, or absent person required to pay any amount under this part are levied upon by process of law.",
    "This section does not give the state a preference over any lien or security interest which was recorded or perfected prior to the time when the state records or files its lien as provided in Section 7171 of the Government Code.",
    "The preference given to the state by this section shall be subordinate to the preferences given to claims for personal services by Sections 1204 and 1206 of the Code of Civil Procedure."]
  -- CA:43446@RTC43446.19817563
  | .ca43446 =>
    ["The amounts required to be paid by any person under this part together with interest and penalties shall be satisfied first in any of the following cases:",
    "(a) Whenever the person is insolvent.",
    "(b) Whenever the person makes a voluntary assignment of his or her assets.",
    "(c) Whenever the estate of the person in the hands of executors, administrators, or heirs is insufficient to pay all the debts due from the deceased.",
    "(d) Whenever the estate and effects of an absconding, concealed, or absent person required to pay any amount under this part are levied upon by process of law.",
    "This section does not give the state a preference over a lien or security interest which was recorded or perfected prior to the time when the state records or files its lien as provided in Section 7171 of the Government Code.",
    "The preference given to the state by this section is subordinate to the preferences given to claims for personal services by Sections 1204 and 1206 of the Code of Civil Procedure."]
  -- CA:45607@RTC45607.198713196
  | .ca45607 =>
    ["The amounts required to be paid by any person under this part together with interest and penalties shall be satisfied first in any of the following cases:",
    "(a) Whenever the person is insolvent.",
    "(b) Whenever the person makes a voluntary assignment of his or her assets.",
    "(c) Whenever the estate of the person in the hands of executors, administrators, or heirs is insufficient to pay all the debts due from the deceased.",
    "(d) Whenever the estate and effects of an absconding, concealed, or absent person required to pay any amount under this part are levied upon by process of law.",
    "This section does not give the state a preference over a lien or security interest which was recorded or perfected prior to the time when the state records or files its lien, as provided in Section 7171 of the Government Code.",
    "The preference given to the state by this section is subordinate to the preferences given to claims for personal services by Sections 1204 and 1206 of the Code of Civil Procedure."]
  -- CA:46462@RTC46462.19913006
  | .ca46462 =>
    ["(a) The amounts required to be paid by any person under this part, together with interest and penalties, shall be satisfied first in any of the following cases:",
    "(1) Whenever the person is insolvent.",
    "(2) Whenever the person makes a voluntary assignment of his or her assets.",
    "(3) Whenever the estate of the person in the hands of executors, administrators, or heirs is insufficient to pay all the debts due from the deceased.",
    "(4) Whenever the estate and effects of an absconding, concealed, or absent person required to pay any amount under this part are levied upon by process of law.",
    "(b) This section does not give the state a preference over a lien or security interest which was recorded or perfected prior to the time when the state records or files its lien as provided in Section 7171 of the Government Code.",
    "(c) The preference given to the state by this section is subordinate to the preferences given to claims for personal services by Sections 1204 and 1206 of the Code of Civil Procedure."]
  -- CA:50138@RTC50138.198914426
  | .ca50138 =>
    ["(a) The amounts required to be paid by any person under this part, together with any penalties, shall be satisfied first in any of the following cases:",
    "(1) Whenever the person is insolvent.",
    "(2) Whenever the person makes a voluntary assignment of the person’s assets.",
    "(3) Whenever the estate of the person in the hands of executors, administrators, or heirs is insufficient to pay all the debts due from the deceased.",
    "(4) Whenever the estate and effects of an absconding, concealed, or absent person required to pay any amount under this part are levied upon by process of law.",
    "(b) This section does not give the state a preference over a lien or security interest which was recorded or perfected prior to the time when the state records or files its lien, as provided in Section 7171 of the Government Code.",
    "(c) The preference given to the state by this section is subordinate to the preferences given to claims for personal services made pursuant to Sections 1204 and 1206 of the Code of Civil Procedure."]
  -- CA:55207@RTC55207.19924071
  | .ca55207 =>
    ["The amounts required to be paid by any person under this part, together with interest and penalties, shall be satisfied first in any of the following cases:",
    "(a) Whenever the person is insolvent.",
    "(b) Whenever the person makes a voluntary assignment of his or her assets.",
    "(c) Whenever the estate of the person in the hands of executors, administrators, or heirs is insufficient to pay all debts due from the deceased.",
    "(d) Whenever the estate and effects of an absconding, concealed, or absent person required to pay any amount under this part are levied upon by process of law.",
    "This section does not give the state a preference over a lien or security interest which was recorded or perfected prior to the time when the state records or files its lien, as provided in Section 7171 of the Government Code.",
    "The preference given to the state by this section is subordinate to the preferences given to claims for personal services by Sections 1204 and 1206 of the Code of Civil Procedure."]
  -- CA:6756@RTC6756.198060016
  | .ca6756 =>
    ["The amounts required to be paid by any person under this part together with interest and penalties shall be satisfied first in any of the following cases:",
    "(a) Whenever the person is insolvent.",
    "(b) Whenever the person makes a voluntary assignment of his assets.",
    "(c) Whenever the estate of the person in the hands of executors, administrators, or heirs is insufficient to pay all the debts due from the deceased.",
    "(d) Whenever the estate and effects of an absconding, concealed, or absent person required to pay any amount under this part are levied upon by process of law.",
    "This section does not give the state a preference over any lien or security interest which was recorded or perfected prior to the time when the state records or files its lien as provided in Section 7171 of the Government Code.",
    "The preference given to the state by this section shall be subordinate to the preferences given to claims for personal services by Sections 1204 and 1206 of the Code of Civil Procedure."]
  -- CA:11596@RTC11596.201135121
  | .ca11596 =>
    ["If any amount for taxes, penalty, and interest has been illegally determined either by the person filing the return or by the board, the board shall set forth that fact in its records, certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made, and authorize the cancellation of the amount upon the records of the board. Any proposed determination by the board pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days prior to the effective date of that determination."]
  -- CA:38631@RTC38631.202247449
  | .ca38631 =>
    ["If any amount has been illegally determined either by the person filing the return or by the department, the department shall set forth that fact in its records, certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made, and authorize the cancellation of the amount upon the records of the department. Any determination by the department pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination."]
  -- CA:40121@RTC40121.202247454
  | .ca40121 =>
    ["If any amount has been illegally determined either by the person filing the return or by the department, the department shall set forth that fact in its records, certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made, and authorize the cancellation of the amount upon the records of the department. Any determination by the department pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination."]
  -- CA:41107@RTC41107.202247462
  | .ca41107 =>
    ["If any amount has been illegally determined either by the person filing the return or by the department, the department shall set forth that fact in its records, certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made, and authorize the cancellation of the amount upon the records of the department. Any determination by the department pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination."]
  -- CA:60581@RTC60581.2022474115
  | .ca60581 =>
    ["If any amount has been illegally determined either by the person filing the return or by the department, the department shall set forth that fact in its records and certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made.",
    "For any amount exceeding fifty thousand dollars ($50,000), the department’s determination under this section shall be available as a public record for at least 10 days after the effective date of the determination."]
  -- CA:6981@RTC6981.20224749
  | .ca6981 =>
    ["If any amount has been illegally determined either by the person filing the return or by the department, the department shall set forth that fact in its records, certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made, and authorize the cancellation of the amount upon the records of the department. Any determination by the department pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination."]
  -- CA:9196@RTC9196.202247423
  | .ca9196 =>
    ["If any amount has been illegally determined either by the person filing the return or by the department, the department shall set forth that fact in its records, certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made, and authorize the cancellation of the amount upon the records of the department. Any determination by the department pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination."]
  -- CA:32440@RTC32440.202351110
  | .ca32440 =>
    ["If any amount has been illegally determined, either by the person filing the return or by the board, the board shall certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made, and shall authorize the cancellation of the amount upon the records of the board. Any cancellation by the board pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination."]
  -- CA:43491@RTC43491.202247472
  | .ca43491 =>
    ["If any amount has been illegally determined, either by the person filing the return or by the California Department of Tax and Fee Administration, the California Department of Tax and Fee Administration shall certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made, and authorize the cancellation of the amount upon the records of the California Department of Tax and Fee Administration. Any determination by the California Department of Tax and Fee Administration pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination."]
  -- CA:45801@RTC45801.202247479
  | .ca45801 =>
    ["If any amount has been illegally determined, either by the person filing the return or by the department, the department shall certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made, and authorize the cancellation of the amount upon the records of the department. Any determination by the department pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination."]
  -- CA:46551@RTC46551.202247486
  | .ca46551 =>
    ["(a) If any amount has been illegally determined, either by the person filing the return or by the department, the department shall certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made and authorize the cancellation of the amount upon the records of the department.",
    "(b) Any determination by the department that is in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination."]
  -- CA:50151@RTC50151.202247495
  | .ca50151 =>
    ["(a) If any amount has been illegally determined, the department shall certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made and authorize the cancellation of the amount upon the records of the department.",
    "(b) Any determination by the department that is in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination."]
  -- CA:55281@RTC55281.2022474106
  | .ca55281 =>
    ["(a) If any amount has been illegally determined, either by the person filing the return or by the department, the department shall certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made and authorize the cancellation of the amount upon the records of the department.",
    "(b) Any determination by the department that is in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination."]
  -- CA:8191@RTC8191.202247417
  | .ca8191 =>
    ["If the department determines that any amount has been illegally determined to be due from any person either by the person filing the return or by the department, the department shall set forth that fact in its records, certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made, and authorize the cancellation of the amount upon the records of the department and the Controller. Any determination by the department pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination."]
  -- CA:30421@RTC30421.202247434
  | .ca30421 =>
    ["If any amount has been illegally determined, the department shall set forth that fact in its records, certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made, and authorize the cancellation of the amount upon the records of the department. Any determination by the department pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination."]
  -- CA:30361@RTC30361.202247433
  | .ca30361 =>
    ["If the department determines that any amount not required to be paid under this part has been paid by any person, the department shall set forth that fact in its records and certify the amount collected in excess of the amount legally due and the person from whom it was collected or by whom it was paid. The excess amount collected or paid shall be credited by the department on any amounts then due and payable from the person from whom the excess amount was collected or by whom it was paid under this part, and the balance shall be refunded to the person, or the person’s successors, administrators, or executors. Any determination by the department pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination."]
  -- CA:60521@RTC60521.2022474114
  | .ca60521 =>
    ["If the department determines that any amount not required to be paid under this part has been paid by any person to the state, the department shall set forth that fact in its records and certify the amount paid in excess of the amount legally due and the person by whom the excess was paid to the department or from whom it was collected. The excess amount paid or collected shall be credited on any amounts then due and payable from the person from whom the excess amount was collected or by whom it was paid under this part, and the balance shall either be refunded to the person, or the person’s successors, administrators, executors, or assigns, or, if authorized by the department, deducted by the person from any amounts to become due from the person under this part.",
    "For any amount exceeding fifty thousand dollars ($50,000), the department’s determination under this section shall be available as a public record for at least 10 days after the effective date of the determination."]
  -- CA:46501@RTC46501.202247485
  | .ca46501 =>
    ["(a) If the department determines that any amount of fee, penalty, or interest has been paid more than once or has been erroneously or illegally collected or computed, the department shall set forth that fact in its records and certify the amount collected in excess of what was legally due and the person from whom it was collected or by whom paid. The excess amount collected or paid shall be credited on any amounts then due from the person from whom the excess amount was collected or by whom it was paid under this part, and the balance shall be refunded to the person, or the person’s successors, administrators, or executors.",
    "(b) Any determination by the department that is in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination."]
  -- CA:40111@RTC40111.202247453
  | .ca40111 =>
    ["(a) If the department determines that any amount, penalty, or interest has been paid more than once or has been erroneously or illegally collected or computed, the department shall set forth that fact in the records of the department, certify the amount collected in excess of the amount legally due and the person from whom it was collected or by whom paid, and shall credit the excess amount collected or paid on any amounts then due and payable from the person from whom the excess amount was collected or by whom it was paid under this part, and the balance shall be refunded to the person, or the person’s successors, administrators, or executors. Any determination by the department pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination.",
    "(b) Any overpayment of the surcharge by a consumer to the state shall be credited or refunded by the state to the consumer.",
    "(c) (1) Except as provided in paragraph (2), any overpayment of the surcharge by the consumer to an electric utility that is required to collect the surcharge shall be refunded by the state to the consumer.",
    "(2) If the electric utility has paid the amount to the department and establishes to the satisfaction of the department that it has not collected the amount from the consumer or has refunded the amount to the consumer, the overpayment may be credited or refunded by the state to the electric utility."]
  -- CA:11551@RTC11551.201135120
  | .ca11551 =>
    ["If the board determines that any amount, penalty, or interest has been paid more than once or has been erroneously or illegally collected or computed, the board shall set forth that fact in the records of the board and shall certify the amount collected in excess of the amount legally due and the person from whom it was collected or by whom paid. The excess amount collected or paid shall be credited by the board on any amounts then due and payable from the person from whom the excess amount was collected or by whom it was paid under this part, and the balance shall be refunded to the person, or his or her successors, administrators, or executors. Any proposed determination by the board pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days prior to the effective date of that determination."]
  -- CA:55221@RTC55221.2022474105
  | .ca55221 =>
    ["(a) If the department determines that any amount of the fee, penalty, or interest has been paid more than once or has been erroneously or illegally collected or computed, the department shall set forth that fact in its records and certify the amount collected in excess of what was legally due and the person from whom it was collected or by whom paid. The excess amount collected or paid shall be credited on any amounts then due from the person from whom the excess amount was collected or by whom it was paid under this part, and the balance shall be refunded to the person, or the person’s successors, administrators, or executors.",
    "(b) Any determination by the department that is in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination."]
  -- CA:41100@RTC41100.202274729.5
  | .ca41100 =>
    ["(a) If the department determines that any amount, penalty, or interest has been paid more than once or has been erroneously or illegally collected or computed, the department shall set forth that fact in the records of the department, certify the amount collected in excess of the amount legally due and the person from whom it was collected or by whom paid, and credit the excess amount collected or paid on any amounts then due and payable from the person from whom the excess amount was collected or by whom it was paid under this part, and the balance shall be refunded to the person, or their successors, administrators, or executors. Any determination by the department pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination.",
    "(b) Any overpayment of a surcharge by a service user to a service supplier or by a prepaid consumer to a seller who is required to collect the surcharge shall be credited or refunded by the state to the service user. However, if the service supplier or seller has paid the amount to the department and establishes to the satisfaction of the department that it has not collected the amount from the service user or has refunded the amount to the service user, the overpayment may be credited or refunded by the state to the service supplier."]
  -- CA:32401@RTC32401.20235119
  | .ca32401 =>
    ["If the board determines that any amount of tax, penalty, or interest has been paid more than once or has been erroneously or illegally collected or computed, the board shall set forth that fact in its records and certify the amount collected in excess of what was legally due and the person from whom it was collected or by whom paid, and credit the excess amount collected or paid on any amounts then due from the person from whom the excess amount was collected or by whom it was paid under this part, and the balance shall be refunded to the person, or the person’s successors, administrators, or executors. Any determination by the board pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination."]
  -- CA:38601@RTC38601.202247448
  | .ca38601 =>
    ["If the department determines that any amount, penalty, or interest has been paid more than once or has been erroneously or illegally collected or computed, the department shall set forth that fact in the records of the department, certify the amount collected in excess of the amount legally due and the person from whom it was collected or by whom paid, and credit the excess amount collected or paid on any amounts then due and payable from the person from whom the excess amount was collected or by whom it was paid under this part, and the balance shall be refunded to the person, or the person’s successors, administrators, or executors. Any determination by the department pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination."]
  -- CA:43451@RTC43451.202247471
  | .ca43451 =>
    ["If the California Department of Tax and Fee Administration determines that any amount of tax, penalty, or interest has been paid more than once or has been erroneously or illegally collected or computed, the California Department of Tax and Fee Administration shall set forth that fact in the records of the California Department of Tax and Fee Administration, certify the amount collected in excess of what was legally due and the person from whom it was collected or by whom paid, and credit the excess amount collected or paid on any amounts then due from the person from whom the excess amount was collected or by whom it was paid under this part, and the balance shall be refunded to the person, or the person’s successors, administrators, or executors. Any determination by the California Department of Tax and Fee Administration pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination."]
  -- CA:45651@RTC45651.202247478
  | .ca45651 =>
    ["If the department determines that any amount of fee, penalty, or interest has been paid more than once or has been erroneously or illegally collected or computed, the department shall set forth that fact in its records and certify the amount collected in excess of what was legally due and the person from whom it was collected or by whom paid, and credit the excess amount collected or paid on any amounts then due from the person from whom the excess amount was collected or by whom it was paid under this part, and the balance shall be refunded to the person, or the person’s successors, administrators, or executors. Any determination by the department pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination."]
  -- CA:50139@RTC50139.202247494
  | .ca50139 =>
    ["(a) If the department determines that any amount of fee, interest, or penalty has been paid more than once or has been erroneously or illegally collected or computed, the department shall set forth that fact in its records and certify the amount collected in excess of what was legally due and the person from whom it was collected or by whom it was paid. The excess amount collected or paid shall be credited on any amounts then due from the person from whom the excess amount was collected or by whom it was paid under this part, and the balance shall be refunded to the person, or the person’s successors, administrators, or executors.",
    "(b) Any determination by the department that is in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination."]
  -- CA:8126@RTC8126.202247416
  | .ca8126 =>
    ["If the department determines that any amount not required to be paid under this part has been paid by any person to the state, the department shall set forth that fact in its records and certify the amount collected in excess of the amount legally due and the person from whom it was collected and certify the amount to the Controller for credit or refund. Any determination by the department pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination."]
  -- CA:9151@RTC9151.202247422
  | .ca9151 =>
    ["If the department determines that any amount not required to be paid under this part has been paid by any person, the department shall set forth that fact in its records and certify the amount paid in excess of the amount legally due and the person by whom the excess was paid to the department or from whom it was collected. The excess amount paid or collected shall be credited on any amounts then due and payable from the person from whom the excess amount was collected or by whom it was paid under this part, and the balance shall either be refunded to the person, or the person’s successors, administrators, executors, or assigns, or, if authorized by the department, deducted by the person from any amounts to become due from that person under this part.",
    "Any overpayment of the tax by a user to a vendor who is required to collect the tax and who gives the user a receipt therefor pursuant to Section 8732 shall be credited or refunded by the state to the user.",
    "For any amount exceeding fifty thousand dollars ($50,000), the department’s determination under this section shall be available as a public record for at least 10 days after the effective date of the determination."]
  -- CA:6901@RTC6901.20224748
  | .ca6901 =>
    ["(a) If the department determines that any amount, penalty, or interest has been paid more than once or has been erroneously or illegally collected or computed, the department shall set forth that fact in the records of the department and shall certify the amount collected in excess of the amount legally due and the person from whom it was collected or by whom paid. The excess amount collected or paid shall be credited by the department on any amounts then due and payable from the person from whom the excess amount was collected or by whom it was paid under this part, and the balance shall be refunded to the person, or the person’s successors, administrators, or executors, if a determination by the department is made in any of the following cases:",
    "(1) Any amount of tax, interest, or penalty was not required to be paid.",
    "(2) Any amount of prepayment of sales tax, interest, or penalty paid pursuant to Article 1.5 (commencing with Section 6480) of Chapter 5 was not required to be paid.",
    "(3) Any amount that is approved as a settlement pursuant to Section 7093.5.",
    "(b) Any overpayment of the use tax by a purchaser to a retailer who is required to collect the tax and who gives the purchaser a receipt therefor pursuant to Article 1 (commencing with Section 6201) of Chapter 3 shall be credited or refunded by the state to the purchaser. Any determination by the department pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination."]
  -- CA:30361.5@RTC30361.5.20055126
  | .ca30361x5 =>
    ["When an amount represented by a person to a customer as constituting reimbursement for taxes upon the distribution of tobacco products pursuant to this part is computed upon an amount that is not taxable or is in excess of the tax amount and is actually paid by the customer to the person, the amount so paid shall be returned by the person to the customer upon notification by the State Board of Equalization or the customer that an excess has been ascertained. If the person fails or refuses to do so, the amount so paid, if knowingly or mistakenly computed by the person upon an amount that is not subject to the tax imposed by this part or that is in excess of the tax amount, shall be remitted by that person to this state. Those amounts remitted to the state by the person shall be credited by the board to any amounts due and payable from that customer that are subject to this part and that are based on the same activity, and the balance, if any, shall constitute an obligation due from the person to this state."]
  -- CA:43451.5@RTC43451.5.1996108757
  | .ca43451x5 =>
    ["When an amount represented by a person who is a feepayer under this part to a customer as constituting reimbursement for fees due under this part is computed upon an amount that is not subject to that fee or is in excess of that fee amount due and is actually paid by the customer to the person, the amount so paid shall be returned by the person to the customer upon notification by the State Board of Equalization or by the customer that the excess has been ascertained. If the person fails or refuses to do so, the amount so paid, if knowingly or mistakenly computed by the person upon an amount that is not subject to the fee or is in excess of the fee due, shall be remitted by that person to this state. Those amounts remitted to the state shall be credited by the board on any amounts due and payable under this part on the same activity from the person by whom it was paid to this state and the balance, if any, shall constitute an obligation due from the person to this state."]
  -- CA:45651.5@RTC45651.5.1996108759
  | .ca45651x5 =>
    ["Except as provided in Section 48008 of the Public Resources Code, when an amount represented by a person who is a feepayer under this part to a customer as constituting reimbursement for fees due under this part is computed upon an amount that is not subject to that fee or is in excess of that fee amount due and is actually paid by the customer to the person, the amount so paid shall be returned by the person to the customer upon notification by the State Board of Equalization or by the customer that the excess has been ascertained. If the person fails or refuses to do so, the amount so paid, if knowingly or mistakenly computed by the person upon an amount that is not subject to the fee or is in excess of the fee due, shall be remitted by that person to the State Board of Equalization. Those amounts remitted to the state shall be credited by the board on any amounts due and payable under this part on the same solid waste from the person by whom it was paid to this state and the balance, if any, shall constitute an obligation due from the person to this state."]
  -- CA:46501.5@RTC46501.5.1996108761
  | .ca46501x5 =>
    ["When an amount represented by a person who is a feepayer under this part to a customer as constituting reimbursement for fees due under this part is computed upon an amount that is not subject to that fee or is in excess of that fee amount due and is actually paid by the customer to the person, the amount so paid shall be returned by the person to the customer upon notification by the State Board of Equalization or by the customer that the excess has been ascertained. If the person fails or refuses to do so, the amount so paid, if knowingly or mistakenly computed by the person upon an amount that is not subject to the fee or is in excess of the fee due, shall be remitted by that person to this state. Those amounts remitted to the state shall be credited by the board on any amounts due and payable under this part on the same activity from the person by whom it was paid to this state and the balance, if any, shall constitute an obligation due from the person to this state."]
  -- CA:50139.5@RTC50139.5.1996108762
  | .ca50139x5 =>
    ["When an amount represented by a person who is a feepayer under this part to a customer as constituting reimbursement for fees due under this part is computed upon an amount that is not subject to that fee or is in excess of that fee amount due and is actually paid by the customer to the person, the amount so paid shall be returned by the person to the customer upon notification by the State Board of Equalization or by the customer that the excess has been ascertained. If the person fails or refuses to do so, the amount so paid, if knowingly or mistakenly computed by the person upon an amount that is not subject to the fee or is in excess of the fee due, shall be remitted by that person to this state. Those amounts remitted to the state shall be credited by the board on any amounts due and payable under this part on the same activity from the person by whom it was paid to this state and the balance, if any, shall constitute an obligation due from the person to this state."]
  -- CA:60521.5@RTC60521.5.1996108771
  | .ca60521x5 =>
    ["When an amount represented by a person who is a taxpayer under this part to a customer as constituting reimbursement for taxes due under this part is computed upon an amount that is not taxable or is in excess of the taxable amount and is actually paid by the customer to the person, the amount so paid shall be returned by the person to the customer upon notification by the State Board of Equalization or by the customer that the excess has been ascertained. If the person fails or refuses to do so, the amount so paid, if knowingly or mistakenly computed by the person upon an amount that is not taxable or is in excess of the taxable amount, shall be remitted by that person to this state. Those amounts remitted to the state shall be credited by the board on any amounts due and payable under this part on the same transaction from the person by whom it was paid to this state and the balance, if any, shall constitute an obligation due from the person to this state."]
  -- CA:6901.5@RTC6901.5.1987384
  | .ca6901x5 =>
    ["When an amount represented by a person to a customer as constituting reimbursement for taxes due under this part is computed upon an amount that is not taxable or is in excess of the taxable amount and is actually paid by the customer to the person, the amount so paid shall be returned by the person to the customer upon notification by the Board of Equalization or by the customer that such excess has been ascertained. In the event of his or her failure or refusal to do so, the amount so paid, if knowingly or mistakenly computed by the person upon an amount that is not taxable or is in excess of the taxable amount, shall be remitted by that person to this state. Notwithstanding subdivision (b) of Section 6904, those amounts remitted to the state shall be credited by the board on any amounts due and payable under this part on the same transaction from the person by whom it was paid to this state and the balance, if any, shall constitute an obligation due from the person to this state."]
  -- CA:8127.5@RTC8127.5.1996108732
  | .ca8127x5 =>
    ["When an amount represented by a person who is a taxpayer under this part to a customer as constituting reimbursement for taxes due under this part is computed upon an amount that is not taxable or is in excess of the taxable amount and is actually paid by the customer to the person, the amount so paid shall be returned by the person to the customer upon notification by the Board of Equalization or by the customer that the excess has been ascertained. If the person fails or refuses to do so, the amount so paid, if knowingly or mistakenly computed by the person upon an amount that is not taxable or is in excess of the taxable amount, shall be remitted by that person to this state. Those amounts remitted to the state shall be credited by the Controller on any amounts due and payable under this part on the same transaction from the person by whom it was paid to this state and the balance, if any, shall constitute an obligation due from the person to this state."]
  -- CA:9151.5@RTC9151.5.1996108735
  | .ca9151x5 =>
    ["When an amount represented by a person who is a taxpayer under this part to a customer as constituting reimbursement for taxes due under this part is computed upon an amount that is not taxable or is in excess of the taxable amount and is actually paid by the customer to the person, the amount so paid shall be returned by the person to the customer upon notification by the Board of Equalization or by the customer that the excess has been ascertained. If the person fails or refuses to do so, the amount so paid, if knowingly or mistakenly computed by the person upon an amount that is not taxable or is in excess of the taxable amount, shall be remitted by that person to this state. Those amounts remitted to the state shall be credited by the board on any amounts due and payable under this part on the same transaction from the person by whom it was paid to this state and the balance, if any, shall constitute an obligation due from the person to this state."]
  -- CA:55221.5@RTC55221.5.1996108763
  | .ca55221x5 =>
    ["When an amount represented by a feepayer subject to this part to a customer as constituting reimbursement for fees subject to this part is computed upon an amount that is not taxable or is in excess of the fee amount and is actually paid by the customer to the feepayer, the amount so paid shall be returned by the feepayer to the customer upon notification by the State Board of Equalization or the customer that the excess has been ascertained. If the feepayer fails or refuses to do so, the amount so paid, if knowingly or mistakenly computed by the feepayer upon an amount that is not subject to the fee or is in excess of the fee amount, shall be remitted by that feepayer to this state. Those amounts remitted to the state by the feepayer shall be credited by the board on any amounts due and payable from the feepayer which are subject to this part and are based on the same activity, and the balance, if any, shall constitute an obligation due from the feepayer to this state."]
  -- CA:19322@RTC19322.19933126
  | .ca19322 =>
    ["Every claim for refund shall be in writing, shall be signed by the taxpayer or the taxpayer’s authorized representative, and shall state the specific grounds upon which it is founded. A claim filed for or on behalf of a class of taxpayers shall do all of the following:",
    "(a) Be accompanied by written authorization from each taxpayer sought to be included in the class.",
    "(b) Be signed by each taxpayer or taxpayer’s authorized representative.",
    "(c) State the specific grounds on which the claim is founded."]
  -- CA:6904@RTC6904.1987385
  | .ca6904 =>
    ["(a) Every claim shall be in writing and shall state the specific grounds upon which the claim is founded.",
    "(b) A claim filed for or on behalf of a class of taxpayers shall do all of the following:",
    "(1) Be accompanied by written authorization from each taxpayer sought to be included in the class.",
    "(2) Be signed by each taxpayer or taxpayer’s authorized representative.",
    "(3) State the specific grounds on which the claim is founded."]
  -- CA:19322.1@RTC19322.1.200192025
  | .ca19322x1 =>
    ["(a) A claim for refund that is otherwise valid under Section 19322, but that is made in the case in which payment of the entire tax assessed or asserted has not been made, shall be a claim only for purposes of tolling the time periods set forth in Section 19306. For all other purposes (including the application of Sections 19323, 19324, 19331, 19335, 19384, and 19385) the claim shall be deemed filed on the date that full payment of the tax is made. However, no credit or refund may be made or allowed for any payment made more than seven years before the date that full payment of the tax is made.",
    "(b) This section shall apply to all claims for refund filed on or after the effective date of the act adding this section, without regard to taxable year."]
  -- CA:11553@RTC11553.197454
  | .ca11553 =>
    ["No credit or refund shall be allowed after four years from December 10 of the year in which the assessment is made or after six months from the date of overpayment, whichever period expires the later, unless a written claim is filed with the board within such period."]
  -- CA:30178@RTC30178.1961884
  | .ca30178 =>
    ["No refund or credit for amounts overpaid for the purchase of stamps or meter register settings shall be allowed or approved after three years from the due date for payment of the purchase for which the overpayment was made, or with respect to a determination made pursuant to this chapter, after six months from the date the determination becomes final, or after six months from the date of overpayment, whichever period expires the later, unless a claim therefor is filed with the board within such period."]
  -- CA:30362@RTC30362.1968469
  | .ca30362 =>
    ["(a) Except as provided in subdivision (b) no refund shall be approved by the board after three years from the 25th day after the close of the monthly period for which the overpayment was made, or, with respect to a determination made under Chapter 4 of this part, after six months from the date the determination becomes final, or after six months from the date of overpayment, whichever period expires the later, unless a claim therefor is filed within the board within such period. No credit shall be approved by the board after the expiration of such period unless a claim for credit is filed with the board within such period, or unless the credit relates to a period for which a waiver is given pursuant to Section 30208.",
    "(b) A refund may be approved by the board for any period for which a waiver is given under Section 30208 if a claim therefor is filed with the board before the expiration of the period agreed upon."]
  -- CA:32402@RTC32402.2002664209
  | .ca32402 =>
    ["(a) Except as provided in subdivision (b) no refund shall be approved by the board after three years from the 15th day of the calendar month following the close of the period for which the overpayment was made, or, with respect to determinations made under Article 2 (commencing with Section 32271), Article 3 (commencing with Section 32291), or Article 5 (commencing with Section 32311) of Chapter 6 after six months from the date the determinations become final, or after six months from the date of overpayment, whichever period expires later, unless a claim therefor is filed with the board within that period. No credit shall be approved by the board after the expiration of that period unless a claim for credit is filed with the board within that period, or unless the credit relates to a period for which a waiver is given pursuant to Section 32273.",
    "(b) A refund may be approved by the board for any period for which a waiver is given under Section 32273, if a claim therefor is filed with the board before the expiration of the period agreed upon.",
    "(c) Every claim for refund or credit shall be in writing and shall state the specific grounds upon which the claim is founded."]
  -- CA:38602@RTC38602.1976176
  | .ca38602 =>
    ["(a) Except as provided in subdivision (b) no refund shall be approved by the board after three years from the last day of the month following the close of the quarterly period for which the overpayment was made, or, with respect to determinations made under Article 2, 3 or 4 of Chapter 5 of this part, after six months from the date the determinations become final, or after six months from the date of overpayment, whichever period expires the later, unless a claim therefor is filed with the board within such period. No credit shall be approved by the board after the expiration of such period unless a claim for credit is filed with the board within such period, or unless the credit relates to a period for which a waiver is given pursuant to Section 38419.",
    "(b) A refund may be approved by the board for any period for which a waiver is given under Section 38419 if a claim therefor is filed with the board before the expiration of the period agreed upon."]
  -- CA:40112@RTC40112.1977624
  | .ca40112 =>
    ["(a) Except as provided in subdivision (b), no refund shall be approved by the board after three years from the last day of the month following the close of the quarterly period for which the overpayment was made, or, with respect to determinations made under Article 3 (commencing with Section 40071) or 4 (commencing with Section 40081) of Chapter 4 of this part, after six months from the date the determinations become final, or after six months from the date of overpayment, whichever period expires the later, unless a claim therefor is filed with the board within such period. No credit shall be approved by the board after the expiration of such period unless a claim for credit is filed with the board within such period.",
    "(b) A refund may be approved by the board for any period for which a waiver is given under Section 40079 if a claim therefor is filed with the board before the expiration of the period agreed upon."]
  -- CA:41101@RTC41101.2021432101
  | .ca41101 =>
    ["A refund shall not be approved by the department after three years from the last day of the second month following the close of the reporting period for which the overpayment was made, or, with respect to determinations made under Article 3 or 4 of Chapter 4 of this part, after six months from the date the determinations become final, or after six months from the date of overpayment, whichever period expires the later, unless a claim therefor is filed with the department within that period. A credit shall not be approved by the department after the expiration of that period unless a claim for credit is filed with the department within that period."]
  -- CA:43452@RTC43452.20266215
  | .ca43452 =>
    ["(a) Except as provided in subdivisions (b), (e), and (f), no refund shall be approved by the California Department of Tax and Fee Administration after three years from the date the taxes were due and payable for the period for which the overpayment was made, or, with respect to determinations made under Article 2 (commencing with Section 43201) of Chapter 3, after six months from the date the determinations become final, or after six months from the date of overpayment, whichever period expires later, unless a claim therefor is filed with the California Department of Tax and Fee Administration within that period. Except as provided in subdivisions (e) and (f), no credit shall be approved by the California Department of Tax and Fee Administration after the expiration of that period, unless a claim for credit is filed with the board within that period or unless the credit relates to a period for which a waiver is given pursuant to Section 43204.",
    "(b) A refund may be approved by the California Department of Tax and Fee Administration for any period for which a waiver is given under Section 43204 if a claim therefor is filed with the California Department of Tax and Fee Administration before the expiration of the period agreed upon.",
    "(c) Every claim for refund or credit shall be in writing and shall state the specific grounds upon which the claim is founded.",
    "(d) A claim for refund of taxes paid under this part shall not be accepted, considered, or approved by the California Department of Tax and Fee Administration if the claim is founded upon the grounds that the director has improperly or erroneously determined that any substance is a hazardous or extremely hazardous waste. Any appeal of a determination that a substance is a hazardous or extremely hazardous waste shall be made to the director.",
    "(e) Notwithstanding subdivision (a), the California Department of Tax and Fee Administration may, within 90 days from the date of final action of the California Department of Tax and Fee Administration or final judicial action, whichever is later, concerning liability for the fees described in subdivision (c) of Section 25205.25 of the Health and Safety Code, grant a refund or apply a credit pursuant to Section 43451 for any amount of tax, penalty, or interest that has been overpaid concerning a fee imposed pursuant to Section 25205.2 of the Health and Safety Code, if the taxpayer has paid or is being assessed a fee described in subdivision (c) of Section 25205.25 of the Health and Safety Code for the same period and site.",
    "(f) Notwithstanding subdivision (a), the California Department of Tax and Fee Administration may, within 90 days from the date of final action of the California Department of Tax and Fee Administration or final judicial action, whichever is later, concerning liability for the fee imposed pursuant to Section 25205.2 of the Health and Safety Code, grant a refund or apply a credit pursuant to Section 43451 for any amount of tax, penalty, or interest that has been overpaid concerning a fee described in subdivision (c) of Section 25205.25 of the Health and Safety Code, if the taxpayer has paid or is being assessed a fee imposed pursuant to Section 25205.2 of the Health and Safety Code for the same period and site.",
    "(g) Any overpayment of the fee described in subdivision (b) of Section 25205.25 of the Health and Safety Code by a person submitting hazardous waste for disposal to a hazardous waste facility at which hazardous waste is disposed of who is required to collect the fee shall be credited or refunded by the state to the person who submitted the hazardous waste for disposal. However, if the facility has paid the amount to the California Department of Tax and Fee Administration and establishes to the satisfaction of the California Department of Tax and Fee Administration that it has not collected the amount from the person submitting the hazardous waste for disposal or has refunded the amount to that person, the overpayment may be credited or refunded by the state to the facility."]
  -- CA:45652@RTC45652.200154346
  | .ca45652 =>
    ["(a) Except as provided in subdivision (b), no refund shall be approved by the board after three years from the due date of the payment for the period for which the overpayment was made, or, with respect to determinations made under Article 2 (commencing with Section 45201) of Chapter 3, after six months from the date the determinations have become final, or after six months from the date of overpayment, whichever period expires later, unless a claim therefor is filed with the board within that period. No credit shall be approved by the board after the expiration of that period, unless a claim for credit is filed with the board within that period or unless the credit relates to a period for which a waiver is given pursuant to Section 45204.",
    "(b) A refund may be approved by the board for any period for which a waiver is given under Section 45204 if a claim therefor is filed with the board before the expiration of the period agreed upon.",
    "(c) Every claim for refund or credit shall be in writing and shall state the specific grounds upon which the claim is founded."]
  -- CA:46502@RTC46502.200154348
  | .ca46502 =>
    ["(a) Except as provided in subdivision (b), no refund shall be approved by the board after three years from the due date of the payment for the period for which the overpayment was made, or, with respect to determinations made under Article 2 (commencing with Section 46201), Article 3 (commencing with Section 46251) or Article 4 (commencing with Section 46301) of Chapter 3, after six months from the date the determinations become final, or after six months from the date of overpayment, whichever period expires later, unless a claim therefor is filed with the board within that period. No credit shall be approved by the board after the expiration of that period, unless a claim for credit is filed with the board within that period or unless the credit relates to a period for which a waiver is given pursuant to Section 46205.",
    "(b) A refund may be approved by the board for any period for which a waiver is given pursuant to Section 46205 if a claim therefor is filed with the board before the expiration of the period agreed upon.",
    "(c) If the board has made a determination under Article 2 (commencing with Section 46201), Article 3 (commencing with Section 46251), or Article 4 (commencing with Section 46301) of Chapter 3, and if a person’s claim for refund was filed timely within the applicable six-month period specified by subdivision (a) or (b), that claim for refund shall be deemed to also apply to that person’s later payments in full or partial satisfaction of that determination."]
  -- CA:50140@RTC50140.200154350
  | .ca50140 =>
    ["(a) Except as provided in subdivision (b), the board shall not approve a refund three years after the due date of the payment for the period for which the overpayment was made, or, with respect to determinations made under Article 2 (commencing with Section 50113) of Chapter 3, after six months from the date the determinations have become final, or after six months from the date of overpayment, whichever period expires later, unless a claim therefor is filed with the board within that period. The board shall not approve a credit after the expiration of that period, unless a claim for credit is filed with the board within that period.",
    "(b) A refund may be approved by the board for any period for which a waiver is given under Section 50113.2 if a claim is filed with the board before the expiration of the period agreed upon.",
    "(c) Every claim for refund or credit shall be in writing and shall state the specific grounds upon which the claim is founded."]
  -- CA:55222@RTC55222.200154353
  | .ca55222 =>
    ["(a) Except as provided in subdivision (b), no refund shall be approved by the board after three years from the due date of the payment for the period for which the overpayment was made, or, with respect to determinations made under Article 2 (commencing with Section 55061) of Chapter 3, after six months from the date the determinations have become final, or six months from the date of overpayment, whichever period expires later, unless a claim therefor is filed with the board within that period. No credit shall be approved by the board after the expiration of that period, unless a claim for credit is filed with the board within that period or unless the credit relates to a period for which a waiver is given pursuant to Section 55064.",
    "(b) A refund may be approved by the board for any period for which a waiver is given under Section 55064 if a claim therefor is filed with the board before the expiration of the period agreed upon.",
    "(c) Every claim for refund or credit shall be in writing and shall state the specific grounds upon which the claim is founded."]
  -- CA:60522@RTC60522.199491217
  | .ca60522 =>
    ["(a) Except as provided in subdivision (b), no refund under Section 60521 shall be approved by the board after three years from the last day of the month following the reporting period for which the overpayment was made, or, with respect to determinations made under Article 2 (commencing with Section 60301), Article 3 (commencing with Section 60310), or Article 4 (commencing with Section 60330) of Chapter 6, after six months from the date the determinations became final, or after six months from the date of overpayment, whichever period expires the later, unless a claim therefor is filed with the board within that period. No credit shall be approved by the board after the expiration of the period unless a claim for credit is filed with the board within that period or unless the claim relates to a period for which a waiver has been given pursuant to Section 60317.",
    "(b) A refund may be approved by the board for any period for which a waiver is given under Section 60317 if a claim therefor is filed with the board before the expiration of the period agreed upon."]
  -- CA:9152@RTC9152.199555530
  | .ca9152 =>
    ["(a) Except as provided in subdivision (b), no refund shall be approved by the board after three years from the last day of the month following the reporting period for which the overpayment was made, or, with respect to determinations made under Article 2 (commencing with Section 8776), Article 3 (commencing with Section 8801), or Article 4 (commencing with Section 8826) of Chapter 4, after six months from the date the determinations became final, or after six months from the date of overpayment, whichever period expires later, unless a claim therefor is filed with the board within that period. No credit shall be approved by the board after the expiration of that period unless a claim for credit is filed with the board within that period or unless the claim relates to a period for which a waiver has been given pursuant to Section 8783.",
    "(b) A refund may be approved by the board for any period for which a waiver is given under Section 8783 if a claim therefor is filed with the board before the expiration of the period agreed upon."]
  -- CA:6902@RTC6902.19929026
  | .ca6902 =>
    ["(a) (1) For persons required to file returns on other than an annual basis, except as provided in subdivision (b) no refund shall be approved by the board after three years from the last day of the month following the close of the quarterly period for which the overpayment was made, or, with respect to determinations made under Article 2 (commencing with Section 6481), Article 3 (commencing with Section 6511), or Article 4 (commencing with Section 6536) of Chapter 5 of this part, after six months from the date the determinations become final, or after six months from the date of overpayment, whichever period expires the later, unless a claim therefor is filed with the board within that period.",
    "(2) For persons required to file returns on an annual basis, except as provided in subdivision (b) no refund shall be approved by the board after three years from the last day of the calendar month following the one-year period for which the overpayment was made, or with respect to determinations made under Article 2 (commencing with Section 6481), Article 3 (commencing with Section 6511), or Article 4 (commencing with Section 6536) of Chapter 5, after six months from the date the determinations become final, or after six months from the date of overpayment, whichever period expires the later, unless a claim therefor is filed with the board within that period. No credit shall be approved by the board after the expiration of that period unless a claim for credit is filed with the board within that period, or unless the credit relates to a period for which a waiver is given pursuant to Section 6488.",
    "(b) A refund may be approved by the board for any period for which a waiver is given under Section 6488 if a claim therefor is filed with the board before the expiration of the period agreed upon."]
  -- CA:8128@RTC8128.2000105334
  | .ca8128 =>
    ["(a) Except as provided in subdivision (b) no refund under this article shall be approved by the board after three years from the last day of the month following the month for which the overpayment was made, or with respect to determinations made under Article 3, 4, or 5 of Chapter 5 of this part, after six months from the date the determinations become final, or after six months from the date of overpayment, whichever period expires the later, unless a claim therefor is filed with the board within that period. No credit shall be approved by the board after the expiration of that period unless a claim for credit is filed with the board within that period, or unless the credit relates to a period for which a waiver is given pursuant to Section 7676.",
    "(b) A refund may be approved by the board for any period for which a waiver is given under Section 7676 if a claim therefor is filed with the board before the expiration of the period agreed upon."]
  -- CA:30362.2@RTC30362.2.2016983
  | .ca30362x2 =>
    ["(a) A claim for refund that is otherwise valid under Sections 30362 and 30363 that is made in the case in which the amount of tax determined has not been paid in full shall be deemed to be a timely filed claim for refund with respect to all subsequent payments applied to that determination.",
    "(b) For purposes of this section, “amount of tax determined” means an amount of tax, interest, or penalty, with respect to a single determination made under Article 2 (commencing with Section 30201), Article 3 (commencing with Section 30221), or Article 4 (commencing with Section 30241) of Chapter 4.",
    "(c) This section shall apply to all claims for refund on or after the effective date of the act adding this section."]
  -- CA:32402.3@RTC32402.3.2016984
  | .ca32402x3 =>
    ["(a) A claim for refund that is otherwise valid under Section 32402 that is made in the case in which the amount of tax determined has not been paid in full shall be deemed to be a timely filed claim for refund with respect to all subsequent payments applied to that determination.",
    "(b) For purposes of this section, “amount of tax determined” means an amount of tax, interest, or penalty, with respect to a single determination made under Article 2 (commencing with Section 32271), Article 3 (commencing with Section 32291), or Article 5 (commencing with Section 32311) of Chapter 6.",
    "(c) This section shall apply to all claims for refund on or after the effective date of the act adding this section."]
  -- CA:40112.3@RTC40112.3.2016985
  | .ca40112x3 =>
    ["(a) A claim for refund that is otherwise valid under Sections 40112 and 40113 that is made in the case in which the amount of surcharge determined has not been paid in full shall be deemed to be a timely filed claim for refund with respect to all subsequent payments applied to that determination.",
    "(b) For purposes of this section, “amount of surcharge determined” means an amount of surcharge, interest, or penalty, with respect to a single determination made under Article 3 (commencing with Section 40071) or Article 4 (commencing with Section 40081) of Chapter 4.",
    "(c) This section shall apply to all claims for refund on or after the effective date of the act adding this section."]
  -- CA:41101.3@RTC41101.3.202274730
  | .ca41101x3 =>
    ["(a) A claim for refund that is otherwise valid under Sections 41101 and 41102 that is made in the case in which the amount of surcharges determined has not been paid in full shall be deemed to be a timely filed claim for refund with respect to all subsequent payments applied to that determination.",
    "(b) For purposes of this section, “amount of surcharges determined” means an amount of surcharges, interest, or penalty, with respect to a single determination made under Article 3 (commencing with Section 41070) or Article 4 (commencing with Section 41080) of Chapter 4.",
    "(c) This section shall apply to all claims for refund on or after the effective date of the act adding this section."]
  -- CA:43452.3@RTC43452.3.2016987
  | .ca43452x3 =>
    ["(a) A claim for refund that is otherwise valid under Section 43452 that is made in the case in which the amount of tax determined has not been paid in full shall be deemed to be a timely filed claim for refund with respect to all subsequent payments applied to that determination.",
    "(b) For purposes of this section, “amount of tax determined” means an amount of tax, interest, or penalty, with respect to a single determination made under Article 2 (commencing with Section 43201) or Article 5 (commencing with Section 43350) of Chapter 3.",
    "(c) This section shall apply to all claims for refund on or after the effective date of the act adding this section."]
  -- CA:45652.3@RTC45652.3.2016988
  | .ca45652x3 =>
    ["(a) A claim for refund that is otherwise valid under Section 45652 that is made in the case in which the amount of fee determined has not been paid in full shall be deemed to be a timely filed claim for refund with respect to all subsequent payments applied to that determination.",
    "(b) For purposes of this section, “amount of fee determined” means an amount of fee, interest, or penalty, with respect to a single determination made under Article 2 (commencing with Section 45201) or Article 4 (commencing with Section 45351) of Chapter 3.",
    "(c) This section shall apply to all claims for refund on or after the effective date of the act adding this section."]
  -- CA:46502.3@RTC46502.3.2016989
  | .ca46502x3 =>
    ["(a) A claim for refund that is otherwise valid under Sections 46502 and 46503 that is made in the case in which the amount of fee determined has not been paid in full shall be deemed to be a timely filed claim for refund with respect to all subsequent payments applied to that determination.",
    "(b) For purposes of this section, “amount of fee determined” means an amount of fee, interest, or penalty, with respect to a single determination made under Article 2 (commencing with Section 46201), Article 3 (commencing with Section 46251), or Article 4 (commencing with Section 46301) of Chapter 3.",
    "(c) This section shall apply to all claims for refund on or after the effective date of the act adding this section."]
  -- CA:50140.3@RTC50140.3.20169810
  | .ca50140x3 =>
    ["(a) A claim for refund that is otherwise valid under Section 50140 that is made in the case in which the amount of fee determined has not been paid in full shall be deemed to be a timely filed claim for refund with respect to all subsequent payments applied to that determination.",
    "(b) For purposes of this section, “amount of fee determined” means an amount of fee, interest, or penalty, with respect to a single determination made under Article 2 (commencing with Section 50113) or Article 4 (commencing with Section 50120.1) of Chapter 3.",
    "(c) This section shall apply to all claims for refund on or after the effective date of the act adding this section."]
  -- CA:55222.3@RTC55222.3.20169811
  | .ca55222x3 =>
    ["(a) A claim for refund that is otherwise valid under Section 55222 that is made in the case in which the amount of fee determined has not been paid in full shall be deemed to be a timely filed claim for refund with respect to all subsequent payments applied to that determination.",
    "(b) For purposes of this section, “amount of fee determined” means an amount of fee, interest, or penalty, with respect to a single determination made under Article 2 (commencing with Section 55061) or Article 4 (commencing with Section 55101) of Chapter 3.",
    "(c) This section shall apply to all claims for refund on or after the effective date of the act adding this section."]
  -- CA:60522.3@RTC60522.3.20169812
  | .ca60522x3 =>
    ["(a) A claim for refund that is otherwise valid under Sections 60522 and 60523 that is made in the case in which the amount of tax determined has not been paid in full shall be deemed to be a timely filed claim for refund with respect to all subsequent payments applied to that determination.",
    "(b) For purposes of this section, “amount of tax determined” means an amount of tax, interest, or penalty, with respect to a single determination made under Article 2 (commencing with Section 60301), Article 3 (commencing with Section 60310), or Article 4 (commencing with Section 60330) of Chapter 6.",
    "(c) This section shall apply to all claims for refund on or after the effective date of the act adding this section."]
  -- CA:6902.6@RTC6902.6.2016981
  | .ca6902x6 =>
    ["(a) A claim for refund that is otherwise valid under Sections 6902 and 6904 that is made in the case in which the amount of tax determined has not been paid in full shall be deemed to be a timely filed claim for refund with respect to all subsequent payments applied to that determination.",
    "(b) For purposes of this section, “amount of tax determined” means an amount of tax, interest, or penalty, with respect to a single determination made under Article 2 (commencing with Section 6481), Article 3 (commencing with Section 6511), or Article 4 (commencing with Section 6536) of Chapter 5.",
    "(c) This section shall apply only to claims for refunds made on or after the effective date of the act adding this section."]
  -- CA:9152.3@RTC9152.3.2016982
  | .ca9152x3 =>
    ["(a) A claim for refund that is otherwise valid under Sections 9152 and 9153 that is made in the case in which the amount of tax determined has not been paid in full shall be deemed to be a timely filed claim for refund with respect to all subsequent payments applied to that determination.",
    "(b) For purposes of this section, “amount of tax determined” means an amount of tax, interest, or penalty, with respect to a single determination made under Article 2 (commencing with Section 8776), Article 3 (commencing with Section 8801), or Article 4 (commencing with Section 8826) of Chapter 4.",
    "(c) This section shall apply to all claims for refund on or after the effective date of the act adding this section."]
  -- CA:19221@RTC19221.1995691
  | .ca19221 =>
    ["(a) If any taxpayer or person fails to pay any liability imposed under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) at the time that it becomes due and payable, the amount thereof, (including any interest, additional amount, addition to tax, or penalty, together with any costs that may accrue in addition thereto) shall thereupon be a perfected and enforceable state tax lien. This lien is subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code.",
    "(b) For the purpose of this section, amounts are “due and payable” on the following dates:",
    "(1) For amounts of any liability disclosed on a return filed on or before the date payment is due (with regard to any extension of time to pay), the date the amount is established on the records of the Franchise Tax Board, except that in no case will it be prior to the day after the payment due date;",
    "(2) For amounts of any liability disclosed on a return filed after the date payment is due (with regard to any extension of time to pay), the date the amount is established on the records of the Franchise Tax Board;",
    "(3) For amounts of any liability determined under Section 19081 or 19082 (pertaining to jeopardy assessments), the date the notice of the Franchise Tax Board’s finding is mailed or issued;",
    "(4) For all other amounts of liability, the date the assessment is final.",
    "(c) Notwithstanding subdivision (a), during any period that Section 362 of Title 11 of the United States Code applies, any tax lien that would otherwise attach to property by reason of subdivision (a) shall not take effect, unless the tax is a debt of the debtor that will not be discharged in the bankruptcy proceeding and the property or its proceeds are transferred out of the bankruptcy estate to, or otherwise revested in, the debtor."]
  -- CA:30322@RTC30322.198060054
  | .ca30322 =>
    ["(a) If any person fails to pay any amount imposed under this part at the time that it becomes due and payable, the amount thereof, including penalties and interest, together with any costs in addition thereto, shall thereupon be a perfected and enforceable state tax lien. Such a lien is subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code.",
    "(b) For the purpose of this section, amounts are “due and payable” on the following dates:",
    "(1) For amounts disclosed on a return received by the board before the date the return is delinquent, the date the return would have been delinquent;",
    "(2) For amounts disclosed on a return filed on or after the date the return is delinquent, the date the return is received by the board;",
    "(3) For amounts determined under Section 30241 (pertaining to jeopardy assessments), the date the notice of the board’s finding is mailed or issued;",
    "(4) For all other amounts, the date the assessment is final."]
  -- CA:32363@RTC32363.198060059
  | .ca32363 =>
    ["(a) If any person fails to pay any amount imposed under this part at the time that it becomes due and payable, the amount thereof, including penalties and interest, together with any costs in addition thereto, shall thereupon be a perfected and enforceable state tax lien. Such a lien is subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code.",
    "(b) For the purpose of this section, amounts are “due and payable” on the following dates:",
    "(1) For amounts disclosed on a return received by the board before the date the return is delinquent, the date the return would have been delinquent;",
    "(2) For amounts disclosed on a return filed on or after the date the return is delinquent, the date the return is received by the board;",
    "(3) For amounts determined under Section 32311 (pertaining to jeopardy assessments), the date the notice of the board’s finding is mailed or issued;",
    "(4) For all other amounts, the date the assessment is final."]
  -- CA:38532@RTC38532.198060062.4
  | .ca38532 =>
    ["(a) If any amount required to be paid to the state under this part is not paid at the time that it becomes due and payable, the amount thereof, including penalties and interest, together with any costs in addition thereto, shall thereupon be a perfected and enforceable state tax lien. Such a lien is subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code.",
    "(b) For the purpose of this section, amounts are “due and payable” on the following dates:",
    "(1) For amounts disclosed on a return received by the board before the date the return is delinquent, the date the return would have been delinquent.",
    "(2) For amounts disclosed on a return filed on or after the date the return is delinquent, the date the return is received by the board.",
    "(3) For amounts received under Section 38431 (pertaining to jeopardy assessments), the date the notice of the board’s finding is mailed or issued.",
    "(4) For all other amounts, the date the assessment is final."]
  -- CA:40158@RTC40158.1982158928
  | .ca40158 =>
    ["(a) If any person fails to pay any amount imposed under this part at the time that it becomes due and payable, the amount thereof, including penalties and interest, together with any costs in addition thereto, shall thereupon be a perfected and enforceable state tax lien. Such a lien is subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code.",
    "(b) For the purpose of this section, amounts are “due and payable” on the following dates:",
    "(1) For amounts disclosed on a return received by the board before the date the return is delinquent, the date the return would have been delinquent.",
    "(2) For amounts disclosed on a return filed on or after the date the return is delinquent, the date the return is received by the board.",
    "(3) For all other amounts, the date the assessment is final."]
  -- CA:41124.1@RTC41124.1.2021432121
  | .ca41124x1 =>
    ["(a) If any person fails to pay any amount imposed under this part at the time that it becomes due and payable, the amount thereof, including penalties and interest, together with any costs in addition thereto, shall thereupon be a perfected and enforceable state tax lien. Such a lien is subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code.",
    "(b) For the purpose of this section, amounts are “due and payable” on the following dates:",
    "(1) For amounts disclosed on a return received by the department before the date the return is delinquent, the date the return would have been delinquent.",
    "(2) For amounts disclosed on a return filed on or after the date the return is delinquent, the date the return is received by the department.",
    "(3) For all other amounts, the date the assessment is final."]
  -- CA:43413@RTC43413.19817563
  | .ca43413 =>
    ["(a) If any person fails to pay any amount imposed pursuant to this part at the time that it becomes due and payable, the amount thereof, including penalties and interest, together with any costs in addition thereto, shall thereupon be a perfected and enforceable state tax lien. Such a lien is subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code.",
    "(b) For the purpose of this section, amounts are “due and payable” on the following dates:",
    "(1) For amounts disclosed on a return received by the board before the date the return is delinquent, the date the return would have been delinquent.",
    "(2) For amounts disclosed on a return filed on or after the date the return is delinquent, the date the return is received by the board.",
    "(3) For amounts determined under Section 43350 (pertaining to jeopardy assessments), the date the notice of the board’s finding is mailed or issued.",
    "(4) For all other amounts, the date the assessment is final."]
  -- CA:45451@RTC45451.2006538633
  | .ca45451 =>
    ["(a) If any person fails to pay any amount imposed pursuant to this part at the time that it becomes due and payable, the amount thereof, including penalties and interest, together with any costs in addition thereto, shall thereupon be a perfected and enforceable state tax lien. A lien is subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code.",
    "(b) For the purpose of this section, amounts are due and payable on the following dates:",
    "(1) For amounts disclosed on a report received by the board before the date the return is delinquent, the date the amount would have been due and payable.",
    "(2) For amounts disclosed on a report filed on or after the date the return is delinquent, the date the return is received by the board or the year following the fee due date pursuant to Section 45151, whichever is later.",
    "(3) For amounts determined under Section 45351, pertaining to jeopardy assessments, the date the notice of the board’s finding is mailed or issued.",
    "(4) For all other amounts, the date the assessment is final."]
  -- CA:46421@RTC46421.19913006
  | .ca46421 =>
    ["(a) If any person fails to pay any amount imposed pursuant to this part at the time that it becomes due and payable, the amount thereof, including penalties and interest, together with any costs in addition thereto, shall thereupon be a perfected and enforceable lien. The lien shall be subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code.",
    "(b) For the purpose of this section, amounts are “due and payable” on the following dates:",
    "(1) For amounts disclosed on a return received by the board before the date the return is delinquent, the date the amount would have been due and payable.",
    "(2) For amounts disclosed on a return filed on or after the date the return is delinquent, the date the return is received by the board.",
    "(3) For amounts determined under Section 46301 pertaining to jeopardy assessments, the date the notice of the board’s finding is mailed or issued.",
    "(4) For all other amounts, the date the assessment is final."]
  -- CA:50123@RTC50123.1990136660
  | .ca50123 =>
    ["If any person fails to pay any amount imposed pursuant to this part at the time that it becomes due and payable, the amount, including interest and penalties, together with any costs in addition to the amount, are a perfected and enforceable state tax lien which is subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code."]
  -- CA:55141@RTC55141.19924071
  | .ca55141 =>
    ["(a) If any person fails to pay any amount imposed pursuant to this part at the time that it becomes due and payable, the amount thereof, including penalties and interest, together with any costs in addition thereto, shall thereupon be a perfected and enforceable state tax lien. Such a lien is subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code.",
    "(b) For the purpose of this section, amounts are “due and payable” on the following dates:",
    "(1) For amounts disclosed on a return received by the board before the date the return is delinquent, the date the return would have been delinquent.",
    "(2) For amounts disclosed on a return filed on or after the date the return is delinquent, the date the return is received by the board.",
    "(3) For amounts determined under Section 55101, the date the notice of the board’s finding is mailed or issued.",
    "(4) For all other amounts, the date the assessment is final."]
  -- CA:60445@RTC60445.199491217
  | .ca60445 =>
    ["(a) If any person fails to pay any amount imposed under this part at the time that it becomes due and payable, the amount thereof, including penalties and interest, together with any costs in addition thereto, shall thereupon be a perfected and enforceable state tax lien. That lien is subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code.",
    "(b) For the purpose of this section, amounts are “due and payable” on the following dates:",
    "(1) For amounts disclosed on a return received by the board before the date the return is delinquent, the date the return would have been delinquent.",
    "(2) For amounts disclosed on a return filed on or after the date the return is delinquent, the date the return is received by the board.",
    "(3) For amounts determined under Section 60330 (pertaining to jeopardy assessments), the date the notice of the board’s finding is mailed or issued.",
    "(4) For all other amounts, the date the assessment is final."]
  -- CA:7872@RTC7872.198060023
  | .ca7872 =>
    ["(a) If any person fails to pay any amount imposed under this part at the time that it becomes due and payable, the amount thereof, including penalties and interest, together with any costs in addition thereto, shall thereupon be a perfected and enforceable state tax lien. Such a lien is subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code.",
    "(b) For the purpose of this section, amounts are “due and payable” on the following dates:",
    "(1) For amounts disclosed on a return received by the board before the date the return is delinquent, the date the return would have been delinquent;",
    "(2) For amounts disclosed on a return filed on or after the date the return is delinquent, the date the return is received by the board;",
    "(3) For amounts determined under Section 7698 (pertaining to jeopardy assessments), the date the notice of the board’s finding is mailed or issued;",
    "(4) For all other amounts, the date the assessment is final."]
  -- CA:8996@RTC8996.198060028
  | .ca8996 =>
    ["(a) If any person fails to pay any amount imposed under this part at the time that it becomes due and payable, the amount thereof, including penalties and interest, together with any costs in addition thereto, shall thereupon be a perfected and enforceable state tax lien. Such a lien is subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code.",
    "(b) For the purpose of this section, amounts are “due and payable” on the following dates:",
    "(1) For amounts disclosed on a return received by the board before the date the return is delinquent, the date the return would have been delinquent;",
    "(2) For amounts disclosed on a return filed on or after the date the return is delinquent, the date the return is received by the board;",
    "(3) For amounts determined under Section 8826 (pertaining to jeopardy assessments), the date the notice of the board’s finding is mailed or issued;",
    "(4) For all other amounts, the date the assessment is final."]
  -- CA:6757@RTC6757.19949037
  | .ca6757 =>
    ["(a) If any person fails to pay any amount imposed under this part at the time that it becomes due and payable, the amount thereof, including penalties and interest, together with any costs in addition thereto, shall thereupon be a perfected and enforceable state tax lien. The lien is subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code.",
    "(b) For the purpose of this section, amounts are “due and payable” on the following dates:",
    "(1) For amounts disclosed on a return received by the board before the date the return is delinquent, the date the return would have been delinquent;",
    "(2) For amounts disclosed on a return filed on or after the date the return is delinquent, the date the return is received by the board;",
    "(3) For amounts determined under Section 6536 (pertaining to jeopardy assessments), the date the notice of the board’s finding is mailed or issued;",
    "(4) For all other amounts, the date the assessment is final.",
    "(c) The lien provided by this section shall not arise during any period that Section 362 of the United States Bankruptcy Code applies to the person against whom the lien would otherwise apply."]
  -- CA:19222@RTC19222.19933126
  | .ca19222 =>
    ["For the purposes of this section, if any certified, treasurer's, or cashier’s check (or other guaranteed draft), or any money order received in payment of any liability imposed under Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part is not duly paid, the state shall, in addition to its right to exact payment from the party originally indebted therefor, have a perfected and enforceable state tax lien for the amount of that check (or draft) upon all the assets of the financial institution on which drawn or for the amount of that money order upon all the assets of the issuer thereof. The lien referred to in the preceding sentence shall be subject to Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code."]
  -- CA:32364@RTC32364.2006538628
  | .ca32364 =>
    ["(a) If the board determines that the amount of tax, interest, and penalties are sufficiently secured by a lien on other property or that the release or subordination of the lien imposed under this article will not jeopardize the collection of the amount of the tax, interest, and penalties, the board may at any time release all or any portion of the property subject to the lien from the lien or may subordinate the lien to other liens and encumbrances.",
    "(b) If the board finds that the liability represented by the lien imposed under this article, including any interest accrued thereon, is legally unenforceable, the board may release the lien.",
    "(c) A certificate by the board to the effect that any property has been released from a lien or that the lien has been subordinated to other liens and encumbrances is conclusive evidence that the property has been released or that the lien has been subordinated as provided in the certificate."]
  -- CA:38525@RTC38525.198518614
  | .ca38525 =>
    ["(a) If the board determines that the amount of tax, interest, and penalties are sufficiently secured by a lien or other property or that the release or subordination of the lien imposed under this article will not jeopardize the collection of the amount of the tax, interest, and penalties, the board may at any time release all or any portion of the property subject to the lien from the lien or may subordinate the lien to other liens and encumbrances.",
    "(b) If the board finds that the liability represented by the lien imposed under this article, including any interest accrued thereon, is legally unenforceable, the board may release the lien.",
    "(c) A certificate by the board to the effect that any property has been released from a lien or that the lien has been subordinated to other liens and encumbrances is conclusive evidence that the property has been released or that the lien has been subordinated as provided in the certificate."]
  -- CA:43414@RTC43414.19817563
  | .ca43414 =>
    ["(a) If the board determines that the amount of tax, interest, and penalties are sufficiently secured by a lien on other property or that the release or subordination of the lien imposed under this article will not jeopardize the collection of the amount of the tax, interest, and penalties, the board may at any time release all or any portion of the property subject to the lien from the lien or may subordinate the lien to other liens and encumbrances.",
    "(b) If the board finds that the liability represented by the lien imposed under this article, including any interest accrued thereon, is legally unenforceable, the board may release the lien.",
    "(c) A certificate by the board to the effect that any property has been released from a lien or that the lien has been subordinated to other liens and encumbrances is conclusive evidence that such property has been released or that the lien has been subordinated as provided in the certificate."]
  -- CA:45452@RTC45452.198713196
  | .ca45452 =>
    ["(a) If the board determines that the amount of any fee, interest, and penalties are sufficiently secured by a lien on other property or that the release or subordination of the lien imposed under this article will not jeopardize the collection of the amount of the fee, interest, and penalties, the board may at any time release all or any portion of the property subject to the lien from the lien or may subordinate the lien to other liens and encumbrances.",
    "(b) If the board finds that the liability represented by the lien imposed under this article, including any interest accrued thereon, is legally unenforceable, the board may release the lien.",
    "(c) A certificate by the board to the effect that any property has been released from a lien or that the lien has been subordinated to other liens and encumbrances is conclusive evidence that the property has been released or that the lien has been subordinated, as provided in the certificate."]
  -- CA:46422@RTC46422.19913006
  | .ca46422 =>
    ["(a) If the board determines that the amount of fee, interest, and penalties are sufficiently secured by a lien on other property or that the release or subordination of the lien imposed under this article will not jeopardize the collection of the amount of the fee, interest, and penalties, the board may at any time release all or any portion of the property subject to the lien from the lien or may subordinate the lien to other liens and encumbrances.",
    "(b) If the board finds that the liability represented by the lien imposed under this article, including any interest accrued thereon, is legally unenforceable, the board may release the lien.",
    "(c) A certificate by the board to the effect that any property has been released from a lien or that the lien has been subordinated to other liens and encumbrances is conclusive evidence that the property has been released or that the lien has been subordinated as provided in the certificate."]
  -- CA:50124@RTC50124.2006538636
  | .ca50124 =>
    ["(a) If the board determines that the amount of any fees, interest, and penalties are sufficiently secured by a lien on other property or that the release or subordination of the lien imposed under this article will not jeopardize the collection of the amount of the fees and penalties, the board may at any time release all, or any portion of, the property subject to the lien from the lien or may subordinate the lien to other liens and encumbrances.",
    "(b) If the board finds the liability represented by the lien imposed under this article is legally unenforceable, the board may release the lien.",
    "(c) A certificate by the board that any property has been released from a lien or that the lien has been subordinated to other liens and encumbrances is conclusive evidence that the property has been released or that the lien has been subordinated, as provided in the certificate."]
  -- CA:55142@RTC55142.19924071
  | .ca55142 =>
    ["(a) If the board determines that the amount of the fee, interest, and penalties are sufficiently secured by a lien on other property or that the release or subordination of the lien imposed under this article will not jeopardize the collection of the amount of the fee, interest, and penalties, the board may at any time release all or any portion of the property subject to the lien from the lien or may subordinate the lien to other liens and encumbrances.",
    "(b) If the board finds that the liability represented by the lien imposed under this article, including any interest accrued thereon, is legally unenforceable, the board may release the lien.",
    "(c) A certificate by the board to the effect that any property has been released from a lien or that the lien has been subordinated to other liens and encumbrances, is conclusive evidence that the property has been released or that the lien has been subordinated as provided in the certificate."]
  -- CA:6740@RTC6740.198060015.5
  | .ca6740 =>
    ["(a) If the board determines that the amount of tax, interest, and penalties are sufficiently secured by a lien on other property or that the release or subordination of the lien imposed under this article will not jeopardize the collection of the amount of the tax, interest, and penalties, the board may at any time release all or any portion of the property subject to the lien from the lien or may subordinate the lien to other liens and encumbrances.",
    "(b) If the board finds that the liability represented by the lien imposed under this article, including any interest accrued thereon, is legally unenforceable, the board may release the lien.",
    "(c) A certificate by the board to the effect that any property has been released from a lien or that the lien has been subordinated to other liens and encumbrances is conclusive evidence that such property has been released or that the lien has been subordinated as provided in the certificate."]
  -- CA:30459.5@RTC30459.5.202247437
  | .ca30459x5 =>
    ["(a) At least 30 days prior to the filing or recording of liens under Chapter 14 (commencing with Section 7150) or Chapter 14.5 (commencing with Section 7220) of Division 7 of Title 1 of the Government Code, the department shall mail to the taxpayer a preliminary notice. The notice shall specify the statutory authority of the department for filing or recording the lien, indicate the earliest date on which the lien may be filed or recorded, and state the remedies available to the taxpayer to prevent the filing or recording of the lien. In the event tax liens are filed for the same liability in multiple counties, only one preliminary notice shall be sent.",
    "(b) The preliminary notice required by this section shall not apply to jeopardy determinations issued under Article 4 (commencing with Section 30241) of Chapter 4.",
    "(c) If the department determines that filing a lien was in error, it shall mail a release to the taxpayer and the entity recording the lien as soon as possible, but no later than seven days, after this determination and receipt of lien recording information. The release shall contain a statement that the lien was filed in error. In the event the erroneous lien is obstructing a lawful transaction, the department shall immediately issue a release of lien to the taxpayer and the entity recording the lien.",
    "(d) When the department releases a lien erroneously filed, notice of that fact shall be mailed to the taxpayer and, upon the request of the taxpayer, a copy of the release shall be mailed to the major credit reporting companies in the county where the lien was filed.",
    "(e) (1) The department may release or subordinate a lien if the department determines any of the following:",
    "(A) Release or subordination will facilitate the collection of the tax liability.",
    "(B) Release or subordination will be in the best interest of the state and the taxpayer.",
    "(C) Release or subordination will be in the best interest of the state and another person that is not the taxpayer but that holds an interest with the taxpayer in the property that is subject to the lien.",
    "(2) The amendments added to this subdivision do not constitute a change in, and are declaratory of, existing law."]
  -- CA:32475@RTC32475.2006538629
  | .ca32475 =>
    ["(a) At least 30 days prior to the filing or recording of liens under Chapter 14 (commencing with Section 7150) or Chapter 14.5 (commencing with Section 7220) of Division 7 of Title 1 of the Government Code, the board shall mail to the taxpayer a preliminary notice. The notice shall specify the statutory authority of the board for filing or recording the lien, indicate the earliest date on which the lien may be filed or recorded, and state the remedies available to the taxpayer to prevent the filing or recording of the lien. In the event tax liens are filed for the same liability in multiple counties, only one preliminary notice shall be sent.",
    "(b) The preliminary notice required by this section shall not apply to jeopardy determinations issued under Article 5 (commencing with Section 32311) of Chapter 6.",
    "(c) If the board determines that filing a lien was in error, it shall mail a release to the taxpayer and the entity recording the lien as soon as possible, but no later than seven days, after this determination and receipt of lien recording information. The release shall contain a statement that the lien was filed in error. In the event the erroneous lien is obstructing a lawful transaction, the board shall immediately issue a release of lien to the taxpayer and the entity recording the lien.",
    "(d) When the board releases a lien erroneously filed, notice of that fact shall be mailed to the taxpayer and, upon the request of the taxpayer, a copy of the release shall be mailed to the major credit reporting companies in the county where the lien was filed.",
    "(e) The board may release or subordinate a lien if the board determines that the release or subordination will facilitate the collection of the tax liability or will be in the best interest of the state and the taxpayer."]
  -- CA:40215@RTC40215.202247456
  | .ca40215 =>
    ["(a) At least 30 days prior to the filing or recording of liens under Chapter 14 (commencing with Section 7150) or Chapter 14.5 (commencing with Section 7220) of Division 7 of Title 1 of the Government Code, the department shall mail to the taxpayer a preliminary notice. The notice shall specify the statutory authority of the department for filing or recording the lien, indicate the earliest date on which the lien may be filed or recorded, and state the remedies available to the taxpayer to prevent the filing or recording of the lien. In the event tax liens are filed for the same liability in multiple counties, only one preliminary notice shall be sent.",
    "(b) If the department determines that filing a lien was in error, it shall mail a release to the taxpayer and the entity recording the lien as soon as possible, but no later than seven days, after this determination and receipt of lien recording information. The release shall contain a statement that the lien was filed in error. In the event the erroneous lien is obstructing a lawful transaction, the department shall immediately issue a release of lien to the taxpayer and the entity recording the lien.",
    "(c) When the department releases a lien erroneously filed, notice of that fact shall be mailed to the taxpayer and, upon the request of the taxpayer, a copy of the release shall be mailed to the major credit reporting companies in the county where the lien was filed.",
    "(d) (1) The department may release or subordinate a lien if the department determines any of the following:",
    "(A) Release or subordination will facilitate the collection of the tax liability.",
    "(B) Release or subordination will be in the best interest of the state and the taxpayer.",
    "(C) Release or subordination will be in the best interest of the state and another person that is not the taxpayer but that holds an interest with the taxpayer in the property that is subject to the lien.",
    "(2) The amendments added to this subdivision do not constitute a change in, and are declaratory of, existing law."]
  -- CA:41175@RTC41175.202247466
  | .ca41175 =>
    ["(a) At least 30 days prior to the filing or recording of liens under Chapter 14 (commencing with Section 7150) or Chapter 14.5 (commencing with Section 7220) of Division 7 of Title 1 of the Government Code, the department shall mail to the taxpayer a preliminary notice. The notice shall specify the statutory authority of the department for filing or recording the lien, indicate the earliest date on which the lien may be filed or recorded, and state the remedies available to the taxpayer to prevent the filing or recording of the lien. In the event tax liens are filed for the same liability in multiple counties, only one preliminary notice shall be sent.",
    "(b) If the department determines that filing a lien was in error, it shall mail a release to the taxpayer and the entity recording the lien as soon as possible, but no later than seven days, after this determination and receipt of lien recording information. The release shall contain a statement that the lien was filed in error. In the event the erroneous lien is obstructing a lawful transaction, the department shall immediately issue a release of lien to the taxpayer and the entity recording the lien.",
    "(c) When the department releases a lien erroneously filed, notice of that fact shall be mailed to the taxpayer and, upon the request of the taxpayer, a copy of the release shall be mailed to the major credit reporting companies in the county where the lien was filed.",
    "(d) (1) The department may release or subordinate a lien if the department determines any of the following:",
    "(A) Release or subordination will facilitate the collection of the surcharge liability.",
    "(B) Release or subordination will be in the best interest of the state and the taxpayer.",
    "(C) Release or subordination will be in the best interest of the state and another person that is not the taxpayer but that holds an interest with the taxpayer in the property that is subject to the lien.",
    "(2) The amendments added to this subdivision do not constitute a change in, and are declaratory of, existing law."]
  -- CA:43526@RTC43526.202247473
  | .ca43526 =>
    ["(a) At least 30 days prior to the filing or recording of liens under Chapter 14 (commencing with Section 7150) or Chapter 14.5 (commencing with Section 7220) of Division 7 of Title 1 of the Government Code, the California Department of Tax and Fee Administration shall mail to the taxpayer a preliminary notice. The notice shall specify the statutory authority of the California Department of Tax and Fee Administration for filing or recording the lien, indicate the earliest date on which the lien may be filed or recorded, and state the remedies available to the taxpayer to prevent the filing or recording of the lien. In the event tax liens are filed for the same liability in multiple counties, only one preliminary notice shall be sent.",
    "(b) The preliminary notice required by this section shall not apply to jeopardy determinations issued under Article 5 (commencing with Section 43350) of Chapter 3.",
    "(c) If the California Department of Tax and Fee Administration determines that filing a lien was in error, it shall mail a release to the taxpayer and the entity recording the lien as soon as possible, but no later than seven days, after this determination and receipt of lien recording information. The release shall contain a statement that the lien was filed in error. In the event the erroneous lien is obstructing a lawful transaction, the California Department of Tax and Fee Administration shall immediately issue a release of lien to the taxpayer and the entity recording the lien.",
    "(d) When the California Department of Tax and Fee Administration releases a lien erroneously filed, notice of that fact shall be mailed to the taxpayer and, upon the request of the taxpayer, a copy of the release shall be mailed to the major credit reporting companies in the county where the lien was filed.",
    "(e) (1) The California Department of Tax and Fee Administration may release or subordinate a lien if the California Department of Tax and Fee Administration determines any of the following:",
    "(A) Release or subordination will facilitate the collection of the tax liability.",
    "(B) Release or subordination will be in the best interest of the state and the taxpayer.",
    "(C) Release or subordination will be in the best interest of the state and another person that is not the taxpayer but that holds an interest with the taxpayer in the property that is subject to the lien.",
    "(2) The amendments added to this subdivision do not constitute a change in, and are declaratory of, existing law."]
  -- CA:45871@RTC45871.202247480
  | .ca45871 =>
    ["(a) At least 30 days prior to the filing or recording of liens under Chapter 14 (commencing with Section 7150) or Chapter 14.5 (commencing with Section 7220) of Division 7 of Title 1 of the Government Code, the department shall mail to the fee payer a preliminary notice. The notice shall specify the statutory authority of the department for filing or recording the lien, indicate the earliest date on which the lien may be filed or recorded, and state the remedies available to the fee payer to prevent the filing or recording of the lien. In the event fee liens are filed for the same liability in multiple counties, only one preliminary notice shall be sent.",
    "(b) The preliminary notice required by this section shall not be required with respect to jeopardy determinations issued under Article 4 (commencing with Section 45351) of Chapter 3.",
    "(c) If the department determines that the filing of a lien was in error, it shall mail a release to the fee payer and the entity recording the lien as soon as possible, but no later than seven days, after this determination and receipt of lien recording information. The release shall contain a statement that the lien was filed in error. In the event the erroneous lien is obstructing a lawful transaction, the department shall immediately issue a release of lien to the fee payer and the entity recording the lien.",
    "(d) When the department releases a lien that has been erroneously filed, notice of that release shall be mailed to the fee payer and, upon the request of the fee payer, a copy of the release shall be mailed to the major credit reporting companies in the county where the lien was filed.",
    "(e) (1) The department may release or subordinate a lien if the department determines any of the following:",
    "(A) Release or subordination will facilitate the collection of the fee liability.",
    "(B) Release or subordination will be in the best interest of the state and the fee payer.",
    "(C) Release or subordination will be in the best interest of the state and another person that is not the taxpayer but that holds an interest with the taxpayer in the property that is subject to the lien.",
    "(2) The amendments added to this subdivision do not constitute a change in, and are declaratory of, existing law."]
  -- CA:46626@RTC46626.202247487
  | .ca46626 =>
    ["(a) At least 30 days prior to the filing or recording of a lien pursuant to either Chapter 14 (commencing with Section 7150) or Chapter 14.5 (commencing with Section 7220) of Division 7 of Title 1 of the Government Code, the department shall mail to the fee payer a preliminary notice of lien. The notice shall specify the department’s statutory authority for filing or recording the lien, the earliest date on which the lien may be filed or recorded, and the remedies available to the fee payer to prevent the filing or recording of the lien. In the event liens are filed for the same liability in multiple counties, only one preliminary notice shall be sent.",
    "(b) The preliminary notice required by this section shall not apply to jeopardy determinations issued under Article 4 (commencing with Section 46301) of Chapter 3.",
    "(c) If the department determines that a lien was recorded in error, it shall mail a release to the fee payer and the entity that recorded the lien as soon as possible, but in no event later than seven days after this determination and the receipt of lien recording information. The release shall contain a statement that the lien was filed in error. In the event the erroneously recorded lien is obstructing a lawful transaction, the department shall immediately issue a release of lien to the fee payer and the entity that recorded the lien.",
    "(d) Upon issuing a release pursuant to subdivision (c), notice of that release shall be mailed to the taxpayer. Upon the request of the taxpayer, a copy of the release shall be mailed to the major credit reporting companies in the county where the lien was recorded.",
    "(e) (1) The department may release or subordinate a lien if the department determines any of the following:",
    "(A) Release or subordination will facilitate the collection of the fee liability.",
    "(B) Release or subordination will be in the best interest of the state and the fee payer.",
    "(C) Release or subordination will be in the best interest of the state and another person that is not the taxpayer but that holds an interest with the taxpayer in the property that is subject to the lien.",
    "(2) The amendments added to this subdivision do not constitute a change in, and are declaratory of, existing law."]
  -- CA:50156.15@RTC50156.15.202247496
  | .ca50156x15 =>
    ["(a) At least 30 days prior to the filing or recording of liens under Chapter 14 (commencing with Section 7150) or Chapter 14.5 (commencing with Section 7220) of Division 7 of Title 1 of the Government Code, the department shall mail to the fee payer a preliminary notice. The notice shall specify the statutory authority of the department for filing or recording the lien, indicate the earliest date on which the lien may be filed or recorded, and state the remedies available to the fee payer to prevent the filing or recording of the lien. In the event fee liens are filed for the same liability in multiple counties, only one preliminary notice shall be sent.",
    "(b) The preliminary notice required by this section shall not be required with respect to jeopardy determinations issued under Article 4 (commencing with Section 50120.1) of Chapter 3.",
    "(c) If the department determines that the filing of a lien was in error, it shall mail a release to the fee payer and the entity recording the lien as soon as possible, but no later than seven days, after this determination and receipt of lien recording information. The release shall contain a statement that the lien was filed in error. In the event the erroneous lien is obstructing a lawful transaction, the department shall immediately issue a release of lien to the fee payer and the entity recording the lien.",
    "(d) When the department releases a lien that has been erroneously filed, notice of that release shall be mailed to the fee payer and, upon the request of the fee payer, a copy of the release shall be mailed to the major credit reporting companies in the county where the lien was filed.",
    "(e) (1) The department may release or subordinate a lien if the department determines any of the following:",
    "(A) Release or subordination will facilitate the collection of the fee liability.",
    "(B) Release or subordination will be in the best interest of the state and the fee payer.",
    "(C) Release or subordination will be in the best interest of the state and another person that is not the taxpayer but that holds an interest with the taxpayer in the property that is subject to the lien.",
    "(2) The amendments added to this subdivision do not constitute a change in, and are declaratory of, existing law."]
  -- CA:55336@RTC55336.2022474109
  | .ca55336 =>
    ["(a) At least 30 days prior to the filing or recording of liens under Chapter 14 (commencing with Section 7150) or Chapter 14.5 (commencing with Section 7220) of Division 7 of Title 1 of the Government Code, the department shall mail to the taxpayer a preliminary notice. The notice shall specify the statutory authority of the department for filing or recording the lien, indicate the earliest date on which the lien may be filed or recorded, and state the remedies available to the taxpayer to prevent the filing or recording of the lien. In the event tax liens are filed for the same liability in multiple counties, only one preliminary notice shall be sent.",
    "(b) The preliminary notice required by this section shall not apply to jeopardy determinations issued under Article 4 (commencing with Section 55101) of Chapter 3.",
    "(c) If the department determines that filing a lien was in error, it shall mail a release to the taxpayer and the entity recording the lien as soon as possible, but not later than seven days, after this determination and receipt of lien recording information. The release shall contain a statement that the lien was filed in error. In the event the erroneous lien is obstructing a lawful transaction, the department shall immediately issue a release of lien to the taxpayer and the entity recording the lien.",
    "(d) When the department releases a lien erroneously filed, notice of that fact shall be mailed to the taxpayer and, upon the request of the taxpayer, a copy of the release shall be mailed to the major credit reporting companies in the county where the lien was filed.",
    "(e) (1) The department may release or subordinate a lien if the department determines any of the following:",
    "(A) Release or subordination will facilitate the collection of the tax liability.",
    "(B) Release or subordination will be in the best interest of the state and the taxpayer.",
    "(C) Release or subordination will be in the best interest of the state and another person that is not the taxpayer but that holds an interest with the taxpayer in the property that is subject to the lien.",
    "(2) The amendments added to this subdivision do not constitute a change in, and are declaratory of, existing law."]
  -- CA:60633.2@RTC60633.2.2022474116
  | .ca60633x2 =>
    ["(a) At least 30 days prior to the filing or recording of liens under Chapter 14 (commencing with Section 7150) or Chapter 14.5 (commencing with Section 7220) of Division 7 of Title 1 of the Government Code, the department shall mail to the taxpayer a preliminary notice. The notice shall specify the statutory authority of the department for filing or recording the lien, indicate the earliest date on which the lien may be filed or recorded, and state the remedies available to the taxpayer to prevent the filing or recording of the lien. In the event the tax liens are filed for the same liability in multiple counties, only one preliminary notice shall be sent.",
    "(b) The preliminary notice required by this action shall not apply to jeopardy determinations issued under Article 4 (commencing with Section 60330) of Chapter 6.",
    "(c) If the department determines that filing a lien was in error, it shall mail a release to the taxpayer and the entity recording the lien as soon as possible, but no later than seven days, after this determination and receipt of lien recording information. The release shall contain a statement that the lien was filed in error. In the event the erroneous lien is obstructing a lawful transaction, the department shall immediately issue a release of lien to the taxpayer and the entity recording the lien.",
    "(d) When the department releases a lien erroneously filed, notice of that fact shall be mailed to the taxpayer and, upon the request of the taxpayer, a copy of the release shall be mailed to the major credit reporting companies in the county where the lien was filed.",
    "(e) (1) The department may release or subordinate a lien if the department determines any of the following:",
    "(A) Release or subordination will facilitate the collection of the tax liability.",
    "(B) Release or subordination will be in the best interest of the state and the taxpayer.",
    "(C) Release or subordination will be in the best interest of the state and another person that is not the taxpayer but that holds an interest with the taxpayer in the property that is subject to the lien.",
    "(2) The amendments added to this subdivision do not constitute a change in, and are declaratory of, existing law."]
  -- CA:9275@RTC9275.202247424
  | .ca9275 =>
    ["(a) At least 30 days prior to the filing or recording of liens under Chapter 14 (commencing with Section 7150) or Chapter 14.5 (commencing with Section 7220) of Division 7 of Title 1 of the Government Code, the department shall mail to the taxpayer a preliminary notice. The notice shall specify the statutory authority of the department for filing or recording the lien, indicate the earliest date on which the lien may be filed or recorded, and state the remedies available to the taxpayer to prevent the filing or recording of the lien. In the event tax liens are filed for the same liability in multiple counties, only one preliminary notice shall be sent.",
    "(b) The preliminary notice required by this section shall not apply to jeopardy determinations issued under Article 4 (commencing with Section 8826) of Chapter 4.",
    "(c) If the department determines that filing a lien was in error, it shall mail a release to the taxpayer and the entity recording the lien as soon as possible, but no later than seven days, after this determination and receipt of lien recording information. The release shall contain a statement that the lien was filed in error. In the event the erroneous lien is obstructing a lawful transaction, the department shall immediately issue a release of lien to the taxpayer and the entity recording the lien.",
    "(d) When the department releases a lien erroneously filed, notice of that fact shall be mailed to the taxpayer and, upon the request of the taxpayer, a copy of the release shall be mailed to the major credit reporting companies in the county where the lien was filed.",
    "(e) (1) The department may release or subordinate a lien if the department determines any of the following:",
    "(A) Release or subordination will facilitate the collection of the tax liability.",
    "(B) Release or subordination will be in the best interest of the state and the taxpayer.",
    "(C) Release or subordination will be in the best interest of the state and another person that is not the taxpayer but that holds an interest with the taxpayer in the property that is subject to the lien.",
    "(2) The amendments added to this subdivision do not constitute a change in, and are declaratory of, existing law."]
  -- CA:7097@RTC7097.202247412
  | .ca7097 =>
    ["(a) At least 30 days prior to the filing or recording of liens under Chapter 14 (commencing with Section 7150) or Chapter 14.5 (commencing with Section 7220) of Division 7 of Title 1 of the Government Code, the department shall mail to the taxpayer a preliminary notice. The notice shall specify the statutory authority of the department for filing or recording the lien, indicate the earliest date on which the lien may be filed or recorded, and state the remedies available to the taxpayer to prevent the filing or recording of the lien. In the event tax liens are filed for the same liability in multiple counties, only one preliminary notice shall be sent.",
    "(b) The preliminary notice required by this section shall not apply to jeopardy determinations issued under Article 4 (commencing with Section 6536) of Chapter 5.",
    "(c) If the department determines that filing a lien was in error, it shall mail a release to the taxpayer and the entity recording the lien as soon as possible, but no later than seven days, after this determination and the receipt of lien recording information. The release shall contain a statement that the lien was filed in error. In the event the erroneous lien is obstructing a lawful transaction, the department shall immediately issue a release of lien to the taxpayer and the entity recording the lien.",
    "(d) When the department releases a lien erroneously filed, notice of that fact shall be mailed to the taxpayer and, upon the request of the taxpayer, a copy of the release shall be mailed to the major credit reporting companies in the county where the lien was filed.",
    "(e) (1) The department may release or subordinate a lien if the department determines any of the following:",
    "(A) Release or subordination will facilitate the collection of the tax liability.",
    "(B) Release or subordination will be in the best interest of the state and the taxpayer.",
    "(C) Release or subordination will be in the best interest of the state and another person that is not the taxpayer but that holds an interest with the taxpayer in the property that is subject to the lien.",
    "(2) The amendments added to this subdivision do not constitute a change in, and are declaratory of, existing law."]
end TaxLaw.StateProcedureInsolvencyPreferenceLaw
