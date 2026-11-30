import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.StateProcedureExciseAuditDutiesLaw
open Lean

inductive Code where
  | ca30457x2
  | ca9259x2
  | ca32458x2
  | ca8258x2
  | ca41133x2
  | ca43507x2
  | ca45855x6x2
  | ca46607x2
  | ca50155x6x2
  | ca55306x2
  | ca60611x2
  | ca30457x3
  | ca9259x3
  | ca32458x3
  | ca43507x3
  | ca45855x6x3
  | ca46607x3
  | ca50155x6x3
  | ca55306x3
  | ca41133x3
  | ca60611x3
  | ca8258x3
  | ca30457x4
  | ca32458x4
  | ca43507x4
  | ca45855x6x4
  | ca46607x4
  | ca50155x6x4
  | ca55306x4
  | ca60611x4
  | ca8258x4
  | ca9259x4
  | ca41133x4
  | ca30458
  | ca32460
  | ca40200
  | ca41160
  | ca43511
  | ca45856
  | ca46611
  | ca50156
  | ca55321
  | ca60621
  | ca8260
  | ca9260
  | ca21003
  | ca30458x1
  | ca32461
  | ca40201
  | ca43512
  | ca45857
  | ca46612
  | ca50156x1
  | ca55322
  | ca60622
  | ca8261
  | ca9261
  | ca41161
  | ca30458x3
  | ca32463
  | ca40203
  | ca41163
  | ca43514
  | ca45859
  | ca46614
  | ca50156x3
  | ca55324
  | ca60624
  | ca8263
  | ca9263
  | ca30458x5
  | ca32465
  | ca40205
  | ca43516
  | ca45861
  | ca50156x5
  | ca60626
  | ca8265
  | ca9265
  | ca41165
  | ca46616
  | ca55326
  | ca21008
  | ca30458x6
  | ca32466
  | ca40206
  | ca43517
  | ca45862
  | ca46617
  | ca50156x6
  | ca55327
  | ca60627
  | ca8266
  | ca9266
  | ca41166
  | ca21009
  | ca30458x7
  | ca32467
  | ca60628
  | ca8267
  | ca40207
  | ca41167
  | ca55328
  | ca9267
  | ca43518
  | ca45863
  | ca46618
  | ca50156x7
  | ca21010
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .ca30457x2 => "30457.2"
  | .ca9259x2 => "9259.2"
  | .ca32458x2 => "32458.2"
  | .ca8258x2 => "8258.2"
  | .ca41133x2 => "41133.2"
  | .ca43507x2 => "43507.2"
  | .ca45855x6x2 => "45855.6.2"
  | .ca46607x2 => "46607.2"
  | .ca50155x6x2 => "50155.6.2"
  | .ca55306x2 => "55306.2"
  | .ca60611x2 => "60611.2"
  | .ca30457x3 => "30457.3"
  | .ca9259x3 => "9259.3"
  | .ca32458x3 => "32458.3"
  | .ca43507x3 => "43507.3"
  | .ca45855x6x3 => "45855.6.3"
  | .ca46607x3 => "46607.3"
  | .ca50155x6x3 => "50155.6.3"
  | .ca55306x3 => "55306.3"
  | .ca41133x3 => "41133.3"
  | .ca60611x3 => "60611.3"
  | .ca8258x3 => "8258.3"
  | .ca30457x4 => "30457.4"
  | .ca32458x4 => "32458.4"
  | .ca43507x4 => "43507.4"
  | .ca45855x6x4 => "45855.6.4"
  | .ca46607x4 => "46607.4"
  | .ca50155x6x4 => "50155.6.4"
  | .ca55306x4 => "55306.4"
  | .ca60611x4 => "60611.4"
  | .ca8258x4 => "8258.4"
  | .ca9259x4 => "9259.4"
  | .ca41133x4 => "41133.4"
  | .ca30458 => "30458"
  | .ca32460 => "32460"
  | .ca40200 => "40200"
  | .ca41160 => "41160"
  | .ca43511 => "43511"
  | .ca45856 => "45856"
  | .ca46611 => "46611"
  | .ca50156 => "50156"
  | .ca55321 => "55321"
  | .ca60621 => "60621"
  | .ca8260 => "8260"
  | .ca9260 => "9260"
  | .ca21003 => "21003"
  | .ca30458x1 => "30458.1"
  | .ca32461 => "32461"
  | .ca40201 => "40201"
  | .ca43512 => "43512"
  | .ca45857 => "45857"
  | .ca46612 => "46612"
  | .ca50156x1 => "50156.1"
  | .ca55322 => "55322"
  | .ca60622 => "60622"
  | .ca8261 => "8261"
  | .ca9261 => "9261"
  | .ca41161 => "41161"
  | .ca30458x3 => "30458.3"
  | .ca32463 => "32463"
  | .ca40203 => "40203"
  | .ca41163 => "41163"
  | .ca43514 => "43514"
  | .ca45859 => "45859"
  | .ca46614 => "46614"
  | .ca50156x3 => "50156.3"
  | .ca55324 => "55324"
  | .ca60624 => "60624"
  | .ca8263 => "8263"
  | .ca9263 => "9263"
  | .ca30458x5 => "30458.5"
  | .ca32465 => "32465"
  | .ca40205 => "40205"
  | .ca43516 => "43516"
  | .ca45861 => "45861"
  | .ca50156x5 => "50156.5"
  | .ca60626 => "60626"
  | .ca8265 => "8265"
  | .ca9265 => "9265"
  | .ca41165 => "41165"
  | .ca46616 => "46616"
  | .ca55326 => "55326"
  | .ca21008 => "21008"
  | .ca30458x6 => "30458.6"
  | .ca32466 => "32466"
  | .ca40206 => "40206"
  | .ca43517 => "43517"
  | .ca45862 => "45862"
  | .ca46617 => "46617"
  | .ca50156x6 => "50156.6"
  | .ca55327 => "55327"
  | .ca60627 => "60627"
  | .ca8266 => "8266"
  | .ca9266 => "9266"
  | .ca41166 => "41166"
  | .ca21009 => "21009"
  | .ca30458x7 => "30458.7"
  | .ca32467 => "32467"
  | .ca60628 => "60628"
  | .ca8267 => "8267"
  | .ca40207 => "40207"
  | .ca41167 => "41167"
  | .ca55328 => "55328"
  | .ca9267 => "9267"
  | .ca43518 => "43518"
  | .ca45863 => "45863"
  | .ca46618 => "46618"
  | .ca50156x7 => "50156.7"
  | .ca21010 => "21010"

def Code.words : Code → List String
  -- CA:30457.2@RTC30457.2.201410513
  | .ca30457x2 =>
    ["(a) If the board selects a taxpayer’s account for a managed audit, all of the following apply:",
    "(1) The board shall identify all of the following:",
    "(A) The audit period covered by the managed audit.",
    "(B) The types of transactions covered by the managed audit.",
    "(C) The specific procedures that the taxpayer is to follow in determining any liability.",
    "(D) The records to be reviewed by the taxpayer.",
    "(E) The manner in which the types of transactions are to be scheduled for review.",
    "(F) The time period for completion of the managed audit.",
    "(G) The time period for the payment of the liability and interest.",
    "(H) Any other criteria that the board may require for completion of the managed audit.",
    "(2) The taxpayer shall:",
    "(A) Examine its books, papers, records, and equipment to determine if it has any unreported tax liability for the audit period.",
    "(B) Make available to the board for verification all computations and books, papers, records, and equipment examined pursuant to subparagraph (A).",
    "(b) The information provided by the taxpayer pursuant to paragraph (2) of subdivision (a) is the same information that is required for the completion of any other audit that the board may conduct."]
  -- CA:9259.2@RTC9259.2.20141058
  | .ca9259x2 =>
    ["(a) If the board selects a taxpayer’s account for a managed audit, all of the following apply:",
    "(1) The board shall identify all of the following:",
    "(A) The audit period covered by the managed audit.",
    "(B) The types of transactions covered by the managed audit.",
    "(C) The specific procedures that the taxpayer is to follow in determining any liability.",
    "(D) The records to be reviewed by the taxpayer.",
    "(E) The manner in which the types of transactions are to be scheduled for review.",
    "(F) The time period for completion of the managed audit.",
    "(G) The time period for the payment of the liability and interest.",
    "(H) Any other criteria that the board may require for completion of the managed audit.",
    "(2) The taxpayer shall:",
    "(A) Examine its books, papers, records, and equipment to determine if it has any unreported tax liability for the audit period.",
    "(B) Make available to the board for verification all computations and books, papers, records, and equipment examined pursuant to subparagraph (A).",
    "(b) The information provided by the taxpayer pursuant to paragraph (2) of subdivision (a) is the same information that is required for the completion of any other audit that the board may conduct."]
  -- CA:32458.2@RTC32458.2.201410518
  | .ca32458x2 =>
    ["(a) If the board selects a taxpayer’s account for a managed audit, all of the following apply:",
    "(1) The board shall identify all of the following:",
    "(A) The audit period covered by the managed audit.",
    "(B) The types of transactions covered by the managed audit.",
    "(C) The specific procedures that the taxpayer is to follow in determining any liability.",
    "(D) The records to be reviewed by the taxpayer.",
    "(E) The manner in which the types of transactions are to be scheduled for review.",
    "(F) The time period for completion of the managed audit.",
    "(G) The time period for the payment of the liability and interest.",
    "(H) Any other criteria that the board may require for completion of the managed audit.",
    "(2) The taxpayer shall:",
    "(A) Examine its books and records to determine if it has any unreported tax liability for the audit period.",
    "(B) Make available to the board for verification all computations and books and records examined pursuant to subparagraph (A).",
    "(b) The information provided by the taxpayer pursuant to paragraph (2) of subdivision (a) is the same information that is required for the completion of any other audit that the board may conduct."]
  -- CA:8258.2@RTC8258.2.20141053
  | .ca8258x2 =>
    ["(a) If the board selects a taxpayer’s account for a managed audit, all of the following apply:",
    "(1) The board shall identify all of the following:",
    "(A) The audit period covered by the managed audit.",
    "(B) The types of transactions covered by the managed audit.",
    "(C) The specific procedures that the taxpayer is to follow in determining any liability.",
    "(D) The records to be reviewed by the taxpayer.",
    "(E) The manner in which the types of transactions are to be scheduled for review.",
    "(F) The time period for completion of the managed audit.",
    "(G) The time period for the payment of the liability and interest.",
    "(H) Any other criteria that the board may require for completion of the managed audit.",
    "(2) The taxpayer shall:",
    "(A) Examine its books and records to determine if it has any unreported tax liability for the audit period.",
    "(B) Make available to the board for verification all computations and books and records examined pursuant to subparagraph (A).",
    "(b) The information provided by the taxpayer pursuant to paragraph (2) of subdivision (a) is the same information that is required for the completion of any other audit that the board may conduct."]
  -- CA:41133.2@RTC41133.2.2021432132
  | .ca41133x2 =>
    ["(a) If the department selects a service supplier’s or seller’s account for a managed audit, all of the following apply:",
    "(1) The department shall identify all of the following:",
    "(A) The audit period covered by the managed audit.",
    "(B) The types of transactions covered by the managed audit.",
    "(C) The specific procedures that the service supplier or seller is to follow in determining any liability.",
    "(D) The records to be reviewed by the service supplier or seller.",
    "(E) The manner in which the types of transactions are to be scheduled for review.",
    "(F) The time period for completion of the managed audit.",
    "(G) The time period for the payment of the liability and interest.",
    "(H) Any other criteria that the department may require for completion of the managed audit.",
    "(2) The service supplier or seller shall:",
    "(A) Examine its records and returns to determine if it has any unreported surcharge liability for the audit period.",
    "(B) Make available to the department for verification all computations and records and returns examined pursuant to subparagraph (A).",
    "(b) The information provided by the service supplier or seller pursuant to paragraph (2) of subdivision (a) is the same information that is required for the completion of any other audit that the department may conduct."]
  -- CA:43507.2@RTC43507.2.201410533
  | .ca43507x2 =>
    ["(a) If the board selects a taxpayer’s account for a managed audit, all of the following apply:",
    "(1) The board shall identify all of the following:",
    "(A) The audit period covered by the managed audit.",
    "(B) The types of transactions or activities covered by the managed audit.",
    "(C) The specific procedures that the taxpayer is to follow in determining any liability.",
    "(D) The records to be reviewed by the taxpayer.",
    "(E) The manner in which the types of transactions or activities are to be scheduled for review.",
    "(F) The time period for completion of the managed audit.",
    "(G) The time period for the payment of the liability and interest.",
    "(H) Any other criteria that the board may require for completion of the managed audit.",
    "(2) The taxpayer shall:",
    "(A) Examine its books and records to determine if it has any unreported liability for the audit period.",
    "(B) Make available to the board for verification all computations and books and records examined pursuant to subparagraph (A).",
    "(b) The information provided by the taxpayer pursuant to paragraph (2) of subdivision (a) is the same information that is required for the completion of any other audit that the board may conduct."]
  -- CA:45855.6.2@RTC45855.6.2.201410538
  | .ca45855x6x2 =>
    ["(a) If the board selects a feepayer’s account for a managed audit, all of the following apply:",
    "(1) The board shall identify all of the following:",
    "(A) The audit period covered by the managed audit.",
    "(B) The types of transactions or activities covered by the managed audit.",
    "(C) The specific procedures that the feepayer is to follow in determining any liability.",
    "(D) The records to be reviewed by the feepayer.",
    "(E) The manner in which the types of transactions or activities are to be scheduled for review.",
    "(F) The time period for completion of the managed audit.",
    "(G) The time period for the payment of the liability and interest.",
    "(H) Any other criteria that the board may require for completion of the managed audit.",
    "(2) The feepayer shall:",
    "(A) Examine its books and records to determine if it has any unreported liability for the audit period.",
    "(B) Make available to the board for verification all computations and books and records examined pursuant to subparagraph (A).",
    "(b) The information provided by the feepayer pursuant to paragraph (2) of subdivision (a) is the same information that is required for the completion of any other audit that the board may conduct."]
  -- CA:46607.2@RTC46607.2.201410543
  | .ca46607x2 =>
    ["(a) If the board selects a feepayer’s account for a managed audit, all of the following apply:",
    "(1) The board shall identify all of the following:",
    "(A) The audit period covered by the managed audit.",
    "(B) The types of transactions or activities covered by the managed audit.",
    "(C) The specific procedures that the feepayer is to follow in determining any liability.",
    "(D) The records to be reviewed by the feepayer.",
    "(E) The manner in which the types of transactions or activities are to be scheduled for review.",
    "(F) The time period for completion of the managed audit.",
    "(G) The time period for the payment of the liability and interest.",
    "(H) Any other criteria that the board may require for completion of the managed audit.",
    "(2) The feepayer shall:",
    "(A) Examine its books and records to determine if it has any unreported liability for the audit period.",
    "(B) Make available to the board for verification all computations and books and records examined pursuant to subparagraph (A).",
    "(b) The information provided by the feepayer pursuant to paragraph (2) of subdivision (a) is the same information that is required for the completion of any other audit that the board may conduct."]
  -- CA:50155.6.2@RTC50155.6.2.201410548
  | .ca50155x6x2 =>
    ["(a) If the board selects a feepayer’s account for a managed audit, all of the following apply:",
    "(1) The board shall identify all of the following:",
    "(A) The audit period covered by the managed audit.",
    "(B) The types of transactions or activities covered by the managed audit.",
    "(C) The specific procedures that the feepayer is to follow in determining any liability.",
    "(D) The records to be reviewed by the feepayer.",
    "(E) The manner in which the types of transactions or activities are to be scheduled for review.",
    "(F) The time period for completion of the managed audit.",
    "(G) The time period for the payment of the liability and interest.",
    "(H) Any other criteria that the board may require for completion of the managed audit.",
    "(2) The feepayer shall:",
    "(A) Examine its books and records to determine if it has any unreported liability for the audit period.",
    "(B) Make available to the board for verification all computations and books and records examined pursuant to subparagraph (A).",
    "(b) The information provided by the feepayer pursuant to paragraph (2) of subdivision (a) is the same information that is required for the completion of any other audit that the board may conduct."]
  -- CA:55306.2@RTC55306.2.201410553
  | .ca55306x2 =>
    ["(a) If the board selects a feepayer’s account for a managed audit, all of the following apply:",
    "(1) The board shall identify all of the following:",
    "(A) The audit period covered by the managed audit.",
    "(B) The types of transactions or activities covered by the managed audit.",
    "(C) The specific procedures that the feepayer is to follow in determining any liability.",
    "(D) The records to be reviewed by the feepayer.",
    "(E) The manner in which the types of transactions or activities are to be scheduled for review.",
    "(F) The time period for completion of the managed audit.",
    "(G) The time period for the payment of the liability and interest.",
    "(H) Any other criteria that the board may require for completion of the managed audit.",
    "(2) The feepayer shall:",
    "(A) Examine its books and records to determine if it has any unreported liability for the audit period.",
    "(B) Make available to the board for verification all computations books and records examined pursuant to subparagraph (A).",
    "(b) The information provided by the feepayer pursuant to paragraph (2) of subdivision (a) is the same information that is required for the completion of any other audit that the board may conduct."]
  -- CA:60611.2@RTC60611.2.201410558
  | .ca60611x2 =>
    ["(a) If the board selects a taxpayer’s account for a managed audit, all of the following apply:",
    "(1) The board shall identify all of the following:",
    "(A) The audit period covered by the managed audit.",
    "(B) The types of transactions covered by the managed audit.",
    "(C) The specific procedures that the taxpayer is to follow in determining any liability.",
    "(D) The records to be reviewed by the taxpayer.",
    "(E) The manner in which the types of transactions are to be scheduled for review.",
    "(F) The time period for completion of the managed audit.",
    "(G) The time period for the payment of the liability and interest.",
    "(H) Any other criteria that the board may require for completion of the managed audit.",
    "(2) The taxpayer shall:",
    "(A) Examine its books, records, and equipment to determine if it has any unreported tax liability for the audit period.",
    "(B) Make available to the board for verification all computations and books, records, and equipment examined pursuant to subparagraph (A).",
    "(b) The information provided by the taxpayer pursuant to paragraph (2) of subdivision (a) is the same information that is required for the completion of any other audit that the board may conduct."]
  -- CA:30457.3@RTC30457.3.201410514
  | .ca30457x3 =>
    ["Nothing in this article limits the board’s authority to examine the books, papers, records, and equipment of a taxpayer under Section 30454."]
  -- CA:9259.3@RTC9259.3.20141059
  | .ca9259x3 =>
    ["Nothing in this article limits the board’s authority to examine the books, papers, records, and equipment of a taxpayer under Section 9254."]
  -- CA:32458.3@RTC32458.3.201410519
  | .ca32458x3 =>
    ["Nothing in this article limits the board’s authority to examine the books and records of a taxpayer under Section 32453."]
  -- CA:43507.3@RTC43507.3.201410534
  | .ca43507x3 =>
    ["Nothing in this article limits the board’s authority to examine the books and records of a taxpayer under Section 43502."]
  -- CA:45855.6.3@RTC45855.6.3.201410539
  | .ca45855x6x3 =>
    ["Nothing in this article limits the board’s authority to examine the books and records of a feepayer under Section 45852."]
  -- CA:46607.3@RTC46607.3.201410544
  | .ca46607x3 =>
    ["Nothing in this article limits the board’s authority to examine the books and records of a feepayer under Section 46603."]
  -- CA:50155.6.3@RTC50155.6.3.201410549
  | .ca50155x6x3 =>
    ["Nothing in this article limits the board’s authority to examine the books and records of a feepayer under Section 50153."]
  -- CA:55306.3@RTC55306.3.201410554
  | .ca55306x3 =>
    ["Nothing in this article limits the board’s authority to examine the books and records of a feepayer under Section 55302."]
  -- CA:41133.3@RTC41133.3.2021432133
  | .ca41133x3 =>
    ["This article does not limit the department’s authority to inspect and audit all records and returns of a service supplier or seller under Section 41130."]
  -- CA:60611.3@RTC60611.3.201410559
  | .ca60611x3 =>
    ["Nothing in this article limits the board’s authority to examine the books, records, and equipment of a taxpayer under Section 60606."]
  -- CA:8258.3@RTC8258.3.20141054
  | .ca8258x3 =>
    ["Nothing in the article limits the board’s authority to examine the books and records of a taxpayer under Section 8253."]
  -- CA:30457.4@RTC30457.4.201410515
  | .ca30457x4 =>
    ["Upon completion of the managed audit and verification by the board, interest on any unpaid liability shall be computed at one-half the rate that would otherwise be imposed for liabilities covered by the audit period. Payment of the liabilities and interest shall be made within the time period specified by the board. If the requirements for the managed audit are not satisfied, the board may proceed to examine the records of the taxpayer in a manner to be determined by the board under law."]
  -- CA:32458.4@RTC32458.4.201410520
  | .ca32458x4 =>
    ["Upon completion of the managed audit and verification by the board, interest on any unpaid liability shall be computed at one-half the rate that would otherwise be imposed for liabilities covered by the audit period. Payment of the liabilities and interest shall be made within the time period specified by the board. If the requirements for the managed audit are not satisfied, the board may proceed to examine the records of the taxpayer in a manner to be determined by the board under law."]
  -- CA:43507.4@RTC43507.4.201410535
  | .ca43507x4 =>
    ["Upon completion of the managed audit and verification by the board, interest on any unpaid liability shall be computed at one-half the rate that would otherwise be imposed for liabilities covered by the audit period. Payment of the liabilities and interest shall be made within the time period specified by the board. If the requirements for the managed audit are not satisfied, the board may proceed to examine the records of the taxpayer in a manner to be determined by the board under law."]
  -- CA:45855.6.4@RTC45855.6.4.201410540
  | .ca45855x6x4 =>
    ["Upon completion of the managed audit and verification by the board, interest on any unpaid liability shall be computed at one-half the rate that would otherwise be imposed for liabilities covered by the audit period. Payment of the liabilities and interest shall be made within the time period specified by the board. If the requirements for the managed audit are not satisfied, the board may proceed to examine the records of the feepayer in a manner to be determined by the board under law."]
  -- CA:46607.4@RTC46607.4.201410545
  | .ca46607x4 =>
    ["Upon completion of the managed audit and verification by the board, interest on any unpaid liability shall be computed at one-half the rate that would otherwise be imposed for liabilities covered by the audit period. Payment of the liabilities and interest shall be made within the time period specified by the board. If the requirements for the managed audit are not satisfied, the board may proceed to examine the records of the feepayer in a manner to be determined by the board under law."]
  -- CA:50155.6.4@RTC50155.6.4.201410550
  | .ca50155x6x4 =>
    ["Upon completion of the managed audit and verification by the board, interest on any unpaid liability shall be computed at one-half the rate that would otherwise be imposed for liabilities covered by the audit period. Payment of the liabilities and interest shall be made within the time period specified by the board. If the requirements for the managed audit are not satisfied, the board may proceed to examine the records of the feepayer in a manner to be determined by the board under law."]
  -- CA:55306.4@RTC55306.4.201410555
  | .ca55306x4 =>
    ["Upon completion of the managed audit and verification by the board, interest on any unpaid liability shall be computed at one-half the rate that would otherwise be imposed for liabilities covered by the audit period. Payment of the liabilities and interest shall be made within the time period specified by the board. If the requirements for the managed audit are not satisfied, the board may proceed to examine the records of the feepayer in a manner to be determined by the board under law."]
  -- CA:60611.4@RTC60611.4.201410560
  | .ca60611x4 =>
    ["Upon completion of the managed audit and verification by the board, interest on any unpaid liability shall be computed at one-half the rate that would otherwise be imposed for liabilities covered by the audit period. Payment of the liabilities and interest shall be made within the time period specified by the board. If the requirements for the managed audit are not satisfied, the board may proceed to examine the records of the taxpayer in a manner to be determined by the board under law."]
  -- CA:8258.4@RTC8258.4.20141055
  | .ca8258x4 =>
    ["Upon completion of the managed audit and verification by the board, interest on any unpaid liability shall be computed at one-half the rate that would otherwise be imposed for liabilities covered by the audit period. Payment of the liabilities and interest shall be made within the time period specified by the board. If the requirements for the managed audit are not satisfied, the board may proceed to examine the records of the taxpayer in a manner to be determined by the board under law."]
  -- CA:9259.4@RTC9259.4.201410510
  | .ca9259x4 =>
    ["Upon completion of the managed audit and verification by the board, interest on any unpaid liability shall be computed at one-half the rate that would otherwise be imposed for liabilities covered by the audit period. Payment of the liabilities and interest shall be made within the time period specified by the board. If the requirements for the managed audit are not satisfied, the board may proceed to examine the records of the taxpayer in a manner to be determined by the board under law."]
  -- CA:41133.4@RTC41133.4.2021432134
  | .ca41133x4 =>
    ["Upon completion of the managed audit and verification by the department, interest on any unpaid liability shall be computed at one-half the rate that would otherwise be imposed for liabilities covered by the audit period. Payment of the liabilities and interest shall be made within the time period specified by the department. If the requirements for the managed audit are not satisfied, the department may proceed to examine the records of the service supplier or seller in a manner to be determined by the department under law."]
  -- CA:30458@RTC30458.19924386
  | .ca30458 =>
    ["The board shall administer this article. Unless the context indicates otherwise, the provisions of this article shall apply to this part."]
  -- CA:32460@RTC32460.19924388
  | .ca32460 =>
    ["The board shall administer this article. Unless the context indicates otherwise, the provisions of this article shall apply to this part."]
  -- CA:40200@RTC40200.19924389
  | .ca40200 =>
    ["The board shall administer this article. Unless the context indicates otherwise, the provisions of this article shall apply to this part."]
  -- CA:41160@RTC41160.2021432138
  | .ca41160 =>
    ["The department shall administer this article. Unless the context indicates otherwise, the provisions of this article shall apply to this part."]
  -- CA:43511@RTC43511.199243812
  | .ca43511 =>
    ["The board shall administer this article. Unless the context indicates otherwise, the provisions of this article shall apply to this part."]
  -- CA:45856@RTC45856.199243814
  | .ca45856 =>
    ["The board shall administer this article. Unless the context indicates otherwise, the provisions of this article shall apply to this part."]
  -- CA:46611@RTC46611.199549733
  | .ca46611 =>
    ["The board shall administer this article. Unless the context indicates otherwise, the provisions of this article shall apply to this part."]
  -- CA:50156@RTC50156.199243816
  | .ca50156 =>
    ["The board shall administer this article. Unless the context indicates otherwise, the provisions of this article shall apply to this part."]
  -- CA:55321@RTC55321.19924071
  | .ca55321 =>
    ["The board shall administer this article. Unless the context indicates otherwise, the provisions of this article shall apply to this part."]
  -- CA:60621@RTC60621.199491217
  | .ca60621 =>
    ["The board shall administer this article. Unless the context indicates otherwise, the provisions of this article shall apply to this part."]
  -- CA:8260@RTC8260.19924382
  | .ca8260 =>
    ["The board shall administer this article. Unless the context indicates otherwise, the provisions of this article shall apply to this part."]
  -- CA:9260@RTC9260.19924384
  | .ca9260 =>
    ["The board shall administer this article. Unless the context indicates otherwise, the provisions of this article shall apply to this part."]
  -- CA:21003@RTC21003.198815732
  | .ca21003 =>
    ["The Franchise Tax Board shall administer this part. Unless the context indicates otherwise, the provisions of this part shall apply to Part 10 (commencing with Section 17001) and Part 11 (commencing with Section 23001).",
    "For purposes of this part, “board” means the Franchise Tax Board."]
  -- CA:30458.1@RTC30458.1.19924386
  | .ca30458x1 =>
    ["(a) The board shall establish the position of the Taxpayers’ Rights Advocate. The advocate or his or her designee shall be responsible for facilitating resolution of taxpayer complaints and problems, including any taxpayer complaints regarding unsatisfactory treatment of taxpayers by board employees, and staying actions where taxpayers have suffered or will suffer irreparable loss as the result of those actions. Applicable statutes of limitation shall be tolled during the pendency of a stay. Any penalties and interest that would otherwise accrue shall not be affected by the granting of a stay.",
    "(b) The advocate shall report directly to the executive officer of the board."]
  -- CA:32461@RTC32461.19924388
  | .ca32461 =>
    ["(a) The board shall establish the position of the Taxpayers’ Rights Advocate. The advocate or his or her designee shall be responsible for facilitating resolution of taxpayer complaints and problems, including any taxpayer complaints regarding unsatisfactory treatment of taxpayers by board employees, and staying actions where taxpayers have suffered or will suffer irreparable loss as the result of those actions. Applicable statutes of limitation shall be tolled during the pendency of a stay. Any penalties and interest that would otherwise accrue shall not be affected by the granting of a stay.",
    "(b) The advocate shall report directly to the executive officer of the board."]
  -- CA:40201@RTC40201.19924389
  | .ca40201 =>
    ["(a) The board shall establish the position of the Taxpayers’ Rights Advocate. The advocate or his or her designee shall be responsible for facilitating resolution of taxpayer complaints and problems, including any taxpayer complaints regarding unsatisfactory treatment of taxpayers by board employees, and staying actions where taxpayers have suffered or will suffer irreparable loss as the result of those actions. Applicable statutes of limitation shall be tolled during the pendency of a stay. Any penalties and interest that would otherwise accrue shall not be affected by the granting of a stay.",
    "(b) The advocate shall report directly to the executive officer of the board."]
  -- CA:43512@RTC43512.199243812
  | .ca43512 =>
    ["(a) The board shall establish the position of the Taxpayers’ Rights Advocate. The advocate or his or her designee shall be responsible for facilitating resolution of taxpayer complaints and problems, including any taxpayer complaints regarding unsatisfactory treatment of taxpayers by board employees, and staying actions where taxpayers have suffered or will suffer irreparable loss as the result of those actions. Applicable statutes of limitation shall be tolled during the pendency of a stay. Any penalties and interest that would otherwise accrue shall not be affected by the granting of a stay.",
    "(b) The advocate shall report directly to the executive officer of the board."]
  -- CA:45857@RTC45857.199243814
  | .ca45857 =>
    ["(a) The board shall establish the position of the Taxpayers’ Rights Advocate. The advocate or his or her designee shall be responsible for facilitating resolution of fee payer complaints and problems, including any fee payer complaints regarding unsatisfactory treatment of fee payers by board employees, and staying actions where fee payers have suffered or will suffer irreparable loss as the result of those actions. Applicable statutes of limitation shall be tolled during the pendency of a stay. Any penalties and interest that would otherwise accrue shall not be affected by the granting of a stay.",
    "(b) The advocate shall report directly to the executive officer of the board."]
  -- CA:46612@RTC46612.199549733
  | .ca46612 =>
    ["(a) The board shall establish the position of the Taxpayers’ Rights Advocate. The advocate or his or her designee shall be responsible for facilitating resolution of feepayer complaints and problems, including any feepayer complaints regarding unsatisfactory treatment of feepayers by board employees, and staying actions where feepayers have suffered or will suffer irreparable loss as the result of those actions. Applicable statutes of limitation shall be tolled during the pendency of a stay. Any penalties and interest that would otherwise accrue shall not be affected by the granting of a stay.",
    "(b) The advocate shall report directly to the executive officer of the board."]
  -- CA:50156.1@RTC50156.1.199243816
  | .ca50156x1 =>
    ["(a) The board shall establish the position of the Taxpayers’ Rights Advocate. The advocate or his or her designee shall be responsible for facilitating resolution of fee payer complaints and problems, including any fee payer complaints regarding unsatisfactory treatment of fee payers by board employees, and staying actions where fee payers have suffered or will suffer irreparable loss as the result of those actions. Applicable statutes of limitation shall be tolled during the pendency of a stay. Any penalties and interest that would otherwise accrue shall not be affected by the granting of a stay.",
    "(b) The advocate shall report directly to the executive officer of the board."]
  -- CA:55322@RTC55322.19924071
  | .ca55322 =>
    ["(a) The board shall establish the position of the Taxpayers’ Rights Advocate. The advocate or his or her designee shall be responsible for facilitating resolution of taxpayer complaints and problems, including any taxpayer complaints regarding unsatisfactory treatment of taxpayers by board employees, and staying actions where taxpayers have suffered or will suffer irreparable loss as the result of those actions. Applicable statutes of limitation shall be tolled during the pendency of a stay. Any penalties and interest that would otherwise accrue shall not be affected by the granting of a stay.",
    "(b) The advocate shall report directly to the executive officer of the board."]
  -- CA:60622@RTC60622.199491217
  | .ca60622 =>
    ["(a) The board shall establish the position of the Taxpayers’ Rights Advocate. The advocate or his or her designee shall be responsible for facilitating resolution of taxpayer complaints and problems, including any taxpayer complaints regarding unsatisfactory treatment of taxpayers by board employees, and staying actions where taxpayers have suffered or will suffer irreparable loss as the result of those actions. Applicable statutes of limitation shall be tolled during the pendency of a stay. Any penalties and interest that would otherwise accrue shall not be affected by the granting of a stay.",
    "(b) The advocate shall report directly to the executive officer of the board."]
  -- CA:8261@RTC8261.19924382
  | .ca8261 =>
    ["(a) The board shall establish the position of the Taxpayers’ Rights Advocate. The advocate or his or her designee shall be responsible for facilitating resolution of taxpayer complaints and problems, including any taxpayer complaints regarding unsatisfactory treatment of taxpayers by board employees, and staying actions where taxpayers have suffered or will suffer irreparable loss as the result of those actions. Applicable statutes of limitation shall be tolled during the pendency of a stay. Any penalties and interest that would otherwise accrue shall not be affected by the granting of a stay.",
    "(b) The advocate shall report directly to the executive officer of the board."]
  -- CA:9261@RTC9261.19924384
  | .ca9261 =>
    ["(a) The board shall establish the position of the Taxpayers’ Rights Advocate. The advocate or his or her designee shall be responsible for facilitating resolution of taxpayer complaints and problems, including any taxpayer complaints regarding unsatisfactory treatment of taxpayers by board employees, and staying actions where taxpayers have suffered or will suffer irreparable loss as the result of those actions. Applicable statutes of limitation shall be tolled during the pendency of a stay. Any penalties and interest that would otherwise accrue shall not be affected by the granting of a stay.",
    "(b) The advocate shall report directly to the executive officer of the board."]
  -- CA:41161@RTC41161.2021432139
  | .ca41161 =>
    ["(a) The department shall establish the position of the Taxpayers’ Rights Advocate. The advocate or that person’s designee shall be responsible for facilitating resolution of taxpayer complaints and problems, including any taxpayer complaints regarding unsatisfactory treatment of taxpayers by department employees and staying actions where taxpayers have suffered or will suffer irreparable loss as the result of those actions. Applicable statutes of limitation shall be tolled during the pendency of a stay. Any penalties and interest that would otherwise accrue shall not be affected by the granting of a stay.",
    "(b) The advocate shall report directly to the director of the department."]
  -- CA:30458.3@RTC30458.3.20046341
  | .ca30458x3 =>
    ["The board shall conduct at least two hearings per year before the full board where industry representatives and individual taxpayers are allowed to present their proposals on changes to the Cigarette and Tobacco Products Tax Law that may further advance voluntary compliance and improve the relationship between taxpayers and government."]
  -- CA:32463@RTC32463.19924388
  | .ca32463 =>
    ["The board shall conduct an annual hearing before the full board where industry representatives and individual taxpayers are allowed to present their proposals on changes to the Alcoholic Beverage Tax Law which may further improve voluntary compliance and the relationship between taxpayers and government."]
  -- CA:40203@RTC40203.19924389
  | .ca40203 =>
    ["The board shall conduct an annual hearing before the full board where industry representatives and individual taxpayers are allowed to present their proposals on changes to the Energy Resources Surcharge Law which may further improve voluntary compliance and the relationship between taxpayers and government."]
  -- CA:41163@RTC41163.202351124
  | .ca41163 =>
    ["The department shall conduct an annual hearing to allow industry representatives and individual taxpayers to present proposals on changes to the Emergency Telephone Users Surcharge Act to further improve voluntary compliance and the relationship between taxpayers and the government."]
  -- CA:43514@RTC43514.199243812
  | .ca43514 =>
    ["The board shall conduct an annual hearing before the full board where industry representatives and individual taxpayers are allowed to present their proposals on changes to the Hazardous Substances Tax Law which may further improve voluntary compliance and the relationship between taxpayers and government."]
  -- CA:45859@RTC45859.199365652
  | .ca45859 =>
    ["The board shall conduct an annual hearing before the full board where industry representatives and individual fee payers are allowed to present their proposals on changes to the Integrated Waste Management Fee Law which may further improve voluntary compliance and the relationship between fee payers and the government."]
  -- CA:46614@RTC46614.199549733
  | .ca46614 =>
    ["The board shall conduct an annual hearing before the full board where industry representatives and individual feepayers are allowed to present their proposals on changes to the Oil Spill Response, Prevention, and Administration Fee Law that may further improve voluntary compliance and the relationship between feepayers and government."]
  -- CA:50156.3@RTC50156.3.199243816
  | .ca50156x3 =>
    ["The board shall conduct an annual hearing before the full board where industry representatives and individual fee payers are allowed to present their proposals on changes to the Underground Storage Tank Maintenance Fee Law which may further improve voluntary compliance and the relationship between fee payers and government."]
  -- CA:55324@RTC55324.19924071
  | .ca55324 =>
    ["The board shall conduct an annual hearing before the full board where industry representatives and individual taxpayers are allowed to present their proposals on changes to the Fee Collection Procedures Law which may further improve voluntary compliance and the relationship between taxpayers and government."]
  -- CA:60624@RTC60624.199491217
  | .ca60624 =>
    ["The board shall conduct an annual hearing before the full board where industry representatives and individual taxpayers are allowed to present their proposals on changes to the Diesel Fuel Tax Law which may further improve voluntary compliance and the relationship between taxpayers and government."]
  -- CA:8263@RTC8263.2000105340
  | .ca8263 =>
    ["The board shall conduct an annual hearing before the full board where industry representatives and individual taxpayers are allowed to present their proposals on changes to the Motor Vehicle Fuel Tax Law which may further improve voluntary compliance and the relationship between taxpayers and government."]
  -- CA:9263@RTC9263.19924384
  | .ca9263 =>
    ["The board shall conduct an annual hearing before the full board where industry representatives and individual taxpayers are allowed to present their proposals on changes to the Use Fuel Tax Law which may further improve voluntary compliance and the relationship between taxpayers and government."]
  -- CA:30458.5@RTC30458.5.19924386
  | .ca30458x5 =>
    ["(a) The total amount of revenue collected or assessed pursuant to this part shall not be used for any of the following:",
    "(1) To evaluate individual officers or employees.",
    "(2) To impose or suggest production quotas or goals, other than quotas or goals with respect to accounts receivable.",
    "(b) The board shall certify in its annual report submitted pursuant to Section 15616 of the Government Code that revenue collected or assessed is not used in a manner prohibited by subdivision (a).",
    "(c) Nothing in this section shall prohibit the setting of goals and the evaluation of performance with respect to productivity and the efficient use of time."]
  -- CA:32465@RTC32465.19924388
  | .ca32465 =>
    ["(a) The total amount of revenue collected or assessed pursuant to this part shall not be used for any of the following:",
    "(1) To evaluate individual officers or employees.",
    "(2) To impose or suggest production quotas or goals, other than quotas or goals with respect to accounts receivable.",
    "(b) The board shall certify in its annual report submitted pursuant to Section 15616 of the Government Code that revenue collected or assessed is not used in a manner prohibited by subdivision (a).",
    "(c) Nothing in this section shall prohibit the setting of goals and the evaluation of performance with respect to productivity and the efficient use of time."]
  -- CA:40205@RTC40205.19924389
  | .ca40205 =>
    ["(a) The total amount of revenue collected or assessed pursuant to this part shall not be used for any of the following:",
    "(1) To evaluate individual officers or employees.",
    "(2) To impose or suggest production quotas or goals, other than quotas or goals with respect to accounts receivable.",
    "(b) The board shall certify in its annual report submitted pursuant to Section 15616 of the Government Code that revenue collected or assessed is not used in a manner prohibited by subdivision (a).",
    "(c) Nothing in this section shall prohibit the setting of goals and the evaluation of performance with respect to productivity and the efficient use of time."]
  -- CA:43516@RTC43516.199243812
  | .ca43516 =>
    ["(a) The total amount of revenue collected or assessed pursuant to this part shall not be used for any of the following:",
    "(1) To evaluate individual officers or employees.",
    "(2) To impose or suggest production quotas or goals, other than quotas or goals with respect to accounts receivable.",
    "(b) The board shall certify in its annual report submitted pursuant to Section 15616 of the Government Code that revenue collected or assessed is not used in a manner prohibited by subdivision (a).",
    "(c) Nothing in this section shall prohibit the setting of goals and the evaluation of performance with respect to productivity and the efficient use of time."]
  -- CA:45861@RTC45861.199243814
  | .ca45861 =>
    ["(a) The total amount of revenue collected or assessed pursuant to this part shall not be used for any of the following:",
    "(1) To evaluate individual officers or employees.",
    "(2) To impose or suggest production quotas or goals, other than quotas or goals with respect to accounts receivable.",
    "(b) The board shall certify in its annual report submitted pursuant to Section 15616 of the Government Code that revenue collected or assessed is not used in a manner prohibited by subdivision (a).",
    "(c) Nothing in this section shall prohibit the setting of goals and the evaluation of performance with respect to productivity and the efficient use of time."]
  -- CA:50156.5@RTC50156.5.199243816
  | .ca50156x5 =>
    ["(a) The total amount of revenue collected or assessed pursuant to this part shall not be used for any of the following:",
    "(1) To evaluate individual officers or employees.",
    "(2) To impose or suggest production quotas or goals, other than quotas or goals with respect to accounts receivable.",
    "(b) The board shall certify in its annual report submitted pursuant to Section 15616 of the Government Code that revenue collected or assessed is not used in a manner prohibited by subdivision (a).",
    "(c) Nothing in this section shall prohibit the setting of goals and the evaluation of performance with respect to productivity and the efficient use of time."]
  -- CA:60626@RTC60626.199491217
  | .ca60626 =>
    ["(a) The total amount of revenue collected or assessed pursuant to this part shall not be used for any of the following:",
    "(1) To evaluate individual officers or employees.",
    "(2) To impose or suggest production quotas or goals, other than quotas or goals with respect to accounts receivable.",
    "(b) The board shall certify in its annual report submitted pursuant to Section 15616 of the Government Code that revenue collected or assessed is not used in a manner prohibited by subdivision (a).",
    "(c) Nothing in this section shall prohibit the setting of goals and the evaluation of performance with respect to productivity and the efficient use of time."]
  -- CA:8265@RTC8265.19924382
  | .ca8265 =>
    ["(a) The total amount of revenue collected or assessed pursuant to this part shall not be used for any of the following:",
    "(1) To evaluate individual officers or employees.",
    "(2) To impose or suggest production quotas or goals, other than quotas or goals with respect to accounts receivable.",
    "(b) The board shall certify in its annual report submitted pursuant to Section 15616 of the Government Code that revenue collected or assessed is not used in a manner prohibited by subdivision (a).",
    "(c) Nothing in this section shall prohibit the setting of goals and the evaluation of performance with respect to productivity and the efficient use of time."]
  -- CA:9265@RTC9265.19924384
  | .ca9265 =>
    ["(a) The total amount of revenue collected or assessed pursuant to this part shall not be used for any of the following:",
    "(1) To evaluate individual officers or employees.",
    "(2) To impose or suggest production quotas or goals, other than quotas or goals with respect to accounts receivable.",
    "(b) The board shall certify in its annual report submitted pursuant to Section 15616 of the Government Code that revenue collected or assessed is not used in a manner prohibited by subdivision (a).",
    "(c) Nothing in this section shall prohibit the setting of goals and the evaluation of performance with respect to productivity and the efficient use of time."]
  -- CA:41165@RTC41165.2021432143
  | .ca41165 =>
    ["(a) The total amount of revenue collected or assessed pursuant to this part shall not be used for any of the following:",
    "(1) To evaluate individual officers or employees.",
    "(2) To impose or suggest production quotas or goals, other than quotas or goals with respect to accounts receivable.",
    "(b) The department shall certify in its annual report submitted pursuant to Section 15616 of the Government Code that revenue collected or assessed is not used in a manner prohibited by subdivision (a).",
    "(c) This section shall not prohibit the setting of goals and the evaluation of performance with respect to productivity and the efficient use of time."]
  -- CA:46616@RTC46616.199549733
  | .ca46616 =>
    ["(a) The total amount of revenue collected or assessed pursuant to this part shall not be used for any of the following:",
    "(1) To evaluate individual officers or employees.",
    "(2) To impose or suggest production quotas or goals.",
    "(b) The board shall certify in its annual report submitted pursuant to Section 15616 of the Government Code that revenue collected or assessed is not used in a manner prohibited by subdivision (a)."]
  -- CA:55326@RTC55326.19924071
  | .ca55326 =>
    ["(a) The amount of revenue collected or assessed pursuant to this part shall not be used for any of the following:",
    "(1) To evaluate individual officers or employees.",
    "(2) To impose or suggest production quotas or goals.",
    "(b) The board shall certify in its annual report submitted pursuant to Section 15616 of the Government Code that revenue collected or assessed is not used in a manner prohibited by subdivision (a)."]
  -- CA:21008@RTC21008.198815732
  | .ca21008 =>
    ["(a) The amount of revenue collected or assessed by the board shall not be used for any of the following:",
    "(1) To evaluate individual officers or employees.",
    "(2) To impose or suggest production quotas or goals.",
    "(b) The board shall annually certify by letter to the Legislature that revenue collected or assessed is not used in a manner prohibited by subdivision (a)."]
  -- CA:30458.6@RTC30458.6.19924386
  | .ca30458x6 =>
    ["The board shall develop and implement a program that will evaluate an individual employee’s or officer’s performance with respect to his or her contact with taxpayers. The development and implementation of the program shall be coordinated with the Taxpayers’ Rights Advocate."]
  -- CA:32466@RTC32466.19924388
  | .ca32466 =>
    ["The board shall develop and implement a program that will evaluate an individual employee’s or officer’s performance with respect to his or her contact with taxpayers. The development and implementation of the program shall be coordinated with the Taxpayers’ Rights Advocate."]
  -- CA:40206@RTC40206.19924389
  | .ca40206 =>
    ["The board shall develop and implement a program that will evaluate an individual employee’s or officer’s performance with respect to his or her contact with taxpayers. The development and implementation of the program shall be coordinated with the Taxpayers’ Rights Advocate."]
  -- CA:43517@RTC43517.199243812
  | .ca43517 =>
    ["The board shall develop and implement a program that will evaluate an individual employee’s or officer’s performance with respect to his or her contact with taxpayers. The development and implementation of the program shall be coordinated with the Taxpayers’ Rights Advocate."]
  -- CA:45862@RTC45862.1993589170
  | .ca45862 =>
    ["The board shall develop and implement a program that will evaluate an individual employee’s or officer’s performance with respect to his or her contact with fee payers. The development and implementation of the program shall be coordinated with the Taxpayers’ Rights Advocate."]
  -- CA:46617@RTC46617.199549733
  | .ca46617 =>
    ["The board shall develop and implement a program that will evaluate an individual employee’s or officer’s performance with respect to his or her contact with feepayers. The development and implementation of the program shall be coordinated with the Taxpayers’ Rights Advocate."]
  -- CA:50156.6@RTC50156.6.199243816
  | .ca50156x6 =>
    ["The board shall develop and implement a program that will evaluate an individual employee’s or officer’s performance with respect to his or her contact with fee payers. The development and implementation of the program shall be coordinated with the Taxpayers’ Rights Advocate."]
  -- CA:55327@RTC55327.19924071
  | .ca55327 =>
    ["The board shall develop and implement a program that will evaluate an individual employee’s or officer’s performance with respect to his or her contact with taxpayers. The development and implementation of the program shall be coordinated with the Taxpayers’ Rights Advocate."]
  -- CA:60627@RTC60627.199491217
  | .ca60627 =>
    ["The board shall develop and implement a program that will evaluate an individual employee’s or officer’s performance with respect to his or her contact with taxpayers. The development and implementation of the program shall be coordinated with the Taxpayers’ Rights Advocate."]
  -- CA:8266@RTC8266.19924382
  | .ca8266 =>
    ["The board shall develop and implement a program that will evaluate an individual employee’s or officer’s performance with respect to his or her contact with taxpayers. The development and implementation of the program shall be coordinated with the Taxpayers’ Rights Advocate."]
  -- CA:9266@RTC9266.19924384
  | .ca9266 =>
    ["The board shall develop and implement a program that will evaluate an individual employee’s or officer’s performance with respect to his or her contact with taxpayers. The development and implementation of the program shall be coordinated with the Taxpayers’ Rights Advocate."]
  -- CA:41166@RTC41166.2021432144
  | .ca41166 =>
    ["The department shall develop and implement a program that will evaluate an individual employee’s or officer’s performance with respect to that person’s contact with taxpayers. The development and implementation of the program shall be coordinated with the Taxpayers’ Rights Advocate."]
  -- CA:21009@RTC21009.198815732
  | .ca21009 =>
    ["(a) The board shall develop and implement a program which will evaluate an individual employee’s or officer’s performance with respect to his or her contact with taxpayers. The development and implementation of the program shall be coordinated with the Taxpayers’ Rights Advocate.",
    "(b) The board shall report to the Legislature on the implementation of this program in its annual report."]
  -- CA:30458.7@RTC30458.7.19924386
  | .ca30458x7 =>
    ["The board shall, in cooperation with the Taxpayers’ Rights Advocate, and other interested taxpayer-oriented groups, develop a plan to reduce the time required to resolve petitions for redetermination and claims for refunds. The plan shall include determination of standard timeframes and special review of cases that take more time than the appropriate standard timeframe."]
  -- CA:32467@RTC32467.19924388
  | .ca32467 =>
    ["The board shall, in cooperation with the Taxpayers’ Rights Advocate, and other interested taxpayer-oriented groups, develop a plan to reduce the time required to resolve petitions for redetermination and claims for refunds. The plan shall include determination of standard timeframes and special review of cases that take more time than the appropriate standard timeframe."]
  -- CA:60628@RTC60628.199491217
  | .ca60628 =>
    ["The board shall, in cooperation with the Taxpayers’ Rights Advocate, and other interested taxpayer-oriented groups, develop a plan to reduce the time required to resolve petitions for redetermination and claims for refunds. The plan shall include determination of standard timeframes and special review of cases that take more time than the appropriate standard timeframe."]
  -- CA:8267@RTC8267.19924382
  | .ca8267 =>
    ["The board shall, in cooperation with the Taxpayers’ Rights Advocate, and other interested taxpayer-oriented groups, develop a plan to reduce the time required to resolve petitions for redetermination and claims for refunds. The plan shall include determination of standard timeframes and special review of cases that take more time than the appropriate standard timeframe."]
  -- CA:40207@RTC40207.19924389
  | .ca40207 =>
    ["The board shall, in cooperation with the Taxpayers’ Rights Advocate, and other interested taxpayer-oriented groups, develop a plan to reduce the time required to resolve petitions for redetermination and claims for refunds. The plan shall include determination of standard timeframes and special review of cases which take more time than the appropriate standard timeframe."]
  -- CA:41167@RTC41167.2021432145
  | .ca41167 =>
    ["The department shall, in cooperation with the Taxpayers’ Rights Advocate, and other interested taxpayer-oriented groups, develop a plan to reduce the time required to resolve petitions for redetermination and claims for refunds. The plan shall include determination of standard timeframes and special review of cases which take more time than the appropriate standard timeframe."]
  -- CA:55328@RTC55328.19924071
  | .ca55328 =>
    ["The board shall, in cooperation with the Taxpayers’ Rights Advocate, and other interested taxpayer-oriented groups, develop a plan to reduce the time required to resolve petitions for redetermination and claims for refunds. The plan shall include determination of standard timeframes and special review of cases which take more time than the appropriate standard timeframe."]
  -- CA:9267@RTC9267.19924384
  | .ca9267 =>
    ["The board shall, in cooperation with the Taxpayers’ Rights Advocate, and other interested taxpayer-oriented groups, develop a plan to reduce the time required to resolve petitions for redetermination and claims for refunds. The plan shall include determination of standard timeframes and special review of cases which take more time than the appropriate standard timeframe."]
  -- CA:43518@RTC43518.199243812
  | .ca43518 =>
    ["The board shall, in cooperation with the Toxic Substances Control Department of the California EPA, the Taxpayers’ Rights Advocate, and other interested taxpayer-oriented groups, develop a plan to reduce the time required to resolve petitions for redetermination and claims for refunds. The plan shall include determination of standard timeframes and special review of cases which take more time than the appropriate standard timeframe."]
  -- CA:45863@RTC45863.201065425
  | .ca45863 =>
    ["The board shall, in cooperation with the Department of Resources Recycling and Recovery, the Taxpayers’ Rights Advocate, and other interested taxpayer-oriented groups, develop a plan to reduce the time required to resolve petitions for redetermination and claims for refunds. The plan shall include the determination of standard timeframes and special review of cases which take more time than the appropriate standard timeframe."]
  -- CA:46618@RTC46618.199549733
  | .ca46618 =>
    ["The board shall, in cooperation with the Department of Fish and Game, the Taxpayers’ Rights Advocate, and other interested feepayer-oriented groups, develop a plan to reduce the time required to resolve petitions for redetermination and claims for refunds. The plan shall include determination of standard timeframes and special review of cases that take more time than the appropriate standard timeframe."]
  -- CA:50156.7@RTC50156.7.199243816
  | .ca50156x7 =>
    ["The board shall, in cooperation with the State Water Resources Control Board, the Taxpayers’ Rights Advocate, and other interested taxpayer-oriented groups, develop a plan to reduce the time required to resolve petitions for redetermination and claims for refunds. The plan shall include determination of standard timeframes and special review of cases that take more time than the appropriate standard timeframe."]
  -- CA:21010@RTC21010.198815732
  | .ca21010 =>
    ["No later than July 1, 1989, the board shall, in cooperation with the State Board of Equalization, the State Bar of California, the California Society of Certified Public Accountants, the Taxpayers’ Rights Advocate, and other interested taxpayer-oriented groups, develop a plan to reduce the time required to resolve amended return claims for refund, protests, and appeals. The plan shall include determination of standard time frames and special review of cases which take more time than the appropriate standard time frame."]
end TaxLaw.StateProcedureExciseAuditDutiesLaw
