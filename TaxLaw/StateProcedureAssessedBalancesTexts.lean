import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.StateProcedureAssessedBalancesLaw
open Lean

inductive Code where
  | ca30202
  | ca30223
  | ca38412
  | ca38423
  | ca40072
  | ca40083
  | ca41071
  | ca41082
  | ca46253
  | ca60302
  | ca60314
  | ca7661
  | ca7674
  | ca8777
  | ca8803
  | ca6482
  | ca6513
  | ca30179
  | ca30366
  | ca32405
  | ca38606
  | ca40116
  | ca41105
  | ca43455
  | ca45655
  | ca46506
  | ca50142x1
  | ca55225
  | ca60524
  | ca6907
  | ca8130
  | ca9155
  | ca6908
  | ca30179x1
  | ca60511
  | ca8108
  | ca11555
  | ca30203
  | ca30222
  | ca38413
  | ca38422
  | ca40073
  | ca40082
  | ca41072
  | ca41081
  | ca46252
  | ca60356
  | ca7714
  | ca8778
  | ca8802
  | ca6483
  | ca6512
  | ca30201
  | ca38411
  | ca40071
  | ca41070
  | ca60310
  | ca7670
  | ca8776
  | ca6481
  | ca32271
  | ca43201
  | ca43201x01
  | ca45201
  | ca46201
  | ca50113
  | ca55061
  | ca30204
  | ca38414
  | ca40074
  | ca41073
  | ca60312
  | ca7672
  | ca8779
  | ca6484
  | ca30205
  | ca38415
  | ca40075
  | ca41074
  | ca60313
  | ca7673
  | ca8780
  | ca6485
  | ca30224
  | ca38424
  | ca40084
  | ca41083
  | ca46254
  | ca8804
  | ca6514
  | ca60303
  | ca7662
  | ca6485x1
  | ca30221
  | ca32291
  | ca38421
  | ca40081
  | ca41080
  | ca46251
  | ca8801
  | ca6511
  | ca60301
  | ca7660
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .ca30202 => "30202"
  | .ca30223 => "30223"
  | .ca38412 => "38412"
  | .ca38423 => "38423"
  | .ca40072 => "40072"
  | .ca40083 => "40083"
  | .ca41071 => "41071"
  | .ca41082 => "41082"
  | .ca46253 => "46253"
  | .ca60302 => "60302"
  | .ca60314 => "60314"
  | .ca7661 => "7661"
  | .ca7674 => "7674"
  | .ca8777 => "8777"
  | .ca8803 => "8803"
  | .ca6482 => "6482"
  | .ca6513 => "6513"
  | .ca30179 => "30179"
  | .ca30366 => "30366"
  | .ca32405 => "32405"
  | .ca38606 => "38606"
  | .ca40116 => "40116"
  | .ca41105 => "41105"
  | .ca43455 => "43455"
  | .ca45655 => "45655"
  | .ca46506 => "46506"
  | .ca50142x1 => "50142.1"
  | .ca55225 => "55225"
  | .ca60524 => "60524"
  | .ca6907 => "6907"
  | .ca8130 => "8130"
  | .ca9155 => "9155"
  | .ca6908 => "6908"
  | .ca30179x1 => "30179.1"
  | .ca60511 => "60511"
  | .ca8108 => "8108"
  | .ca11555 => "11555"
  | .ca30203 => "30203"
  | .ca30222 => "30222"
  | .ca38413 => "38413"
  | .ca38422 => "38422"
  | .ca40073 => "40073"
  | .ca40082 => "40082"
  | .ca41072 => "41072"
  | .ca41081 => "41081"
  | .ca46252 => "46252"
  | .ca60356 => "60356"
  | .ca7714 => "7714"
  | .ca8778 => "8778"
  | .ca8802 => "8802"
  | .ca6483 => "6483"
  | .ca6512 => "6512"
  | .ca30201 => "30201"
  | .ca38411 => "38411"
  | .ca40071 => "40071"
  | .ca41070 => "41070"
  | .ca60310 => "60310"
  | .ca7670 => "7670"
  | .ca8776 => "8776"
  | .ca6481 => "6481"
  | .ca32271 => "32271"
  | .ca43201 => "43201"
  | .ca43201x01 => "43201.01"
  | .ca45201 => "45201"
  | .ca46201 => "46201"
  | .ca50113 => "50113"
  | .ca55061 => "55061"
  | .ca30204 => "30204"
  | .ca38414 => "38414"
  | .ca40074 => "40074"
  | .ca41073 => "41073"
  | .ca60312 => "60312"
  | .ca7672 => "7672"
  | .ca8779 => "8779"
  | .ca6484 => "6484"
  | .ca30205 => "30205"
  | .ca38415 => "38415"
  | .ca40075 => "40075"
  | .ca41074 => "41074"
  | .ca60313 => "60313"
  | .ca7673 => "7673"
  | .ca8780 => "8780"
  | .ca6485 => "6485"
  | .ca30224 => "30224"
  | .ca38424 => "38424"
  | .ca40084 => "40084"
  | .ca41083 => "41083"
  | .ca46254 => "46254"
  | .ca8804 => "8804"
  | .ca6514 => "6514"
  | .ca60303 => "60303"
  | .ca7662 => "7662"
  | .ca6485x1 => "6485.1"
  | .ca30221 => "30221"
  | .ca32291 => "32291"
  | .ca38421 => "38421"
  | .ca40081 => "40081"
  | .ca41080 => "41080"
  | .ca46251 => "46251"
  | .ca8801 => "8801"
  | .ca6511 => "6511"
  | .ca60301 => "60301"
  | .ca7660 => "7660"

def Code.words : Code → List String
  -- CA:30202@RTC30202.1984102033
  | .ca30202 =>
    ["The amount of the determination, exclusive of penalties, shall bear interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date the amount of the tax, or any portion thereof, should have been reported until the date of payment."]
  -- CA:30223@RTC30223.1984102034
  | .ca30223 =>
    ["The amount of the determination, exclusive of penalties, shall bear interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date the amount, or any portion thereof, should have been reported until the date of payment."]
  -- CA:38412@RTC38412.202143233
  | .ca38412 =>
    ["The amount of the determination, exclusive of penalties, shall bear interest at the modified adjusted rate per month, or fraction thereof, as defined in Section 6591.5, from the last day of the month following the quarterly period for which the amount or any portion thereof should have been returned until the date of payment."]
  -- CA:38423@RTC38423.202143234
  | .ca38423 =>
    ["The amount of the determination, exclusive of penalties, shall bear interest at the modified adjusted rate per month, or fraction thereof, as defined in Section 6591.5, from the last day of the month following the quarterly period for which the amount or any portion thereof should have been returned until the date of payment."]
  -- CA:40072@RTC40072.1984102045
  | .ca40072 =>
    ["The amount of the determination, exclusive of penalties, shall bear interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the last day of the month following the quarterly period for which the amount or any portion thereof should have been returned until the day of payment."]
  -- CA:40083@RTC40083.1984102046
  | .ca40083 =>
    ["The amount of the determination, exclusive of penalties, shall bear interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the last day of the month following the quarterly period for which the amount or any portion thereof should have been returned until the date of payment."]
  -- CA:41071@RTC41071.198559128
  | .ca41071 =>
    ["The amount of the determination, exclusive of penalties, shall bear interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the day specified pursuant to Section 41051 for which the amount or any portion thereof should have been returned until the date of payment."]
  -- CA:41082@RTC41082.198559131
  | .ca41082 =>
    ["The amount of the determination, exclusive of penalties, shall bear interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the day specified pursuant to Section 41051 for which the amount or any portion thereof should have been returned until the date of payment."]
  -- CA:46253@RTC46253.19913006
  | .ca46253 =>
    ["The amount of the determination, exclusive of penalties, shall bear interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from date the amount of the fee, or any portion thereof, became due and payable until the date of payment."]
  -- CA:60302@RTC60302.199491217
  | .ca60302 =>
    ["Each determination so made, exclusive of penalties, shall bear interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the last day of the month following the reporting period for which the amount or any portion thereof should have been returned until the date of payment."]
  -- CA:60314@RTC60314.199491217
  | .ca60314 =>
    ["All deficiency determinations, exclusive of penalty, shall bear interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the last day of the calendar month following the reporting period for which the amount or any portion thereof should have been returned until the date of payment."]
  -- CA:7661@RTC7661.2000105312
  | .ca7661 =>
    ["All determinations so made, exclusive of penalties, shall bear interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the last day of the month after the close of the monthly period for which the amount or any portion thereof should have been returned until the date of payment."]
  -- CA:7674@RTC7674.2000105312
  | .ca7674 =>
    ["All deficiency determinations, exclusive of penalty, shall bear interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the last day of the month following the close of the monthly period for which the amount or any portion thereof should have been returned until the date of payment."]
  -- CA:8777@RTC8777.199555526
  | .ca8777 =>
    ["The amount of the determination, exclusive of penalties, shall bear interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the last day of the calendar month following the reporting period for which the amount of the tax, or any portion thereof, should have been reported until the date of payment."]
  -- CA:8803@RTC8803.199555528
  | .ca8803 =>
    ["The amount of the determination, exclusive of penalties, shall bear interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the last day of the calendar month following the reporting period for which the amount, or any portion thereof, should have been reported until the date of payment."]
  -- CA:6482@RTC6482.198410203
  | .ca6482 =>
    ["The amount of the determination, exclusive of penalties, shall bear interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the last day of the month following the quarterly period for which the amount or any portion thereof should have been returned until the date of payment."]
  -- CA:6513@RTC6513.198410204
  | .ca6513 =>
    ["The amount of the determination, exclusive of penalties, shall bear interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the last day of the month following the quarterly period for which the amount or any portion thereof should have been returned until the date of payment."]
  -- CA:30179@RTC30179.19976208
  | .ca30179 =>
    ["Interest shall be computed, allowed, and paid upon any overpayment for the purchase of stamps or meter register settings at the modified adjusted rate per month established pursuant to Section 6591.5, from the 26th day of the calendar month following the period during which the overpayment was made. In addition, a refund or credit shall be made of any interest imposed upon the claimant with respect to the amount being refunded or credited.",
    "The interest shall be paid as follows:",
    "(a) In the case of a refund, to the 25th day of the calendar month following the date upon which the claimant, if he or she has not already filed a claim, is notified by the board that a claim may be filed or the date upon which the claim is approved by the board, whichever date is earlier.",
    "(b) In the case of a credit, to the same date as that to which interest is computed on the tax or amount against which the credit is applied."]
  -- CA:30366@RTC30366.19976209
  | .ca30366 =>
    ["Interest shall be computed, allowed, and paid upon any overpayment of any amount of tax at the modified adjusted rate per month established pursuant to Section 6591.5, from the 26th day of the calendar month following the period during which the overpayment was made. In addition, a refund or credit shall be made of any interest imposed upon the claimant with respect to the amount being refunded or credited.",
    "The interest shall be paid as follows:",
    "(a) In the case of a refund, to the 25th day of the calendar month following the date upon which the claimant, if he or she has not already filed a claim, is notified by the board that a claim may be filed or the date upon which the claim is approved by the board, whichever date is earlier.",
    "(b) In the case of a credit, to the same date as that to which interest is computed on the tax or amount against which the credit is applied."]
  -- CA:32405@RTC32405.199762011
  | .ca32405 =>
    ["Interest shall be computed, allowed, and paid upon any overpayment of any amount of tax at the modified adjusted rate per month established pursuant to Section 6591.5, from the 16th day of the calendar month following the period during which the overpayment was made. In addition, a refund or credit shall be made of any interest imposed upon the claimant with respect to the amount being refunded or credited.",
    "The interest shall be paid as follows:",
    "(a) In the case of a refund, to the 15th day of the calendar month following the date upon which the claimant, if he or she has not already filed a claim, is notified by the board that a claim may be filed or the date upon which the claim is approved by the board, whichever date is earlier.",
    "(b) In the case of a credit, to the same date as that to which interest is computed on the tax or amount against which the credit is applied."]
  -- CA:38606@RTC38606.202143238
  | .ca38606 =>
    ["Interest shall be paid upon any overpayment of any amount of tax at the modified adjusted rate per month, or fraction thereof, as defined in Section 6591.5, from the last day of the calendar month following the quarterly period for which the overpayment was made; but no refund or credit shall be made of any interest imposed upon the person making the overpayment with respect to the amount being refunded or credited.",
    "The interest shall be paid as follows:",
    "(a) In the case of a refund, to the last day of the calendar month following the date upon which the person making the overpayment, if the person has not already filed a claim, is notified by the department that a claim may be filed or the date upon which the claim is approved by the department, whichever date is the earlier.",
    "(b) In the case of a credit, to the same date as that to which interest is computed on the tax or amount against which the credit is applied."]
  -- CA:40116@RTC40116.199762012
  | .ca40116 =>
    ["Interest at the modified adjusted rate per month established pursuant to Section 6591.5, shall be paid upon any overpayment of any amount of surcharge from the first day of the calendar month following the month during which the overpayment was made. In addition, a refund or credit shall be made of any interest imposed upon the person making the overpayment with respect to the amount being refunded or credited.",
    "The interest shall be paid as follows:",
    "(a) In the case of a refund, to the last day of the calendar month following the date upon which the person making the overpayment, if he or she has not already filed a claim, is notified by the board that a claim may be filed or the date upon which the claim is approved by the board, whichever date is the earlier.",
    "(b) In the case of a credit, to the same date as that to which interest is computed on the surcharge or amount against which the credit is applied."]
  -- CA:41105@RTC41105.202274731
  | .ca41105 =>
    ["Interest shall be paid upon any overpayment of any amount of surcharges at the modified adjusted rate per month established pursuant to Section 6591.5, from the first day of the calendar month following the month during which the overpayment was made. In addition, a refund or credit shall be made of any interest imposed upon the person making the overpayment with respect to the amount being refunded or credited.",
    "The interest shall be paid as follows:",
    "(a) In the case of a refund, to the last day of the calendar month following the date upon which the person making the overpayment, if the person has not already filed a claim, is notified by the department that a claim may be filed or the date upon which the claim is approved by the department, whichever date is the earlier.",
    "(b) In the case of a credit, to the same date as that to which interest is computed on the surcharge or amount against which the credit is applied."]
  -- CA:43455@RTC43455.199762013
  | .ca43455 =>
    ["Interest shall be computed, allowed, and paid upon any overpayment of any amount of tax at the modified adjusted rate per month established pursuant to Section 6591.5, from the first day of the monthly period following the period during which the overpayment was made. For purposes of this section, “monthly period” means the month commencing on the day after the due date of the payment through the same date as the due date in each successive month. In addition, a refund or credit shall be made of any interest imposed upon the claimant with respect to the amount being refunded or credited.",
    "The interest shall be paid as follows:",
    "(a) In the case of a refund, to the last day of the monthly period following the date upon which the claimant, if he or she has not already filed a claim, is notified by the board that a claim may be filed or the date upon which the claim is approved by the board, whichever date is earlier.",
    "(b) In the case of a credit, to the same date as that to which interest is computed on the tax or amount against which the credit is applied."]
  -- CA:45655@RTC45655.199762014
  | .ca45655 =>
    ["Interest shall be computed, allowed, and paid upon any overpayment of any amount of fee at the modified adjusted rate per month established pursuant to Section 6591.5, from the first day of the monthly period following the period during which the overpayment was made. For purposes of this section, “monthly period” means the month commencing on the day after the due date of the payment through the same date as the due date in each successive month. In addition, a refund or credit shall be made of any interest imposed upon the claimant with respect to the amount being refunded or credited.",
    "The interest shall be paid as follows:",
    "(a) In the case of a refund, to the last day of the monthly period following the date upon which the claimant, if he or she has not already filed a claim, is notified by the board that a claim may be filed or the date upon which the claim is approved by the board, whichever date is earlier.",
    "(b) In the case of a credit, to the same date as that to which interest is computed on the fee or amount against which the credit is applied."]
  -- CA:46506@RTC46506.199762015
  | .ca46506 =>
    ["Interest shall be computed, allowed, and paid upon any overpayment of any amount of fee at the modified adjusted rate per month established pursuant to Section 6591.5, from the 26th day of the calendar month following the period during which the overpayment was made. In addition, a refund or credit shall be made of any interest imposed upon the claimant with respect to the amount being refunded or credited.",
    "The interest shall be paid as follows:",
    "(a) In the case of a refund, to the 25th day of the calendar month following the date upon which the claimant, if he or she has not already filed a claim, is notified by the board that a claim may be filed or the date upon which the claim is approved by the board, whichever date is earlier.",
    "(b) In the case of a credit, to the same date as that to which interest is computed on the fee or amount against which the credit is applied."]
  -- CA:50142.1@RTC50142.1.199762017
  | .ca50142x1 =>
    ["Interest shall be computed, allowed, and paid upon any overpayment of any amount of fee at the modified adjusted rate per month established pursuant to Section 6591.5, from the 26th day of the calendar month following the period during which the overpayment was made. In addition, a refund or credit shall be made of any interest imposed upon the claimant with respect to the amount being refunded or credited.",
    "The interest shall be paid as follows:",
    "(a) In the case of a refund, to the 25th day of the calendar month following the date upon which the claimant, if he or she has not already filed a claim, is notified by the board that a claim may be filed or the date upon which the claim is approved by the board, whichever date is earlier.",
    "(b) In the case of a credit, to the same date as that to which interest is computed on the fee or amount against which the credit is applied."]
  -- CA:55225@RTC55225.199762020
  | .ca55225 =>
    ["Interest shall be computed, allowed, and paid upon any overpayment of any amount of fee at the modified adjusted rate per month established pursuant to Section 6591.5, from the first day of the monthly period following the period during which the overpayment was made. For purposes of this section, “monthly period” means the period commencing on the day after the due date of the payment and continuing through the same date in the immediately following month. In addition, a refund or credit shall be made of any interest imposed upon the claimant with respect to the amount being refunded or credited.",
    "The interest shall be paid as follows:",
    "(a) In the case of a refund, to the last day of the monthly period following the date upon which the claimant, if he or she has not already filed a claim, is notified by the board that a claim may be filed or the date upon which the claim is approved by the board, whichever date is earlier.",
    "(b) In the case of a credit, to the same date as to that to which interest is computed on the fee or amount against which the credit is applied."]
  -- CA:60524@RTC60524.199762026
  | .ca60524 =>
    ["Interest shall be paid upon any overpayment of any amount of tax at the modified adjusted rate per month established pursuant to Section 6591.5 from the first day of the calendar month following the period during which the overpayment is made. In addition, a refund or credit shall be made of any interest imposed upon the claimant with respect to the amount being refunded or credited.",
    "The interest shall be paid as follows:",
    "(a) In the case of a refund, to the last day of the calendar month following the date upon which the person making the overpayment, if he or she has not already filed a claim, is notified by the board that a claim may be filed or the date upon which the claim is approved by the board, whichever date is the earlier.",
    "(b) In the case of a credit, to the same date as that to which interest is computed on the tax or amount against which the credit is applied."]
  -- CA:6907@RTC6907.19912367.4
  | .ca6907 =>
    ["Interest shall be paid upon any overpayment of any amount of tax at the modified adjusted rate per month established pursuant to Section 6591.5, from the first day of the calendar month following the month during which the overpayment was made. In addition, a refund or credit shall be made of any interest imposed upon the person making the overpayment with respect to the amount being refunded or credited.",
    "The interest shall be paid:",
    "(a) In the case of a refund, to the last day of the calendar month following the date upon which the person making the overpayment, if he or she has not already filed a claim, is notified by the board that a claim may be filed or the date upon which the claim is approved by the board, whichever date is the earlier.",
    "(b) In the case of a credit, to the same date as that to which interest is computed on the tax or amount against which the credit is applied."]
  -- CA:8130@RTC8130.2000105335
  | .ca8130 =>
    ["Interest shall be paid upon any overpayment of any amount of tax at the modified adjusted rate per month established pursuant to Section 6591.5, from the first day of the month following the period during which the overpayment is made. In addition, a refund or credit shall be made of any interest imposed upon the claimant with respect to the amount being refunded or credited.",
    "The interest shall be paid as follows:",
    "(a) In the case of a refund, to the last day of the month following the date upon which the person making the overpayment, if he or she has not already filed a claim, is notified by the board that a claim may be filed or the date upon which the claim is approved by the board, whichever date is the earlier.",
    "(b) In the case of a credit, to the same date as that to which interest is computed on the tax or amount against which the credit is applied."]
  -- CA:9155@RTC9155.199555531
  | .ca9155 =>
    ["Interest shall be paid upon any overpayment of any amount of tax at the modified adjusted rate per month established pursuant to Section 6591.5 from the first day of the calendar month following the period during which the overpayment was made. In addition, a refund or credit shall be made of any interest imposed upon the person making the overpayment with respect to the amount being refunded or credited.",
    "The interest shall be paid as follows:",
    "(a) In the case of a refund, to the last day of the calendar month following the date upon which the person making the overpayment, if he or she has not already filed a claim, is notified by the board that a claim may be filed or the date upon which the claim is approved by the board, whichever date is earlier.",
    "(b) In the case of a credit, to the same date as that to which interest is computed on the tax or amount against which the credit is applied."]
  -- CA:6908@RTC6908.1968540
  | .ca6908 =>
    ["(a) If the board determines that any overpayment has been made intentionally or by reason of carelessness, it shall not allow any interest thereon.",
    "(b) If any person who has filed a claim for refund requests the board to defer action on the claim, the board, as a condition to deferring action, may require the claimant to waive interest for the period during which the person requests the board to defer action on the claim."]
  -- CA:30179.1@RTC30179.1.198963423
  | .ca30179x1 =>
    ["No interest shall be allowed on an overpayment of the tax on exported tobacco products which is refunded pursuant to Section 30176.1 or credited against taxes pursuant to Section 30178.2 within 90 days of the claim for the credit or refund."]
  -- CA:60511@RTC60511.19977618
  | .ca60511 =>
    ["Interest shall be paid upon any refund of tax at the modified adjusted rate per month established pursuant to Section 6591.5 from the first day of the calendar month following the day a properly completed claim for refund was received by the board on any claim that has not been paid within 20 calendar days of the receipt of a properly completed claim form by the board.",
    "The interest shall be paid to the last day of the month following the date upon which the claim is approved by the board.",
    "No interest shall be granted on credits taken on tax returns."]
  -- CA:8108@RTC8108.1997768
  | .ca8108 =>
    ["If any claim for refund of tax is paid more than 20 calendar days from the date upon which the claim was received by the Controller, interest shall be computed, allowed, and paid upon that refund of tax at the Pooled Money Investment Account’s Annual Yield Rate in effect on the date prior to the date that the interest on the refund of tax begins to accrue. Interest on the refund of tax shall begin to accrue on the 21st calendar day after the date that a properly completed claim for refund is received by the Controller. The interest shall accrue through the date the Controller refunds the tax. No interest shall be granted on credits taken on tax returns."]
  -- CA:11555@RTC11555.1996108741
  | .ca11555 =>
    ["Interest shall be paid upon the amount of any overpayment of tax at the adjusted annual rate established pursuant to Section 19521 upon the amount found to have been illegally collected from the date of payment of the amount to the date of allowance of credit on account of the overpayment or to a date preceding the date of the refund warrant by not more than 30 days, the date to be determined by the board from the first day of the month following the month the tax becomes due. The interest shall be paid:",
    "(a) In the case of a refund, to the last day of the calendar month following the date upon which the person making the overpayment, if he or she has not already filed a claim, is notified by the board that a claim may be filed or the date upon which the claim is approved by the board, whichever date is the earlier.",
    "(b) In the case of a credit, to the same date as that to which interest is computed on the tax or amount against which the credit is applied."]
  -- CA:30203@RTC30203.19591040
  | .ca30203 =>
    ["In making a determination the board may offset overpayments for a month or months against underpayments for another month or months and against the interest and penalties on the underpayments."]
  -- CA:30222@RTC30222.19591040
  | .ca30222 =>
    ["In making a determination the board may offset overpayments for a month or months against underpayments for another month or months and against interest and penalties on the underpayments."]
  -- CA:38413@RTC38413.1976176
  | .ca38413 =>
    ["In making a determination the board may offset overpayments for a period or periods, together with interest on the overpayments, against underpayments for another period or periods, against penalties, and against the interest on the underpayments. The interest on underpayments and overpayments shall be computed in the manner set forth in Sections 38451 and 38606."]
  -- CA:38422@RTC38422.1976176
  | .ca38422 =>
    ["In making a deterimination the board may offset overpayments for a period or periods, together with interest on the overpayments, against underpayments for another period or periods, against penalties, and against the interest on the underpayments. The interest on underpayments and overpayments shall be computed in the manner set forth in Sections 38451 and 38606."]
  -- CA:40073@RTC40073.1974991
  | .ca40073 =>
    ["In making a determination the board may offset overpayments for a period or periods, together with interest on the overpayments, against underpayments for another period or periods, against penalties, and against the interest on the underpayments."]
  -- CA:40082@RTC40082.1974991
  | .ca40082 =>
    ["In making a determination the board may offset overpayments for a period or periods, together with interest on the overpayments, against underpayments for another period or periods, against penalties, and against the interest on the underpayments."]
  -- CA:41072@RTC41072.202143279
  | .ca41072 =>
    ["In making a determination the department may offset overpayments for another period or periods, against underpayments for another period or periods, against penalties, and against the interest on the underpayments."]
  -- CA:41081@RTC41081.202143285
  | .ca41081 =>
    ["In making a determination the department may offset overpayments for a period or periods, together with interest on the overpayments, against underpayments for another period or periods, against penalties, and against the interest on the underpayments."]
  -- CA:46252@RTC46252.19913006
  | .ca46252 =>
    ["In making a determination, the board may offset overpayments for a period or periods, together with interest on the overpayments, against underpayments for another period or periods, against penalties, and against the interest on the underpayments."]
  -- CA:60356@RTC60356.199491217
  | .ca60356 =>
    ["In making a determination, the board may offset overpayments for a period or periods, together with interest on the overpayments, against underpayments for another period or periods, against penalties, and against the interest on the underpayments. The interest on the underpayments and overpayments shall be computed in the manner set forth in Sections 60314 and 60524."]
  -- CA:7714@RTC7714.2000105312
  | .ca7714 =>
    ["In making a determination the board may offset overpayments for a period or periods, together with interest on the overpayments, against underpayments for another period or periods, against penalties, and against the interest on the underpayments. The interest on the underpayments and overpayments shall be computed in the manner set forth in Sections 7674 and 8130."]
  -- CA:8778@RTC8778.194138
  | .ca8778 =>
    ["In making a determination the board may offset overpayments for a month or months against underpayments for another month or months and against the interest and penalties on the underpayments."]
  -- CA:8802@RTC8802.194138
  | .ca8802 =>
    ["In making a determination the board may offset overpayments for a month or months against underpayments for another month or months and against interest and penalties on the underpayments."]
  -- CA:6483@RTC6483.194136
  | .ca6483 =>
    ["In making a determination the board may offset overpayments for a period or periods, together with interest on the overpayments, against underpayments for another period or periods, against penalties, and against the interest on the underpayments. The interest on underpayments and overpayments shall be computed in the manner set forth in Sections 6591 and 6907."]
  -- CA:6512@RTC6512.194136
  | .ca6512 =>
    ["In making a determination the board may offset overpayments for a period or periods, together with interest on the overpayments, against underpayments for another period or periods, against penalties, and against the interest on the underpayments. The interest on underpayments and overpayments shall be computed in the manner set forth in Sections 6591 and 6907."]
  -- CA:30201@RTC30201.198963431
  | .ca30201 =>
    ["If the board is dissatisfied with the report or return filed by any person, it may compute and determine the amount to be paid upon the basis of any information available to it. One or more deficiency determinations may be made of the amount of tax due for one or for more than one month."]
  -- CA:38411@RTC38411.1976176
  | .ca38411 =>
    ["If the board is not satisfied with the return or returns of the tax or the amount of tax required to be paid to the state by any person, it may compute and determine the amount required to be paid upon the basis of the facts contained in the return or returns or upon the basis of any information within its possession or that may come into its possession. One or more deficiency determinations may be made of the amount due for one or for more than one period."]
  -- CA:40071@RTC40071.1974991
  | .ca40071 =>
    ["If the board is not satisfied with return or returns of the surcharge or the amount of surcharge required to be paid to the state by any person, it may compute and determine the amount required to be paid upon the basis of the facts contained in the return or returns or upon the basis of any information within its possession or that may come into its possession. One or more deficiency determinations may be made of the amount payable for one or for more than one period."]
  -- CA:41070@RTC41070.202274725
  | .ca41070 =>
    ["If the department is not satisfied with return or returns of the surcharges or the amount of surcharges required to be paid upon the basis of the facts contained in the return or returns or upon the basis of any information within its possession or that may come into its possession, one or more deficiency determinations may be made of the amounts payable for one or for more than one period."]
  -- CA:60310@RTC60310.199491217
  | .ca60310 =>
    ["If the board is not satisfied with the return made by any person, it may make a deficiency determination of the tax required to be paid by the person based upon information contained in the return or upon any information in the possession of the board. The board may make a determination for more than one period and may make one or more determinations for the same period. When a business is discontinued, a determination may be made at any time thereafter within the period specified in Section 60315, as to liability arising out of that business, irrespective of whether the determination is issued prior to the due date of the liability as otherwise specified in this part."]
  -- CA:7670@RTC7670.2000105312
  | .ca7670 =>
    ["If the board is not satisfied with the return made by any supplier, it may make a deficiency determination of the tax required to be paid by the supplier based upon information contained in the return or upon any information in the possession of the board. The board may make a determination for more than one period and may make one or more determinations for the same period. When a business is discontinued a determination may be made at any time thereafter, within the period specified in Section 7675, as to liability arising out of that business, irrespective of whether the determination is issued prior to the due date of the liability as otherwise specified in this part."]
  -- CA:8776@RTC8776.1963556
  | .ca8776 =>
    ["If the board is dissatisfied with the return filed, it may compute and determine the amount to be paid upon the basis of any information available to it. One or more deficiency determinations may be made of the amount of tax due for one or for more than one month. When a business is discontinued a determination may be made at any time thereafter, within the periods specified in Section 8782, as to liability arising out of that business, irrespective of whether the determination is issued prior to the due date of the liability as otherwise specified in this part."]
  -- CA:6481@RTC6481.19849303
  | .ca6481 =>
    ["If the board is not satisfied with the return or returns of the tax or the amount of tax, or other amount, required to be paid to the state by any person, it may compute and determine the amount required to be paid upon the basis of the facts contained in the return or returns or upon the basis of any information within its possession or that may come into its possession. One or more deficiency determinations may be made of the amount due for one or for more than one period. When a business is discontinued a determination may be made at any time thereafter, within the periods specified in Section 6487, as to liability arising out of that business, irrespective of whether the determination is issued prior to the due date of the liability as otherwise specified in this part."]
  -- CA:32271@RTC32271.202449945
  | .ca32271 =>
    ["(a) If the board is dissatisfied with the return or returns filed or amount of tax paid to the state by any taxpayer, it may compute and determine the amount to be paid based upon any information available to it. One or more additional determinations may be made of the amount of tax due for one or for more than one period. The amount of tax so determined shall bear interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the 15th day after the close of the period for which the amount of the tax, or any portion thereof, should have been reported until the date of payment. In making a determination, the board may offset overpayment for a period or periods against underpayments for another period or periods and against the interest and penalties on the underpayments.",
    "(b) If any part of the deficiency for which a determination of an additional amount due is made is found to have been occasioned by negligence or intentional disregard of this part or authorized rules, a penalty of 10 percent of the amount of the determination shall be added, plus interest as above provided.",
    "(c) If any part of the deficiency for which a determination of an additional amount due is made is found to be occasioned by fraud or an intent to evade this part or authorized rules, a penalty of 25 percent of the amount of the determination shall be added, plus interest as above provided.",
    "(d) The board shall give to the taxpayer written notice of its determination. The notice shall be served in one of the following manners:",
    "(1) By placing the notice in a sealed envelope, with postage paid, addressed to the taxpayer at their address as it appears in the records of the board. Service made pursuant to this paragraph shall be deemed complete at the time of the deposit of the notice in the United States Post Office, or a mailbox, sub-post office, substation or mail chute or other facility regularly maintained or provided by the United States Postal Service without extension of time for any reason.",
    "(2) By personally delivering the notice to the person to be served. Service made pursuant to this paragraph shall be deemed complete at the time of delivery. Personal service to a corporation may be made by delivery of a notice to any person designated in the Code of Civil Procedure to be served for the corporation with summons and complaint in a civil action.",
    "(3) (A) By delivering the notice electronically via secure transmission when either of the following applies:",
    "(i) The taxpayer requests the notice of determination to be sent electronically via secure transmission.",
    "(ii) The board has evidence that the taxpayer no longer receives mail at the address of record and has previously provided an address for electronic mail.",
    "(B) Service provided pursuant to subparagraph (A) shall be deemed complete at the time the board electronically transmits the notice via the taxpayer’s secure web portal, without extension of time for any reason."]
  -- CA:43201@RTC43201.20266212
  | .ca43201 =>
    ["(a) If the California Department of Tax and Fee Administration is dissatisfied with the return or report filed or the amount of tax paid to the state by any taxpayer, or if no return or report has been filed or no payment or payments of the taxes have been made to the state by a taxpayer, the California Department of Tax and Fee Administration may compute and determine the amount to be paid, based upon any information available to it. In addition, where the California Department of Tax and Fee Administration is authorized to collect a tax for another state agency, the California Department of Tax and Fee Administration may issue a notice of determination or similar billing document for collection of the tax. One or more additional determinations may be made of the amount of tax due for one, or for more than one, period. The amount of tax so determined shall bear interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date the amount of the tax, or any portion thereof, became due and payable until the date of payment. In making a determination, the California Department of Tax and Fee Administration may offset overpayments for a period or periods against underpayments for another period or periods and against the interest and penalties on the underpayments.",
    "(b) If any part of the deficiency for which a determination of an additional amount due is found to have been occasioned by negligence or intentional disregard of this part or authorized regulations, a penalty of 10 percent of the amount of the determination shall be added, plus interest as provided above.",
    "(c) If any part of the deficiency for which a determination of an additional amount due is found to be occasioned by fraud or an intent to evade this part or authorized regulations, a penalty of 25 percent of the amount of the determination shall be added, plus interest as provided in subdivision (a).",
    "(d) The California Department of Tax and Fee Administration shall give to the taxpayer written notice of its determination. The notice shall be served in one of the following manners:",
    "(1) By placing the notice in a sealed envelope, with postage paid, addressed to the taxpayer at their address as it appears in the records of the California Department of Tax and Fee Administration. Service made pursuant to this paragraph shall be deemed complete at the time of the deposit of the notice in a United States Post Office, or a mailbox, sub-post office, substation, or mail chute, or other facility regularly maintained or provided by the United States Postal Service without extension of time for any reason.",
    "(2) By personally delivering the notice to the person to be served. Service made pursuant to this paragraph shall be deemed complete at the time of delivery. Personal service to a corporation may be made by delivery of a notice to any person designated in the Code of Civil Procedure to be served for the corporation with summons and complaint in a civil action.",
    "(3) (A) By delivering the notice electronically via secure transmission when either of the following applies:",
    "(i) The taxpayer requests the notice of determination to be sent electronically via secure transmission.",
    "(ii) The California Department of Tax and Fee Administration has evidence that the taxpayer no longer receives mail at the address of record and has previously provided an address for electronic mail.",
    "(B) Service provided pursuant to subparagraph (A) shall be deemed complete at the time the California Department of Tax and Fee Administration electronically transmits the notice via the taxpayer’s secure web portal, without extension of time for any reason.",
    "(e) This section does not apply to a return or payment that becomes due on or after November 30, 2024, for any fee imposed pursuant to Section 25205.5 or former Section 25205.5.2 of the Health and Safety Code."]
  -- CA:43201.01@RTC43201.01.20266213
  | .ca43201x01 =>
    ["(a) If the California Department of Tax and Fee Administration is dissatisfied with the return or report filed or the amount of fee paid to the state by any feepayer, or if no return or report has been filed or no payment or payments of the fees have been made to the state by a feepayer, the California Department of Tax and Fee Administration may compute and determine the amount to be paid, based upon any information available to it. In addition, where the California Department of Tax and Fee Administration is authorized to collect a fee for another state agency, the California Department of Tax and Fee Administration may issue a notice of determination or similar billing document for collection of the fee. One or more additional determinations may be made of the amount of fee due for one, or for more than one, period. The amount of fee so determined shall bear interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date the amount of the fee, or any portion thereof, became due and payable until the date of payment. In making a determination, the California Department of Tax and Fee Administration may offset overpayments for a period or periods against underpayments for another period or periods and against the interest and penalties on the underpayments.",
    "(b) If any part of the deficiency for which a determination of an additional amount due is found to have been occasioned by negligence or intentional disregard of this part or authorized regulations, a penalty of 10 percent of the amount of the determination shall be added, plus interest as provided in subdivision (a).",
    "(c) If a feepayer willfully or knowingly provides incorrect information or withholds information that results in a deficient payment or nonpayment, as determined by California Department of Tax and Fee Administration based upon a preponderance of the evidence, a penalty of 300 percent of the amount of the determination shall be added.",
    "(d) Notwithstanding any other limitation to the maximum penalty amount imposed for any one payment or return specified in this part, the penalties imposed pursuant to this section shall be in addition to any other penalties imposed under this part.",
    "(e) The California Department of Tax and Fee Administration shall give to the feepayer written notice of its determination. The notice shall be served in one of the following manners:",
    "(1) By placing the notice in a sealed envelope, with postage paid, addressed to the feepayer at their address as it appears in the records of the California Department of Tax and Fee Administration. Service made pursuant to this paragraph shall be deemed complete at the time of the deposit of the notice in a United States post office, or a mailbox, subpost office, substation or mail chute, or other facility regularly maintained or provided by the United States Postal Service without extension of time for any reason.",
    "(2) By personally delivering the notice to the person to be served. Service made pursuant to this paragraph shall be deemed complete at the time of delivery. Personal service to a corporation may be made by delivery of a notice to any person designated in the Code of Civil Procedure to be served for the corporation with summons and complaint in a civil action.",
    "(3) (A) By delivering the notice electronically via secure transmission when either of the following applies:",
    "(i) The feepayer requests the notice of determination to be sent electronically via secure transmission.",
    "(ii) The California Department of Tax and Fee Administration has evidence that the feepayer no longer receives mail at the address of record and has previously provided an address for electronic mail.",
    "(B) Service provided pursuant to subparagraph (A) shall be deemed complete at the time the California Department of Tax and Fee Administration electronically transmits the notice via the feepayer’s secure web portal, without extension of time for any reason.",
    "(f) This section shall only apply to a return or payment that becomes due on or after November 30, 2024, for any fee imposed pursuant to Section 25205.5 or former Section 25205.5.2 of the Health and Safety Code."]
  -- CA:45201@RTC45201.202449989
  | .ca45201 =>
    ["(a) If the department is dissatisfied with the report or return filed or the amount of fee paid to the state by any fee payer, or if no report or return has been filed or no payment or payments of the fees have been made to the state by a fee payer, the department may compute and determine the amount to be paid, based upon any information available to it. One or more additional determinations may be made of the amount of fee due for one, or for more than one, period. The amount of fee so determined shall bear interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date the amount of the fee, or any portion thereof, became due and payable until the date of payment. In making a determination, the department may offset overpayments for a period or periods against underpayments for another period or periods and against the interest and penalties on the underpayments.",
    "(b) If any part of the deficiency for which a determination of an additional amount due is made is found to have been occasioned by negligence or intentional disregard of this part or regulations adopted by the department pursuant to this part, a penalty of 10 percent of the amount of that determination shall be added, plus interest as provided in subdivision (a).",
    "(c) If any part of the deficiency for which a determination of an additional amount due is made is found to be occasioned by fraud or an intent to evade this part or authorized regulations, a penalty of 25 percent of the amount of the determination shall be added, plus interest as provided in subdivision (a).",
    "(d) The department shall give to the fee payer written notice of its determination. The notice shall be served in one of the following manners:",
    "(1) By placing the notice in a sealed envelope, with postage paid, addressed to the fee payer at their address as it appears in the records of the department. Service made pursuant to this paragraph shall be deemed complete at the time of the deposit of the notice in a United States Post Office, or a mailbox, sub-post office, substation, mail chute, or other facility regularly maintained or provided by the United States Postal Service, without extension of time for any reason.",
    "(2) By personally delivering the notice to the person to be served. Service made pursuant to this paragraph shall be deemed complete at the time of delivery. Personal service to a corporation may be made by delivery of a notice to any person designated in the Code of Civil Procedure to be served for the corporation with summons and complaint in a civil action.",
    "(3) (A) By delivering the notice electronically via secure transmission when either of the following applies:",
    "(i) The feepayer requests the notice of determination to be sent electronically via secure transmission.",
    "(ii) The department has evidence that the feepayer no longer receives mail at the address of record and has previously provided an address for electronic mail.",
    "(B) Service provided pursuant to subparagraph (A) shall be deemed complete at the time the department electronically transmits the notice via the feepayer’s secure web portal, without extension of time for any reason."]
  -- CA:46201@RTC46201.19913006
  | .ca46201 =>
    ["(a) If the board is dissatisfied with the return filed or the amount of fee paid to the state by any feepayer, the board may compute and determine the amount to be paid, based upon any information available to it. One or more deficiency determinations may be made of the amount of fee due for one or for more than one period. When a business is discontinued, a determination may be made at any time thereafter, within the period specified in Section 46204, as to liability arising out of that business, irrespective of whether the determination is issued prior to the due date of the liability as otherwise specified in this part. In making a determination, the board may offset overpayments for a period or periods against underpayments for another period or periods and against the interest and penalties on the underpayments.",
    "(b) The amount of fee so determined shall bear interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date the amount of the fee, or any portion thereof, became due and payable until the date of payment.",
    "(c) If any part of the deficiency for which a determination of an additional amount due is made is found to have been occasioned by negligence or intentional disregard of this part or regulations adopted pursuant thereto, a penalty of 10 percent of the amount of the determination shall be added, plus interest as provided in subdivision (b).",
    "(d) If any part of the deficiency for which a determination of an additional amount due is made is found to be occasioned by fraud or an intent to evade this part or regulations adopted pursuant thereto, a penalty of 25 percent of the amount of the determination shall be added, plus interest as provided in subdivision (b)."]
  -- CA:50113@RTC50113.2024499105
  | .ca50113 =>
    ["(a) If the department is dissatisfied with the report filed or the amount of fee paid to the department under this part by any fee payer, or if no report has been filed or no payment or payments of the fees have been made to the state by a fee payer, the department may compute and determine the amount to be paid, based upon any information available to it. One or more additional determinations may be made of the amount of fee due for one, or for more than one, period. The amount of fee so determined shall bear interest at the modified rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date the amount of the fee, or any portion thereof, became due and payable until the date of payment. In making a determination, the department may offset overpayments for a period or periods against underpayments for another period or periods and against the interest and penalties on the underpayments.",
    "(b) If any part of the deficiency for which a determination of an additional amount due is made is found to have been occasioned by negligence or intentional disregard of this part or regulations adopted by the department pursuant to this part, a penalty of 10 percent of the amount of that determination shall be added, plus interest as provided in subdivision (a).",
    "(c) If any part of the deficiency for which a determination of an additional amount due is made is found to be occasioned by fraud or an intent to evade this part or regulations adopted pursuant to this part, a penalty of 25 percent of the amount of the determination shall be added, plus interest as provided in subdivision (a).",
    "(d) The department shall give to the fee payer written notice of its determination. The notice shall be served in one of the following manners:",
    "(1) By placing the notice in a sealed envelope, with postage paid, addressed to the fee payer at the fee payer’s address as it appears in the records of the department. Service made pursuant to this paragraph shall be deemed complete at the time of the deposit in a United States Post Office, or a mailbox, sub-post office, substation, mail chute, or other facility regularly maintained or provided by the United States Postal Service, without extension of time for any reason.",
    "(2) By personally delivering the notice to the person to be served. Service made pursuant to this paragraph shall be deemed complete at the time of delivery. The department may make personal service to a corporation by delivering a notice to any person designated in the Code of Civil Procedure to be served for the corporation with a summons and complaint in a civil action.",
    "(3) (A) By delivering the notice electronically via secure transmission when either of the following applies:",
    "(i) The feepayer requests the notice of determination to be sent electronically via secure transmission.",
    "(ii) The department has evidence that the feepayer no longer receives mail at the address of record and has previously provided an address for electronic mail.",
    "(B) Service provided pursuant to subparagraph (A) shall be deemed complete at the time the department electronically transmits the notice via the feepayer’s secure web portal, without extension of time for any reason."]
  -- CA:55061@RTC55061.2024499111
  | .ca55061 =>
    ["(a) If the department is dissatisfied with the return filed or the amount of the fee paid to the state by any feepayer, or if no return has been filed or no payment of the fee has been made to the state by a feepayer, the department may compute and determine the amount to be paid, based upon any information available to it. In addition, where the department is authorized to collect a fee for another state agency, or where the department is authorized to collect a fee under circumstances where the feepayer is not required to file a return, the department may issue a notice of determination or similar billing document for collection of the fee. One or more additional determinations may be made of the amount of the fee due for one, or for more than one period. The amount of the fee so determined shall bear interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date the amount of the fee, or any portion thereof, became due and payable until the date of payment. In making a determination, the department may offset overpayments for a period or periods against underpayments for another period or periods and against the interest and penalties on the underpayments.",
    "(b) If any part of the deficiency for which a determination of an additional amount due is found to have been occasioned by negligence or intentional disregard of this part or authorized regulations, a penalty of 10 percent of the amount of the determination shall be added, plus interest as provided in subdivision (a).",
    "(c) If any part of the deficiency for which a determination of an additional amount due is found to be occasioned by fraud or an intent to evade this part or authorized regulations, a penalty of 25 percent of the amount of the determination shall be added, plus interest as provided in subdivision (a).",
    "(d) The department shall give to the feepayer written notice of its determination. The notice shall be served in one of the following manners:",
    "(1) By placing the notice in a sealed envelope, with postage paid, addressed to the feepayer at their address as it appears in the records of the department. Service made pursuant to this paragraph shall be deemed complete at the time of the deposit of the notice in a United States Post Office, or a mailbox, sub-post office, substation, or mail chute, or other facility regularly maintained or provided by the United States Postal Service without extension of time for any reason.",
    "(2) By personally delivering the notice to the person to be served. Service made pursuant to this paragraph shall be deemed complete at the time of delivery. Personal service to a corporation may be made by delivery of a notice to any person designated in the Code of Civil Procedure to be served for the corporation with summons and complaint in a civil action.",
    "(3) (A) By delivering the notice electronically via secure transmission when either of the following applies:",
    "(i) The feepayer requests the notice of determination to be sent electronically via secure transmission.",
    "(ii) The department has evidence that the feepayer no longer receives mail at the address of record and has previously provided an address for electronic mail.",
    "(B) Service provided pursuant to subparagraph (A) shall be deemed complete at the time the department electronically transmits the notice via the feepayer’s secure web portal, without extension of time for any reason."]
  -- CA:30204@RTC30204.19591040
  | .ca30204 =>
    ["If any part of the deficiency for which a deficiency determination is made is due to negligence or intentional disregard of this part or the rules and regulations adopted under this part, a penalty of 10 percent of the amount of the determination shall be added thereto."]
  -- CA:38414@RTC38414.1976176
  | .ca38414 =>
    ["If any part of the deficiency for which a deficiency determination is made is due to negligence or intentional disregard of this part or authorized rules and regulations, a penalty of 10 percent of the amount of the determination shall be added thereto."]
  -- CA:40074@RTC40074.1974991
  | .ca40074 =>
    ["If any part of the deficiency for which a deficiency determination is made is due to negligence or intentional disregard of this part or authorized rules and regulations, a penalty of 10 percent of the amount of the determination shall be added thereto."]
  -- CA:41073@RTC41073.202143280
  | .ca41073 =>
    ["If any part of the deficiency for which a deficiency determination is made is due to negligence or intentional disregard of this part or authorized rules and regulations, a penalty of 10 percent of the amount of the determination shall be added thereto."]
  -- CA:60312@RTC60312.199491217
  | .ca60312 =>
    ["If any part of the deficiency for which a deficiency determination is made is due to negligence or intentional disregard of this part or authorized rules and regulations, a penalty of 10 percent of the amount of the determination shall be added thereto."]
  -- CA:7672@RTC7672.2000105312
  | .ca7672 =>
    ["If any part of the deficiency for which a deficiency determination is made is due to neglect or intentional disregard of this part or authorized rules and regulations, a penalty of 10 percent of the amount of the determination shall be added thereto."]
  -- CA:8779@RTC8779.19572129
  | .ca8779 =>
    ["If any part of the deficiency for which a deficiency determination is made is due to negligence or intentional disregard of this part or the rules and regulations adopted under this part, a penalty of 10 percent of the amount of the determination shall be added thereto."]
  -- CA:6484@RTC6484.194136
  | .ca6484 =>
    ["If any part of the deficiency for which a deficiency determination is made is due to negligence or intentional disregard of this part or authorized rules and regulations, a penalty of 10 per cent of the amount of the determination shall be added thereto."]
  -- CA:30205@RTC30205.19591040
  | .ca30205 =>
    ["If any part of the deficiency for which a deficiency determination is made is due to fraud or an intent to evade this part or the rules and regulations adopted under this part, a penalty of 25 percent of the amount of the determination shall be added thereto."]
  -- CA:38415@RTC38415.1976176
  | .ca38415 =>
    ["If any part of the deficiency for which a deficiency determination is made is due to fraud or an intent to evade this part or authorized rules and regulations, a penalty of 25 percent of the amount of the determination shall be added thereto."]
  -- CA:40075@RTC40075.1974991
  | .ca40075 =>
    ["If any part of the deficiency for which a deficiency determination is made is due to fraud or an intent to evade this part or authorized rules and regulations, a penalty of 25 percent of the amount of the determintion shall be added thereto."]
  -- CA:41074@RTC41074.202143281
  | .ca41074 =>
    ["If any part of the deficiency for which a deficiency determination is made is due to fraud or an intent to evade this part or authorized rules and regulations, a penalty of 25 percent of the amount of the determination shall be added thereto."]
  -- CA:60313@RTC60313.199491217
  | .ca60313 =>
    ["If any part of the deficiency for which a deficiency determination is made is due to fraud or an intent to evade the tax, a penalty of 25 percent of the amount of the determination shall be added thereto."]
  -- CA:7673@RTC7673.2000105312
  | .ca7673 =>
    ["If any part of the deficiency for which a deficiency determination is made is due to fraud or an intent to evade the tax, a penalty of 25 percent of the amount of the determination shall be added thereto."]
  -- CA:8780@RTC8780.19572129
  | .ca8780 =>
    ["If any part of the deficiency for which a deficiency determination is made is due to fraud or an intent to evade this part or the rules and regulations adopted under this part, a penalty of 25 percent of the amount of the determination shall be added thereto."]
  -- CA:6485@RTC6485.194136
  | .ca6485 =>
    ["If any part of the deficiency for which a deficiency determination is made is due to fraud or an intent to evade this part or authorized rules and regulations, a penalty of 25 per cent of the amount of the determination shall be added thereto."]
  -- CA:30224@RTC30224.19591040
  | .ca30224 =>
    ["If the failure of a person to file a report is due to fraud or an intent to evade the tax, a penalty of 25 percent of the amount required to be paid by the person, exclusive of penalties, shall be added thereto in addition to the 10 percent penalty provided in Section 30221."]
  -- CA:38424@RTC38424.1976176
  | .ca38424 =>
    ["If the failure of any person to file a return is due to fraud or an intent to evade this part or rules and regulations, a penalty of 25 percent of the amount required to be paid by the person, exclusive of penalties, shall be added thereto in addition to the 10 percent penalty provided in Section 38421."]
  -- CA:40084@RTC40084.1974991
  | .ca40084 =>
    ["If the failure of any person to file a return is due to fraud or an intent to evade this part or rules and regulations, a penalty of 25 percent of the amount required to be paid by the person, exclusive of penalties, shall be added thereto in addition to the 10 percent penalty provided in Section 40081."]
  -- CA:41083@RTC41083.202143286
  | .ca41083 =>
    ["If the failure of any person to file a return is due to fraud or an intent to evade this part or rules and regulations, a penalty of 25 percent of the amount required to be paid by the person, exclusive of penalties, shall be added thereto in addition to the penalty provided in Section 41080."]
  -- CA:46254@RTC46254.19913006
  | .ca46254 =>
    ["If the failure of any person to file a return is due to fraud or an intent to evade this part or regulations adopted pursuant thereto, a penalty of 25 percent of the amount required to be paid by the person, exclusive of penalties, shall be added thereto in addition to the 10 percent penalty provided in Section 46251."]
  -- CA:8804@RTC8804.1963556
  | .ca8804 =>
    ["If the failure of a user to file a return is due to fraud or an intent to evade the tax, a penalty of 25 percent of the amount required to be paid by the user, exclusive of penalties, shall be added thereto in addition to the 10-percent penalty provided in Section 8801."]
  -- CA:6514@RTC6514.1941247
  | .ca6514 =>
    ["If the failure of any person to file a return is due to fraud or an intent to evade this part or rules and regulations, a penalty of 25 per cent of the amount required to be paid by the person, exclusive of penalties, shall be added thereto in addition to the 10 per cent penalty provided in Section 6511."]
  -- CA:60303@RTC60303.199491217
  | .ca60303 =>
    ["If the neglect or refusal of a person to file a return is due to fraud or intent to evade the tax, a penalty of 25 percent of the tax shall be added thereto in addition to the 10-percent penalty provided in Section 60301."]
  -- CA:7662@RTC7662.2000105312
  | .ca7662 =>
    ["If the neglect or refusal of a supplier to file a return is due to fraud or intent to evade the tax, a penalty of 25 percent of the tax shall be added thereto in addition to the 10 percent penalty provided in Section 7660."]
  -- CA:6485.1@RTC6485.1.198414906
  | .ca6485x1 =>
    ["Any purchaser of a vehicle, vessel, or aircraft who registers it outside the State of California for the purpose of evading the payment of taxes due under this part shall be liable for a penalty of 50 percent of any tax determined to be due on the sales price of the vehicle, vessel, or aircraft."]
  -- CA:30221@RTC30221.198963433
  | .ca30221 =>
    ["If any person fails to make a report or return, the board shall make an estimate of the number of cigarettes or the wholesale cost of tobacco products distributed by him or her. The estimate shall be made for the month or months in respect to which the person failed to make a report or return and shall be based upon any information available to the board. Upon the basis of this estimate the board shall compute and determine the amount required to be paid to the state, adding to the sum thus fixed a penalty equal to 10 percent thereof. One or more determinations may be made for one or for more than one month."]
  -- CA:32291@RTC32291.202449949
  | .ca32291 =>
    ["If any taxpayer fails to make a return required by this part, the board shall make an estimate, based upon any information available to it, for the period or periods with respect to which the taxpayer failed to make a return of all alcoholic beverages sold in this state by them. Upon the basis of this estimate the board shall compute and determine the amount required to be paid to the state, adding to the sum thus fixed a penalty equal to 10 percent thereof. One or more determinations may be made of the amount of tax due for one or for more than one period. The amount of tax so determined shall bear interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the 15th day of the month following the close of the period for which the amount of the tax, or any portion thereof, should have been returned until the date of payment. In making a determination the board may offset overpayments for a period or periods against underpayments for another period or periods and against interest and penalties on the underpayments. If any part of the deficiency for which a determination is made is due to negligence or intentional disregard of this part or authorized rules, an additional penalty of 10 percent of the amount of the determination shall be added. If the neglect or refusal of a taxpayer to file a return as required by this part was due to fraud or an intent to evade the tax, there shall be added to the tax a penalty equal to 25 percent thereof in addition to the 10 percent penalty. The board shall give to the taxpayer written notice of the estimate and determination, the notice to be served in the same manner as prescribed for service of notice by Section 32271."]
  -- CA:38421@RTC38421.1981714428
  | .ca38421 =>
    ["If any person fails to make a return, the board shall make an estimate of the amount of the total timber harvested by the person and the immediate harvest value of that timber. The estimate shall be made for the period or periods in respect to which the person failed to make a return and shall be based upon any information which is in the board’s possession or may come into its possession. Upon the basis of this estimate the board shall compute and determine the amount required to be paid to the state, adding to the sum thus arrived at a penalty equal to 10 percent thereof. One or more determinations may be made for one or for more than one period. When a person discontinues activities subject to the tax, a determination may be made at any time thereafter, within the periods specified in Section 38417, as to liability arising out of the person’s activities subject to the tax, irrespective of whether the determination is issued prior to the due date of the liability as otherwise specified in this part."]
  -- CA:40081@RTC40081.1981714429
  | .ca40081 =>
    ["If any person fails to make a return, the board shall make an estimate of the amount of kilowatt-hours sold for consumption by the person, or, as the case may be, of the amount of kilowatt-hours purchased by the person, the consumption of which in this state is subject to the surcharge. The estimate shall be made for the period or periods in respect to which the person failed to make a return and shall be based upon any information which is in the board’s possession or may come into its possession. Upon the basis of this estimate the board shall compute and determine the amount required to be paid to the state, adding to the sum thus arrived at a penalty equal to 10 percent thereof. One or more determinations may be made for one or for more than one period."]
  -- CA:41080@RTC41080.202274726
  | .ca41080 =>
    ["If any person fails to make a return, the department shall make an estimate of the number of access lines or purchases of prepaid mobile telephony services that are subject to the surcharges. The estimate shall be made for the period or periods in respect to which the person failed to make a return and shall be based upon any information which is in the department’s possession or may come into its possession. Upon the basis of this estimate the department shall compute and determine the amounts required to be paid to the state, adding to the sum thus arrived at a penalty equal to 10 percent thereof. One or more determinations may be made for one or for more than one period."]
  -- CA:46251@RTC46251.19913006
  | .ca46251 =>
    ["If any feepayer fails to make a return, the board shall make an estimate of the amount of fee to be paid. The estimate shall be made for the period or periods in respect to which the person failed to make a return and shall be based upon any information which is in the board’s possession or may come into its possession. Upon the basis of this estimate, the board shall compute and determine the amount of fee or other amount required to be paid to the state, adding to the sum thus arrived at a penalty equal to 10 percent thereof. One or more determinations may be made for one or more than one period. When a business is discontinued, a determination may be made at any time thereafter, within the periods specified in Section 46203, as to liability arising out of that business, irrespective of whether the determination is issued prior to the due date of the liability as otherwise specified in this part."]
  -- CA:8801@RTC8801.1963556
  | .ca8801 =>
    ["If any user fails to make a return, the board shall make an estimate of the amount of fuel used by the user which is subject to the tax. The estimate shall be made for the month or months in respect to which the user failed to make a return and shall be based upon any information available to the board. Upon the basis of this estimate the board shall compute and determine the amount required to be paid to the State, adding to the sum thus fixed a penalty equal to 10 percent thereof. One or more determinations may be made for one or for more than one month."]
  -- CA:6511@RTC6511.19849304
  | .ca6511 =>
    ["If any person fails to make a return, the board shall make an estimate of the amount of the gross receipts of the person, or, as the case may be, of the amount of the total sales price of tangible personal property sold or purchased by the person, the storage, use, or other consumption of which in this state is subject to the use tax. The estimate shall be made for the period or periods in respect to which the person failed to make a return and shall be based upon any information which is in the board’s possession or may come in its possession. Upon the basis of this estimate the board shall compute and determine the amount of tax or other amount required to be paid to the state, adding to the sum thus arrived at a penalty equal to 10 percent thereof. One or more determinations may be made for one or for more than one period. When a business is discontinued a determination may be made at any time thereafter, within the periods specified in Section 6487, as to liability arising out of that business, irrespective of whether the determination is issued prior to the due date of the liability as otherwise specified in this part."]
  -- CA:60301@RTC60301.199491217
  | .ca60301 =>
    ["If any person fails, neglects, or refuses to file the return within the time prescribed by this chapter, the board shall estimate the diesel fuel removals, entries, sales, deliveries, or use for the period for which he or she made no return within the time required. Upon the basis of this estimate, the board shall determine the tax due from the person, and shall add to the tax a penalty of 10 percent thereof. The board may make a determination for more than one period and may make one or more determinations for the same period."]
  -- CA:7660@RTC7660.2000105312
  | .ca7660 =>
    ["If any supplier fails, neglects, or refuses to file the return within the time prescribed by this chapter, the board shall estimate the motor vehicle fuel removals, entries or sales for the period for which he or she made no return within the time required. Upon the basis of this estimate the board shall determine the tax due from the supplier, and shall add to the tax a penalty of 10 percent thereof. The board may make a determination for more than one period and may make one or more determinations for the same period."]
end TaxLaw.StateProcedureAssessedBalancesLaw
