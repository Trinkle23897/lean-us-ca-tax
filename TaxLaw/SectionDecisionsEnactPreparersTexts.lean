import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.SectionDecisionsEnactPreparersLaw
open Lean

inductive Code where
  | readCA_19177
  | readCA_19181
  | readUS_6685
  | readUS_6686
  | readUS_6690
  | readUS_6692
  | readUS_6720B
  | readCA_11202
  | readCA_11205
  | readCA_11523
  | readCA_11574_5
  | readCA_13616
  | readCA_16701
  | readCA_2927_6
  | readCA_30002
  | readCA_30013
  | readCA_30214
  | readCA_32006
  | readCA_32415
  | readCA_32556
  | readCA_38604
  | readCA_38804
  | readCA_40002
  | readCA_40114
  | readCA_40177_3
  | readCA_40177_4
  | readCA_40188
  | readCA_41002
  | readCA_41005
  | readCA_41103
  | readCA_41143_8
  | readCA_43004
  | readCA_43009
  | readCA_43054
  | readCA_43056
  | readCA_43057
  | readCA_43453
  | readCA_43475
  | readCA_43604
  | readCA_43607
  | readCA_45004
  | readCA_45008
  | readCA_45653
  | readCA_45705
  | readCA_45953
  | readCA_46004
  | readCA_46453
  | readCA_46504
  | readCA_46525
  | readCA_46703
  | readCA_46706
  | readCA_50104
  | readCA_5302
  | readCA_55223
  | readCA_55245
  | readCA_55263
  | readCA_5702
  | readCA_60132
  | readCA_60152
  | readCA_60162
  | readCA_60365
  | readCA_60473
  | readCA_60708
  | readCA_61001
  | readCA_7302
  | readCA_7731
  | readCA_8406
  | readCA_8602
  | readCA_8609
  | readCA_9023
  | readCA_9173_6
  | readCA_9355
  | readCA_17002
  | readCA_17028
  | readCA_23030
  | readCA_23052
  | readCA_30401
  | readCA_38614
  | readCA_38617
  | readCA_40128
  | readCA_40131
  | readCA_6002
  | readCA_6017
  | readCA_6487_1
  | readCA_6514_1
  | readCA_6832_5
  | readCA_6902_3
  | readCA_6905
  | readCA_6931
  | readCA_6932
  | readCA_6934
  | readCA_6935
  | readCA_6936
  | readCA_6937
  | readCA_7058
  | readCA_7082
  | readCA_7095
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .readCA_19177 => "19177"
  | .readCA_19181 => "19181"
  | .readUS_6685 => "US:6685"
  | .readUS_6686 => "US:6686"
  | .readUS_6690 => "US:6690"
  | .readUS_6692 => "US:6692"
  | .readUS_6720B => "US:6720B"
  | .readCA_11202 => "11202"
  | .readCA_11205 => "11205"
  | .readCA_11523 => "11523"
  | .readCA_11574_5 => "11574.5"
  | .readCA_13616 => "13616"
  | .readCA_16701 => "16701"
  | .readCA_2927_6 => "2927.6"
  | .readCA_30002 => "30002"
  | .readCA_30013 => "30013"
  | .readCA_30214 => "30214"
  | .readCA_32006 => "32006"
  | .readCA_32415 => "32415"
  | .readCA_32556 => "32556"
  | .readCA_38604 => "38604"
  | .readCA_38804 => "38804"
  | .readCA_40002 => "40002"
  | .readCA_40114 => "40114"
  | .readCA_40177_3 => "40177.3"
  | .readCA_40177_4 => "40177.4"
  | .readCA_40188 => "40188"
  | .readCA_41002 => "41002"
  | .readCA_41005 => "41005"
  | .readCA_41103 => "41103"
  | .readCA_41143_8 => "41143.8"
  | .readCA_43004 => "43004"
  | .readCA_43009 => "43009"
  | .readCA_43054 => "43054"
  | .readCA_43056 => "43056"
  | .readCA_43057 => "43057"
  | .readCA_43453 => "43453"
  | .readCA_43475 => "43475"
  | .readCA_43604 => "43604"
  | .readCA_43607 => "43607"
  | .readCA_45004 => "45004"
  | .readCA_45008 => "45008"
  | .readCA_45653 => "45653"
  | .readCA_45705 => "45705"
  | .readCA_45953 => "45953"
  | .readCA_46004 => "46004"
  | .readCA_46453 => "46453"
  | .readCA_46504 => "46504"
  | .readCA_46525 => "46525"
  | .readCA_46703 => "46703"
  | .readCA_46706 => "46706"
  | .readCA_50104 => "50104"
  | .readCA_5302 => "5302"
  | .readCA_55223 => "55223"
  | .readCA_55245 => "55245"
  | .readCA_55263 => "55263"
  | .readCA_5702 => "5702"
  | .readCA_60132 => "60132"
  | .readCA_60152 => "60152"
  | .readCA_60162 => "60162"
  | .readCA_60365 => "60365"
  | .readCA_60473 => "60473"
  | .readCA_60708 => "60708"
  | .readCA_61001 => "61001"
  | .readCA_7302 => "7302"
  | .readCA_7731 => "7731"
  | .readCA_8406 => "8406"
  | .readCA_8602 => "8602"
  | .readCA_8609 => "8609"
  | .readCA_9023 => "9023"
  | .readCA_9173_6 => "9173.6"
  | .readCA_9355 => "9355"
  | .readCA_17002 => "17002"
  | .readCA_17028 => "17028"
  | .readCA_23030 => "23030"
  | .readCA_23052 => "23052"
  | .readCA_30401 => "30401"
  | .readCA_38614 => "38614"
  | .readCA_38617 => "38617"
  | .readCA_40128 => "40128"
  | .readCA_40131 => "40131"
  | .readCA_6002 => "6002"
  | .readCA_6017 => "6017"
  | .readCA_6487_1 => "6487.1"
  | .readCA_6514_1 => "6514.1"
  | .readCA_6832_5 => "6832.5"
  | .readCA_6902_3 => "6902.3"
  | .readCA_6905 => "6905"
  | .readCA_6931 => "6931"
  | .readCA_6932 => "6932"
  | .readCA_6934 => "6934"
  | .readCA_6935 => "6935"
  | .readCA_6936 => "6936"
  | .readCA_6937 => "6937"
  | .readCA_7058 => "7058"
  | .readCA_7082 => "7082"
  | .readCA_7095 => "7095"

def Code.words : Code → List String
  -- CA:19177@RTC19177.200569147.5
  | .readCA_19177 =>
    ["A penalty shall be imposed for promoting abusive tax shelters and shall be determined in accordance with the provisions of Section 6700 of the Internal Revenue Code, except as otherwise provided."]
  -- CA:19181@RTC19181.19933126
  | .readCA_19181 =>
    ["A penalty shall be imposed for failing to meet the requirements of Section 18649, relating to original issue discount reporting requirements with respect to any person subject to tax under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001). The penalty shall be determined in accordance with Section 6706 of the Internal Revenue Code."]
  -- US:6685
  | .readUS_6685 =>
    ["In addition to the penalty imposed by section 7207 (relating to fraudulent returns, statements, or other documents), any person who is required to comply with the requirements of subsection (d) of section 6104 and who fails to so comply with respect to any return or application, if such failure is willful, shall pay a penalty of $5,000 with respect to each such return or application."]
  -- US:6686
  | .readUS_6686 =>
    ["In addition to the penalty imposed by section 7203 (relating to willful failure to file return, supply information, or pay tax) any person required to supply information or to file a return under section 6011(c) who fails to supply such information or file such return at the time prescribed by the Secretary, or who files a return which does not show the information required, shall pay a penalty of $100 for each failure to supply information (but the total amount imposed on the delinquent person for all such failures during any calendar year shall not exceed $25,000) or a penalty of $1,000 for each failure to file a return, unless it is shown that such failure is due to reasonable cause."]
  -- US:6690
  | .readUS_6690 =>
    ["Any person required under section 6057(e) to furnish a statement to a participant who willfully furnishes a false or fraudulent statement, or who willfully fails to furnish a statement in the manner, at the time, and showing the information required under section 6057(e), or regulations prescribed thereunder, shall for each such act, or for each such failure, be subject to a penalty under this subchapter of $50, which shall be assessed and collected in the same manner as the tax on employers imposed by section 3111."]
  -- US:6692
  | .readUS_6692 =>
    ["The plan administrator (as defined in section 414(g)) of each defined benefit plan to which section 412 applies who fails to file the report required by section 6059 at the time and in the manner required by section 6059, shall pay a penalty of $1,000 for each such failure unless it is shown that such failure is due to reasonable cause."]
  -- US:6720B
  | .readUS_6720B =>
    ["In addition to any criminal penalty provided by law, any person who identifies applicable property (as defined in section 170(e)(7)(C)) as having a use which is related to a purpose or function constituting the basis for the donee’s exemption under section 501 and who knows that such property is not intended for such a use shall pay a penalty of $10,000."]
  -- CA:11202@RTC11202.194141
  | .readCA_11202 =>
    ["Except where the context otherwise requires, the definitions given in this chapter govern the construction of this part."]
  -- CA:11205@RTC11205.194141
  | .readCA_11205 =>
    ["“In this State” or “in the State” means within the exterior limits of the State of California and includes all territory within these limits owned by or ceded to the United States of America."]
  -- CA:11523@RTC11523.198749820
  | .readCA_11523 =>
    ["The certificate may be issued after the payment of all amounts due under this part, according to the records of the board as of the date of the certificate, or after the payment of the amounts is secured to the satisfaction of the board."]
  -- CA:11574.5@RTC11574.5.1957808
  | .readCA_11574_5 =>
    ["Failure to bring suit or action within the time specified in this article constitutes a waiver of all demands against the State on account of any alleged overpayments."]
  -- CA:13616@RTC13616.1996872150
  | .readCA_13616 =>
    ["The Controller may pay or advance to the sheriff or marshal, the same fees, commissions, and expenses for his or her services as are provided by law for similar services pursuant to a writ of execution. The Controller, and not the court, shall approve the fees for publication in a newspaper."]
  -- CA:16701@RTC16701.19771079
  | .readCA_16701 =>
    ["Except where the context otherwise requires, the definitions given in this chapter govern the construction of this part."]
  -- CA:2927.6@RTC2927.6.1979242
  | .readCA_2927_6 =>
    ["Notwithstanding any other provision of law, in the case of a deficiency in the payment of taxes due and payable pursuant to this chapter, the tax collector, with the approval of the board of supervisors, may accept such partial payment from the taxpayer. Such partial payments are to be applied first to all penalties, interest and costs with the balance being applied to the taxes due. The difference between the amount paid by the taxpayer and the amount due shall be treated as a delinquent tax in the same manner as any other delinquent tax."]
  -- CA:30002@RTC30002.19591040
  | .readCA_30002 =>
    ["Except where the context otherwise requires, the definitions given in this chapter govern the construction of this part."]
  -- CA:30013@RTC30013.19591040
  | .readCA_30013 =>
    ["“In this State” or “in the State” means within the exterior limits of the State of California and includes all territory within these limits owned by or ceded to the United States of America."]
  -- CA:30214@RTC30214.200389010
  | .readCA_30214 =>
    ["The foregoing remedies of the state are cumulative."]
  -- CA:32006@RTC32006.19551842
  | .readCA_32006 =>
    ["The provisions of this part insofar as they are substantially the same as existing provisions of law relating to the same subject matter shall be construed as restatements and continuations and not as new enactments."]
  -- CA:32415@RTC32415.19551842
  | .readCA_32415 =>
    ["Failure to bring suit or action within the time specified in this article constitutes a waiver of all demands against the State on account of any alleged overpayments."]
  -- CA:32556@RTC32556.1986136136
  | .readCA_32556 =>
    ["Any prosecution for violation of any of the penal provisions of this part shall be instituted within three years after the commission of the offense, or within two years after the violation is discovered, whichever is later."]
  -- CA:38604@RTC38604.1976176
  | .readCA_38604 =>
    ["Failure to file a claim within the time prescribed in this article constitutes a waiver of any demand against the state on account of overpayment."]
  -- CA:38804@RTC38804.1976176
  | .readCA_38804 =>
    ["Any prosecution for violation of any of the penal provisions of this part shall be instituted within three years after the commission of the offense."]
  -- CA:40002@RTC40002.1974991
  | .readCA_40002 =>
    ["Except where the context otherwise requires, the definitions given in this chapter govern the construction of this part."]
  -- CA:40114@RTC40114.1974991
  | .readCA_40114 =>
    ["Failure to file a claim within the time prescribed in this article constitutes a waiver of any demand against the state on account of overpayment."]
  -- CA:40177.3@RTC40177.3.201410524
  | .readCA_40177_3 =>
    ["Nothing in the article limits the board’s authority to examine the records, meters, and equipment of an electric utility under Section 40174."]
  -- CA:40177.4@RTC40177.4.201410525
  | .readCA_40177_4 =>
    ["Upon completion of the managed audit and verification by the board, interest on any unpaid liability shall be computed at one-half the rate that would otherwise be imposed for liabilities covered by the audit period. Payment of the liabilities and interest shall be made within the time period specified by the board. If the requirements for the managed audit are not satisfied, the board may proceed to examine the records of the electric utility in a manner to be determined by the board under law."]
  -- CA:40188@RTC40188.1986136137
  | .readCA_40188 =>
    ["Any prosecution for violation of any of the penal provisions of this part shall be instituted within three years after commission of the offense or within two years after the violation is discovered, whichever is later."]
  -- CA:41002@RTC41002.1976443
  | .readCA_41002 =>
    ["Except where the context otherwise requires, the definitions given in this chapter govern the construction of this part."]
  -- CA:41005@RTC41005.1974443
  | .readCA_41005 =>
    ["“In this state” means within the exterior limits of the State of California and includes all territory within those limits owned by or ceded to the United States of America."]
  -- CA:41103@RTC41103.1976443
  | .readCA_41103 =>
    ["Failure to file a claim within the time prescribed in this article constitutes a waiver of any demand against the state on account of overpayment."]
  -- CA:41143.8@RTC41143.8.1986136138
  | .readCA_41143_8 =>
    ["Any prosecution for violation of any of the penal provisions of this part shall be instituted within three years after commission of the offense or within two years after the violation is discovered, whichever is later."]
  -- CA:43004@RTC43004.19817563
  | .readCA_43004 =>
    ["The provisions of this part insofar as they are substantially the same as existing provisions of law relating to the same subject matter shall be construed as restatements and continuations and not as new enactments."]
  -- CA:43009@RTC43009.19817563
  | .readCA_43009 =>
    ["“In this state” means within the exterior limits of the State of California and includes all territory within those limits owned by or ceded to the United States of America."]
  -- CA:43054@RTC43054.20217389
  | .readCA_43054 =>
    ["The fees imposed pursuant to Section 25205.6 of the Health and Safety Code shall be administered and collected by the California Department of Tax and Fee Administration in accordance with this part."]
  -- CA:43056@RTC43056.19967203
  | .readCA_43056 =>
    ["The fee imposed pursuant to Section 105190 of the Health and Safety Code shall be administered and collected by the board in accordance with this part."]
  -- CA:43057@RTC43057.19961023417
  | .readCA_43057 =>
    ["The fee imposed pursuant to Section 105310 of the Health and Safety Code shall be administered and collected by the board in accordance with this part."]
  -- CA:43453@RTC43453.19817563
  | .readCA_43453 =>
    ["Failure to file a claim within the time prescribed in this article constitutes a waiver of all demands against the state on account of the overpayment."]
  -- CA:43475@RTC43475.19817563
  | .readCA_43475 =>
    ["Failure to bring suit or action within the time specified in this article constitutes a waiver of all demands against the state on account of any alleged overpayments."]
  -- CA:43604@RTC43604.19817563
  | .readCA_43604 =>
    ["Any person who willfully evades or attempts in any manner to evade or defeat the payment of the tax imposed by this part is guilty of a felony."]
  -- CA:43607@RTC43607.19817563
  | .readCA_43607 =>
    ["Any prosecution for violation of any of the penal provisions of this part shall be instituted within three years after the commission of the offense."]
  -- CA:45004@RTC45004.198713196
  | .readCA_45004 =>
    ["The provisions of this part, insofar as they are substantially the same as existing provisions of law relating to the same subject matter, shall be construed as restatements and continuations and not as new enactments."]
  -- CA:45008@RTC45008.198713196
  | .readCA_45008 =>
    ["“In this state” means within the exterior limits of the State of California and includes all territory within those limits owned by or ceded to the United States of America."]
  -- CA:45653@RTC45653.198713196
  | .readCA_45653 =>
    ["Failure to file a claim within the time prescribed in this article constitutes a waiver of all demands against the state on account of the overpayment."]
  -- CA:45705@RTC45705.198713196
  | .readCA_45705 =>
    ["Failure to bring suit or action within the time specified in this article constitutes a waiver of all demands against the state on account of any alleged overpayments."]
  -- CA:45953@RTC45953.198713196
  | .readCA_45953 =>
    ["Any person who willfully evades or attempts in any manner to evade or defeat the payment of the fee imposed by this part is guilty of a felony."]
  -- CA:46004@RTC46004.19913006
  | .readCA_46004 =>
    ["The provisions of this part, insofar as they are substantially the same as existing provisions of law relating to the same subject matter, shall be construed as restatements and continuations and not as new enactments."]
  -- CA:46453@RTC46453.19913006
  | .readCA_46453 =>
    ["The certificate may be issued after the payment of all amounts due under this part, according to the records of the board as of the date of the certificate, or after the payment of the amounts is secured to the satisfaction of the board."]
  -- CA:46504@RTC46504.19913006
  | .readCA_46504 =>
    ["Failure to file a claim within the time prescribed in this article constitutes a waiver of all demands against the state on account of the overpayment."]
  -- CA:46525@RTC46525.19913006
  | .readCA_46525 =>
    ["Failure to bring suit or action within the time specified in this article constitutes a waiver of all demands against the state on account of any alleged overpayments."]
  -- CA:46703@RTC46703.19913006
  | .readCA_46703 =>
    ["Any person who willfully evades or attempts in any manner to evade or defeat the payment of the fee imposed by this part is guilty of a felony."]
  -- CA:46706@RTC46706.19913006
  | .readCA_46706 =>
    ["Any prosecution for violation of any of the penal provisions of this part shall be instituted within three years after the commission of the offense."]
  -- CA:50104@RTC50104.198914426
  | .readCA_50104 =>
    ["The provisions of this part, insofar as they are substantially the same as existing provisions of law relating to the same subject matter, shall be construed as restatements and continuations and not as new enactments."]
  -- CA:5302@RTC5302.19611703
  | .readCA_5302 =>
    ["Except where the context otherwise requires, the definitions given in this chapter govern the construction of this part."]
  -- CA:55223@RTC55223.19924071
  | .readCA_55223 =>
    ["Failure to file a claim within the time prescribed in this article constitutes a waiver of all demands against the state on account of the overpayment."]
  -- CA:55245@RTC55245.19924071
  | .readCA_55245 =>
    ["Failure to bring suit or action within the time specified in this article constitutes a waiver of all demands against the state on account of any alleged overpayments."]
  -- CA:55263@RTC55263.199860954
  | .readCA_55263 =>
    ["The Attorney General shall prosecute any action brought pursuant to subdivision (a) of Section 55263, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proof, trials, and appeals shall apply to the proceedings."]
  -- CA:5702@RTC5702.19711759
  | .readCA_5702 =>
    ["Except where the context otherwise requires, the definitions given in this chapter govern the construction of this part."]
  -- CA:60132@RTC60132.199491217
  | .readCA_60132 =>
    ["Applications shall be made on forms prescribed, prepared, and furnished by the board."]
  -- CA:60152@RTC60152.199491217
  | .readCA_60152 =>
    ["Applications shall be made on forms prescribed, prepared, and furnished by the board."]
  -- CA:60162@RTC60162.199491217
  | .readCA_60162 =>
    ["Applications shall be made on forms prescribed, prepared, and furnished by the board."]
  -- CA:60365@RTC60365.199491217
  | .readCA_60365 =>
    ["The foregoing remedies of the state are cumulative."]
  -- CA:60473@RTC60473.199491217
  | .readCA_60473 =>
    ["The certificate may be issued after the payment of all amounts due under this part, according to the records of the board as of the date of the certificate, or after the payment of the amounts is secured to the satisfaction of the board."]
  -- CA:60708@RTC60708.199491217
  | .readCA_60708 =>
    ["Any prosecution for violation of any of the penal provisions of this part shall be instituted within three years after the commission of the offense, or within two years after the violation is discovered, whichever is later."]
  -- CA:61001@RTC61001.2020387
  | .readCA_61001 =>
    ["For the purposes of this part, except as otherwise provided, the determination of whether an individual is an employee shall be governed by Article 1.5 (commencing with Section 2775) of Chapter 2 of Division 3 of the Labor Code."]
  -- CA:7302@RTC7302.200010532
  | .readCA_7302 =>
    ["Except where the context otherwise requires, the definitions given in this chapter govern the construction of this part."]
  -- CA:7731@RTC7731.2000105312
  | .readCA_7731 =>
    ["The foregoing remedies of the state are cumulative."]
  -- CA:8406@RTC8406.2000105348
  | .readCA_8406 =>
    ["Any prosecution for violation of any of the penal provisions of this part shall be instituted within three years after the commission of the offense, or within two years after the violation is discovered, whichever is later."]
  -- CA:8602@RTC8602.194138
  | .readCA_8602 =>
    ["Except where the context otherwise requires, the definitions given in this chapter govern the construction of this part."]
  -- CA:8609@RTC8609.194138
  | .readCA_8609 =>
    ["“In this State” or “in the State” means within the exterior limits of the State of California and includes all territory within these limits owned by or ceded to the United States of America."]
  -- CA:9023@RTC9023.1986136121
  | .readCA_9023 =>
    ["The certificate may be issued after the payment of all amounts due under this part, according to the records of the board as of the date of the certificate, or after the payment of the amounts is secured to the satisfaction of the board."]
  -- CA:9173.6@RTC9173.6.19572129
  | .readCA_9173_6 =>
    ["Failure to bring suit or action within the time specified in this article constitutes a waiver of all demands against the State on account of any alleged overpayments."]
  -- CA:9355@RTC9355.1986136122
  | .readCA_9355 =>
    ["Any prosecution for violation of any of the penal provisions of this part shall be instituted within three years after the commission of the offense, or within two years after the violation is discovered, whichever is later."]
  -- CA:17002@RTC17002.1955939
  | .readCA_17002 =>
    ["Except where the context otherwise requires, the definitions given in this chapter govern the construction of this part."]
  -- CA:17028@RTC17028.1955939
  | .readCA_17028 =>
    ["The provisions of this code insofar as they are substantially the same as existing statutory provisions relating to the same subject matter shall be construed as restatements and continuations thereof, and not as new enactments."]
  -- CA:23030@RTC23030.1949557
  | .readCA_23030 =>
    ["Except where the context otherwise requires, the definitions given in this chapter govern the construction of this part."]
  -- CA:23052@RTC23052.1955938
  | .readCA_23052 =>
    ["The provisions of this code insofar as they are substantially the same as existing statutory provisions relating to the same subject matter shall be construed as restatements and continuations thereof, and not as new enactments."]
  -- CA:30401@RTC30401.19591040
  | .readCA_30401 =>
    ["No injunction or writ of mandate or other legal or equitable process shall issue in any suit, action, or proceeding in any court against this State or against any officer of the State to prevent or enjoin the collection under this part of any tax or any amount of tax required to be collected."]
  -- CA:38614@RTC38614.1976176
  | .readCA_38614 =>
    ["If the board fails to mail notice of action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the board of its action on the claim, consider the claim disallowed and bring an action against the board on the grounds set forth in the claim for the recovery of the whole or any part of the amount claimed as an overpayment."]
  -- CA:38617@RTC38617.1976176
  | .readCA_38617 =>
    ["A judgment shall not be rendered in favor of the plaintiff in any action brought against the board to recover any amount paid when the action is brought by or in the name of an assignee of the person paying the amount or by any person other than the person who paid the amount."]
  -- CA:40128@RTC40128.1974991
  | .readCA_40128 =>
    ["If the board fails to mail notice of action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the board of its action on the claim, consider the claim disallowed and bring an action against the board on the grounds set forth in the claim for the recovery of the whole or any part of the amount claimed as an overpayment."]
  -- CA:40131@RTC40131.1974991
  | .readCA_40131 =>
    ["A judgment shall not be rendered in favor of the plaintiff in any action brought against the board to recover any amount paid when the action is brought by or in the name of an assignee of the person paying the amount or by any person other than the person who paid the amount."]
  -- CA:6002@RTC6002.194136
  | .readCA_6002 =>
    ["Except where the context otherwise requires, the definitions given in this chapter govern the construction of this part."]
  -- CA:6017@RTC6017.194136
  | .readCA_6017 =>
    ["“In this State” or “in the State” means within the exterior limits of the State of California and includes all territory within these limits owned by or ceded to the United States of America."]
  -- CA:6487.1@RTC6487.1.20244996
  | .readCA_6487_1 =>
    ["In the case of a deficiency arising under this part during the lifetime of a decedent, a notice of deficiency determination shall be served within four months after written request therefor, in the form required by the department, by the fiduciary of the estate or trust or by any other person liable for the tax or any portion thereof."]
  -- CA:6514.1@RTC6514.1.198414907
  | .readCA_6514_1 =>
    ["Any purchaser of a vehicle, vessel, or aircraft who registers it outside the State of California for the purpose of evading the payment of taxes due under this part shall be liable for a penalty of 50 percent of any tax determined to be due on the sales price of the vehicle, vessel, or aircraft."]
  -- CA:6832.5@RTC6832.5.19999291.5
  | .readCA_6832_5 =>
    ["On or before July 1, 2000, the board shall provide each taxpayer who has an installment payment agreement in effect under Section 6832 with an annual statement setting forth the initial balance at the beginning of the year, the payments made during the year, and the remaining balance as of the end of the year."]
  -- CA:6902.3@RTC6902.3.2006538617
  | .readCA_6902_3 =>
    ["Notwithstanding Section 6902, a refund of an overpayment of any tax, penalty, or interest collected by the board by means of levy, through the use of liens, or by other enforcement procedures, shall be approved if a claim for refund is filed within three years of the date of overpayment."]
  -- CA:6905@RTC6905.194136
  | .readCA_6905 =>
    ["Failure to file a claim within the time prescribed in this article constitutes a waiver of any demand against the State on account of overpayment."]
  -- CA:6931@RTC6931.194136
  | .readCA_6931 =>
    ["No injunction or writ of mandate or other legal or equitable process shall issue in any suit, action, or proceeding in any court against this State or against any officer of the State to prevent or enjoin the collection under this part of any tax or any amount of tax required to be collected."]
  -- CA:6932@RTC6932.1984144191
  | .readCA_6932 =>
    ["No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally determined or collected unless a claim for refund or credit has been duly filed pursuant to Article 1 (commencing with Section 6901)."]
  -- CA:6934@RTC6934.194136
  | .readCA_6934 =>
    ["If the board fails to mail notice of action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the board of its action on the claim, consider the claim disallowed and bring an action against the board on the grounds set forth in the claim for the recovery of the whole or any part of the amount claimed as an overpayment."]
  -- CA:6935@RTC6935.1945926
  | .readCA_6935 =>
    ["If judgment is rendered for the plaintiff, the amount of the judgment shall first be credited on any sales or use tax or amount of use tax due and payable from the plaintiff. The balance of the judgment shall be refunded to the plaintiff."]
  -- CA:6936@RTC6936.19912367.6
  | .readCA_6936 =>
    ["In any judgment, interest shall be allowed at the modified adjusted rate per annum established for overpayments pursuant to Section 6591.5 upon the amount found to have been illegally collected from the date of payment of the amount to the date of allowance of credit on account of the judgment or to a date preceding the date of the refund warrant by not more than 30 days, the date to be determined by the board."]
  -- CA:6937@RTC6937.194136
  | .readCA_6937 =>
    ["A judgment shall not be rendered in favor of the plaintiff in any action brought against the board to recover any amount paid when the action is brought by or in the name of an assignee of the person paying the amount or by any person other than the person who paid the amount."]
  -- CA:7058@RTC7058.1974610
  | .readCA_7058 =>
    ["A certificate by the board or an employee of the board stating that a notice required by this part was given by mailing or personal service shall be prima facie evidence in any administrative or judicial proceeding of the fact and regularity of the mailing or personal service in accordance with any requirement of this part for the giving of a notice. Unless otherwise specifically required, any notice provided by this part to be mailed or served may be given either by mailing or by personal service in the manner provided for giving notice of a deficiency determination."]
  -- CA:7082@RTC7082.198815741
  | .readCA_7082 =>
    ["The board shall administer this article. Unless the context indicates otherwise, the provisions of this article shall apply to this part."]
  -- CA:7095@RTC7095.198815741
  | .readCA_7095 =>
    ["Exemptions from levy under Chapter 4 (commencing with Section 703.010) of Title 9 of the Code of Civil Procedure shall be adjusted for purposes of enforcing the collection of debts under this part to reflect changes in the California Consumer Price Index whenever the change is more than 5 percent higher than any previous adjustment."]
end TaxLaw.SectionDecisionsEnactPreparersLaw
