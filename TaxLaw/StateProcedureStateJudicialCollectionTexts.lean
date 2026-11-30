import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.StateProcedureStateJudicialCollectionLaw
open Lean

inductive Code where
  | ca11471
  | ca19371
  | ca19375
  | ca30301
  | ca32351
  | ca38511
  | ca40141
  | ca41115
  | ca43401
  | ca45401
  | ca46411
  | ca50121
  | ca55121
  | ca60421
  | ca6711
  | ca7861
  | ca7862
  | ca7863
  | ca8971
  | ca11472
  | ca38512
  | ca38622
  | ca38623
  | ca40142
  | ca41116
  | ca6712
  | ca6962
  | ca6963
  | ca19372
  | ca19412
  | ca19413
  | ca11473
  | ca11474
  | ca19373
  | ca19374
  | ca30302
  | ca30303
  | ca38513
  | ca38514
  | ca40143
  | ca40144
  | ca41117
  | ca41118
  | ca60422
  | ca60423
  | ca6713
  | ca6714
  | ca7864
  | ca7865
  | ca8972
  | ca8973
  | ca32352
  | ca43402
  | ca45402
  | ca46412
  | ca50122
  | ca55122
  | ca6715
  | ca11531
  | ca19251
  | ca30351
  | ca32385
  | ca38572
  | ca43445
  | ca45606
  | ca46461
  | ca50137
  | ca55206
  | ca60491
  | ca6827
  | ca7982
  | ca9031
  | ca11532
  | ca19252
  | ca30352
  | ca38573
  | ca6828
  | ca11651
  | ca30451
  | ca32451
  | ca38701
  | ca40171
  | ca41128
  | ca43501
  | ca45851
  | ca46601
  | ca55301
  | ca60601
  | ca7051
  | ca8251
  | ca9251
  | ca30452
  | ca32454
  | ca38702
  | ca43503
  | ca45853
  | ca46604
  | ca50154
  | ca55303
  | ca7052
  | ca9252
  | ca19376
  | ca19377
  | ca19377x5
  | ca19291
  | ca38575
  | ca6830
  | ca6835
  | ca6850
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .ca11471 => "11471"
  | .ca19371 => "19371"
  | .ca19375 => "19375"
  | .ca30301 => "30301"
  | .ca32351 => "32351"
  | .ca38511 => "38511"
  | .ca40141 => "40141"
  | .ca41115 => "41115"
  | .ca43401 => "43401"
  | .ca45401 => "45401"
  | .ca46411 => "46411"
  | .ca50121 => "50121"
  | .ca55121 => "55121"
  | .ca60421 => "60421"
  | .ca6711 => "6711"
  | .ca7861 => "7861"
  | .ca7862 => "7862"
  | .ca7863 => "7863"
  | .ca8971 => "8971"
  | .ca11472 => "11472"
  | .ca38512 => "38512"
  | .ca38622 => "38622"
  | .ca38623 => "38623"
  | .ca40142 => "40142"
  | .ca41116 => "41116"
  | .ca6712 => "6712"
  | .ca6962 => "6962"
  | .ca6963 => "6963"
  | .ca19372 => "19372"
  | .ca19412 => "19412"
  | .ca19413 => "19413"
  | .ca11473 => "11473"
  | .ca11474 => "11474"
  | .ca19373 => "19373"
  | .ca19374 => "19374"
  | .ca30302 => "30302"
  | .ca30303 => "30303"
  | .ca38513 => "38513"
  | .ca38514 => "38514"
  | .ca40143 => "40143"
  | .ca40144 => "40144"
  | .ca41117 => "41117"
  | .ca41118 => "41118"
  | .ca60422 => "60422"
  | .ca60423 => "60423"
  | .ca6713 => "6713"
  | .ca6714 => "6714"
  | .ca7864 => "7864"
  | .ca7865 => "7865"
  | .ca8972 => "8972"
  | .ca8973 => "8973"
  | .ca32352 => "32352"
  | .ca43402 => "43402"
  | .ca45402 => "45402"
  | .ca46412 => "46412"
  | .ca50122 => "50122"
  | .ca55122 => "55122"
  | .ca6715 => "6715"
  | .ca11531 => "11531"
  | .ca19251 => "19251"
  | .ca30351 => "30351"
  | .ca32385 => "32385"
  | .ca38572 => "38572"
  | .ca43445 => "43445"
  | .ca45606 => "45606"
  | .ca46461 => "46461"
  | .ca50137 => "50137"
  | .ca55206 => "55206"
  | .ca60491 => "60491"
  | .ca6827 => "6827"
  | .ca7982 => "7982"
  | .ca9031 => "9031"
  | .ca11532 => "11532"
  | .ca19252 => "19252"
  | .ca30352 => "30352"
  | .ca38573 => "38573"
  | .ca6828 => "6828"
  | .ca11651 => "11651"
  | .ca30451 => "30451"
  | .ca32451 => "32451"
  | .ca38701 => "38701"
  | .ca40171 => "40171"
  | .ca41128 => "41128"
  | .ca43501 => "43501"
  | .ca45851 => "45851"
  | .ca46601 => "46601"
  | .ca55301 => "55301"
  | .ca60601 => "60601"
  | .ca7051 => "7051"
  | .ca8251 => "8251"
  | .ca9251 => "9251"
  | .ca30452 => "30452"
  | .ca32454 => "32454"
  | .ca38702 => "38702"
  | .ca43503 => "43503"
  | .ca45853 => "45853"
  | .ca46604 => "46604"
  | .ca50154 => "50154"
  | .ca55303 => "55303"
  | .ca7052 => "7052"
  | .ca9252 => "9252"
  | .ca19376 => "19376"
  | .ca19377 => "19377"
  | .ca19377x5 => "19377.5"
  | .ca19291 => "19291"
  | .ca38575 => "38575"
  | .ca6830 => "6830"
  | .ca6835 => "6835"
  | .ca6850 => "6850"

def Code.words : Code → List String
  -- CA:11471@RTC11471.19986957
  | .ca11471 =>
    ["At any time within four years after any tax or any amount of tax required to be collected becomes due and payable and at any time within four years after the delinquency of any tax or any amount of tax required to be collected, or within the period during which a lien is in force as the result of the recording or filing of a notice of state tax lien under Section 7171 of the Government Code, the board may bring an action in the courts of this state, of any other state, or of the United States in the name of the people of the State of California to collect the amount delinquent together with penalties and interest."]
  -- CA:19371@RTC19371.19933126
  | .ca19371 =>
    ["(a) At any time within 10 years after the determination of liability for any tax, penalties, and interest, or within the period during which a lien is in force as the result of the recording of an abstract under Section 19203 or of the recording or filing of a notice of state tax lien under Section 7171 of the Government Code, the Franchise Tax Board may bring an action in the courts of this state, of any other state, or of the United States in the name of the people of the State of California to recover the amount of any taxes, penalties, and interest due and unpaid under Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part.",
    "(b) The amendments made by Sections 41 and 108 of Chapter 117 of the Statutes of 1991 shall apply to any of the following:",
    "(1) Taxes assessed under Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part after July 16, 1991.",
    "(2) Taxes assessed on or before July 16, 1991, under Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part, if the period specified in subdivision (a), determined without regard to those amendments, has not expired on July 16, 1991."]
  -- CA:19375@RTC19375.19933126
  | .ca19375 =>
    ["The Franchise Tax Board may bring an appropriate action, whether in the form of a common law action of debt or indebitatus assumpsit or a code or other action, in any court of competent jurisdiction in the United States or in a foreign country, in the name of the people of the State of California, to recover the amount of any tax, penalties, and interest due. The Attorney General or the counsel for the Franchise Tax Board shall prosecute the action."]
  -- CA:30301@RTC30301.198060051
  | .ca30301 =>
    ["At any time within three years after any amount of tax becomes due and payable, and at any time within 10 years after the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, the board may transmit notice of the delinquency to the Attorney General, who shall at once proceed by appropriate legal action to collect all sums due the state."]
  -- CA:32351@RTC32351.19551842
  | .ca32351 =>
    ["The board may bring such legal actions as are necessary to collect any deficiency in the tax required to be paid, and, upon the board’s request, the Attorney General shall bring the actions."]
  -- CA:38511@RTC38511.198060062.2
  | .ca38511 =>
    ["At any time within three years after any tax or any amount of tax required to be collected becomes due and payable and at any time within three years after the delinquency of any tax or any amount of tax required to be collected, or within the period during which a lien is in force as the result of the recording of an abstract under Section 38523 or the recording or filing of a notice of state tax lien under Section 7171 of the Government Code, the board may bring an action in the courts of this state, of any other state, or of the United States in the name of the people of the State of California to collect the amount delinquent together with penalties and interest."]
  -- CA:40141@RTC40141.1974991
  | .ca40141 =>
    ["At any time within 10 years after any surcharge or any amount of surcharge required to be collected becomes due and payable, and at any time after any amount determined under Articles 3 (commencing with Section 40071), 4 (commencing with Section 40081), and 5 (commencing with Section 40091) of Chapter 4 of this part becomes due and payable, the board may bring an action in the courts of this state, of any other state, or of the United States in the name of the people of California to collect the amount delinquent together with penalties."]
  -- CA:41115@RTC41115.2021432113
  | .ca41115 =>
    ["At any time within 10 years after any surcharge or any amount of surcharge required to be collected becomes due and payable, and at any time after any amount determined under Article 3 (commencing with Section 41070), Article 4 (commencing with Section 41080) or Article 5 (commencing with Section 41085) of Chapter 4 of this part becomes due and payable, the department may bring an action in the courts of this state, of any other state, or of the United States in the name of the people of California to collect the amount delinquent together with penalties."]
  -- CA:43401@RTC43401.19817563
  | .ca43401 =>
    ["The board may bring such legal actions as are necessary to collect any deficiency in the tax required to be paid, and, upon the board’s request, the Attorney General shall bring the actions."]
  -- CA:45401@RTC45401.198713196
  | .ca45401 =>
    ["The board may bring any legal action necessary to collect any deficiency in the fee required to be paid, and, upon the board’s request, the Attorney General shall bring the action."]
  -- CA:46411@RTC46411.19913006
  | .ca46411 =>
    ["The board may bring any legal actions as are necessary to collect any deficiency in the fee required to be paid, and, upon the board’s request, the Attorney General shall bring the actions."]
  -- CA:50121@RTC50121.198914426
  | .ca50121 =>
    ["The board may bring any legal action necessary to collect any deficiency in the fee required to be paid, and, upon the board’s request, the Attorney General shall bring the action."]
  -- CA:55121@RTC55121.19924071
  | .ca55121 =>
    ["The board may bring any legal action that is necessary to collect any deficiency in the fee required to be paid, and upon the board’s request, the Attorney General shall bring the action."]
  -- CA:60421@RTC60421.199491217
  | .ca60421 =>
    ["At any time within three years after any tax or any amount of tax required to be collected becomes due and payable and at any time within three years after the delinquency of any tax or any amount of tax required to be collected, or within the period during which a lien is in force as the result of the filing of a notice of state tax lien under Section 7171 of the Government Code, the board may bring an action in the courts of this state, of any other state, or of the United States in the name of the state to collect the amount delinquent together with penalties and interest."]
  -- CA:6711@RTC6711.198060015
  | .ca6711 =>
    ["At any time within three years after any tax or any amount of tax required to be collected becomes due and payable and at any time within three years after the delinquency of any tax or any amount of tax required to be collected, or within the period during which a lien is in force as the result of the recording of an abstract under Section 6738 or the recording or filing of a notice of state tax lien under Section 7171 of the Government Code, the board may bring an action in the courts of this state, of any other state, or of the United States in the name of the people of the State of California to collect the amount delinquent together with penalties and interest."]
  -- CA:7861@RTC7861.2000105315
  | .ca7861 =>
    ["The Controller may request the Attorney General to bring suit for the recovery of any unpaid tax, interest, penalties, and costs."]
  -- CA:7862@RTC7862.1959508
  | .ca7862 =>
    ["The Attorney General shall bring suit for any amount due and costs on the written request of the Controller and in the name of the people of the State of California in a court of competent jurisdiction in the County of Sacramento."]
  -- CA:7863@RTC7863.2000105316
  | .ca7863 =>
    ["Payment of an amount to the board for and on account of the tax and the acceptance thereof does not bar an action by the state to recover any additional amount which is actually due."]
  -- CA:8971@RTC8971.198194711
  | .ca8971 =>
    ["At any time within three years after any tax or any amount of tax required to be collected becomes due and payable and at any time within three years after the delinquency of any tax or any amount of tax required to be collected, or within the period during which a lien is in force as the result of the filing of a notice of state tax lien under Section 7171 of the Government Code, the board may bring an action in the courts of this state, of any other state, or of the United States in the name of the state to collect the amount delinquent together with penalties and interest."]
  -- CA:11472@RTC11472.19986958
  | .ca11472 =>
    ["The Attorney General shall prosecute the action, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proofs, trials, and appeals are applicable to the proceedings."]
  -- CA:38512@RTC38512.1976176
  | .ca38512 =>
    ["The Attorney General shall prosecute the action, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proofs, trials, and appeals are applicable to the proceedings."]
  -- CA:38622@RTC38622.1976176
  | .ca38622 =>
    ["The action shall be tried in the County of Sacramento unless the court with the consent of the Attorney General orders a change of place of trial."]
  -- CA:38623@RTC38623.1976176
  | .ca38623 =>
    ["The Attorney General shall prosecute the action, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proofs, trials, and appeals are applicable to the proceedings."]
  -- CA:40142@RTC40142.1974991
  | .ca40142 =>
    ["The Attorney General shall prosecute the action, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proof, trials, and appeals are applicable to the proceedings."]
  -- CA:41116@RTC41116.1976443
  | .ca41116 =>
    ["The Attorney General shall prosecute the action, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proof, trials, and appeals are applicable to the proceedings."]
  -- CA:6712@RTC6712.194136
  | .ca6712 =>
    ["The Attorney General shall prosecute the action, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proofs, trials, and appeals are applicable to the proceedings."]
  -- CA:6962@RTC6962.194136
  | .ca6962 =>
    ["The action shall be tried in the County of Sacramento unless the court with the consent of the Attorney General orders a change of place of trial."]
  -- CA:6963@RTC6963.194136
  | .ca6963 =>
    ["The Attorney General shall prosecute the action, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proofs, trials, and appeals are applicable to the proceedings."]
  -- CA:19372@RTC19372.19933126
  | .ca19372 =>
    ["The Attorney General or the counsel for the Franchise Tax Board shall prosecute the action. The action shall be tried in the County of Sacramento unless the court with the consent of the prosecutor orders a change of place of trial."]
  -- CA:19412@RTC19412.19933126
  | .ca19412 =>
    ["The action shall be tried in the County of Sacramento unless the court with the consent of the prosecutor orders a change of place of trial."]
  -- CA:19413@RTC19413.19933126
  | .ca19413 =>
    ["The Attorney General or the counsel for the Franchise Tax Board shall prosecute the action, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proofs, trials, and appeals are applicable to the proceedings."]
  -- CA:11473@RTC11473.19986959
  | .ca11473 =>
    ["In the action a writ of attachment may be issued in the manner provided by Chapter 5 (commencing with Section 485.010) of Title 6.5 of Part 2 of the Code of Civil Procedure without the showing required by Section 485.010 of the Code of Civil Procedure."]
  -- CA:11474@RTC11474.199869510
  | .ca11474 =>
    ["In the action a certificate by the board showing the delinquency shall be prima facie evidence of the levy of the tax, of the delinquency of the amount of tax, interest, and penalties set forth in the certificate, and of compliance by the board with all provisions of this part in relation to the assessment of the property and computation and levy of the tax."]
  -- CA:19373@RTC19373.19933126
  | .ca19373 =>
    ["In the action a writ of attachment may be issued in the manner provided by Chapter 5 (commencing with Section 485.010) of Title 6.5 of Part 2 of the Code of Civil Procedure without the showing required by Section 485.010 of the Code of Civil Procedure."]
  -- CA:19374@RTC19374.19933126
  | .ca19374 =>
    ["In the action a certificate by the Franchise Tax Board showing the delinquency shall be prima facie evidence of the levy of the tax, penalties and interest of the delinquency, and of the compliance by the Franchise Tax Board and the board with all the provisions of Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), and this part in relation to the computation and levy of the tax."]
  -- CA:30302@RTC30302.19741516
  | .ca30302 =>
    ["In the action a writ of attachment may be issued in the manner provided by Chapter 5 (commencing with Section 485.010) of Title 6.5 of Part 2 of the Code of Civil Procedure without the showing required by Section 485.010 of the Code of Civil Procedure."]
  -- CA:30303@RTC30303.19591040
  | .ca30303 =>
    ["In the action a certificate by the board showing the delinquency shall be prima facie evidence of the determination of the tax or the amount of the tax, of the delinquency of the amount of tax, interest, and penalty set forth, and of compliance by the board with all provisions of this part in relation to the computation and determination of the tax."]
  -- CA:38513@RTC38513.1976176
  | .ca38513 =>
    ["In the action a writ of attachment may issue, and no bond or affidavit previous to the issuing of the attachment is required."]
  -- CA:38514@RTC38514.1976176
  | .ca38514 =>
    ["In the action a certificate by the board showing the delinquency shall be prima facie evidence of the determination of the tax or the amount of tax, of the delinquency of the amounts set forth, and of the compliance by the board with all the provisions of this part in relation to the computation and determination of the amounts."]
  -- CA:40143@RTC40143.1974991
  | .ca40143 =>
    ["In the action a writ of attachment may issue, and no bond or affidavit previous to the issuing of the attachment is required."]
  -- CA:40144@RTC40144.1974991
  | .ca40144 =>
    ["In the action a certificate by the board showing the delinquency shall be prima facie evidence of the determination of the surcharge or the amount of surcharge, of the delinquency of the amounts set forth, and of the compliance by the board with all the provisions of this part in relation to the computation and determination of the amounts."]
  -- CA:41117@RTC41117.1982517373
  | .ca41117 =>
    ["In the action a writ of attachment may issue, and no affidavit previous to the issuing of the attachment is required."]
  -- CA:41118@RTC41118.202274732
  | .ca41118 =>
    ["In the action, a certificate by the department showing the delinquency shall be prima facie evidence of the determination of the surcharges or the amount of surcharges, of the delinquency of the amounts set forth, and of the compliance by the department with all the provisions of this part in relation to the computation and determination of the amounts."]
  -- CA:60422@RTC60422.199491217
  | .ca60422 =>
    ["In the action a writ of attachment may be issued in the manner provided by Chapter 5 (commencing with Section 485.010) of Title 6.5 of Part 2 of the Code of Civil Procedure without the showing required by Section 485.010 of the Code of Civil Procedure."]
  -- CA:60423@RTC60423.199491217
  | .ca60423 =>
    ["In the action a certificate by the board showing the delinquency shall be prima facie evidence of the levy of the tax of the delinquency of the amount of tax, interest, and penalty set forth, and of compliance by the board with all provisions of this part in relation to the computation and levy of the tax."]
  -- CA:6713@RTC6713.19741516
  | .ca6713 =>
    ["In the action a writ of attachment may be issued in the manner provided by Chapter 5 (commencing with Section 485.010) of Title 6.5 of Part 2 of the Code of Civil Procedure without the showing required by Section 485.010 of the Code of Civil Procedure."]
  -- CA:6714@RTC6714.194136
  | .ca6714 =>
    ["In the action a certificate by the board showing the delinquency shall be prima facie evidence of the determination of the tax or the amount of tax, of the delinquency of the amounts set forth, and of the compliance by the board with all the provisions of this part in relation to the computation and determination of the amounts."]
  -- CA:7864@RTC7864.19741516
  | .ca7864 =>
    ["In the action a writ of attachment may be issued in the manner provided by Chapter 5 (commencing with Section 485.010) of Title 6.5 of Part 2 of the Code of Civil Procedure without the showing required by Section 485.010 of the Code of Civil Procedure."]
  -- CA:7865@RTC7865.2000105317
  | .ca7865 =>
    ["In the action a certificate issued by the board showing unpaid taxes determined against any supplier shall be prima facie evidence of all of the following:",
    "(a) The determination of the tax, the delinquency thereof, and the amount of the tax, interest, penalties, and costs due and unpaid to the state.",
    "(b) The indebtedness of the supplier to the state in the amount of the tax, interest, and penalties therein appearing unpaid.",
    "(c) The full compliance by all persons required to perform administrative duties under this part with all the forms of law in relation to the determination and levy of the tax."]
  -- CA:8972@RTC8972.19741516
  | .ca8972 =>
    ["In the action a writ of attachment may be issued in the manner provided by Chapter 5 (commencing with Section 485.010) of Title 6.5 of Part 2 of the Code of Civil Procedure without the showing required by Section 485.010 of the Code of Civil Procedure."]
  -- CA:8973@RTC8973.194138
  | .ca8973 =>
    ["In the action a certificate by the board showing the delinquency shall be prima facie evidence of the levy of the tax, of the delinquency of the amount of tax, interest, and penalty set forth, and of compliance by the board with all provisions of this part in relation to the computation and levy of the tax."]
  -- CA:32352@RTC32352.19741516
  | .ca32352 =>
    ["In any suit brought to enforce the rights of the state with respect to taxes, a certificate by the board showing the delinquency shall be prima facie evidence of the levy of the tax, of the delinquency of the amount of tax, interest, and penalty set forth therein, and of compliance by the board with all provisions of this part in relation to the computation and levy of the tax. In the action a writ of attachment may be issued in the manner provided by Chapter 5 (commencing with Section 485.010) of Title 6.5 of Part 2 of the Code of Civil Procedure without the showing required by Section 485.010 of the Code of Civil Procedure."]
  -- CA:43402@RTC43402.198249635
  | .ca43402 =>
    ["In any suit brought to enforce the rights of the state with respect to taxes, a certificate by the board showing the delinquency shall be prima facie evidence of the levy of the tax, of the delinquency of the amount of tax, interest, and penalty set forth therein, and of compliance by the board with all provisions of this part in relation to the computation and levy of the tax. In the action, a writ of attachment may be issued in the manner provided by Chapter 5 (commencing with Section 485.010) of Title 6.5 of Part 2 of the Code of Civil Procedure."]
  -- CA:45402@RTC45402.198713196
  | .ca45402 =>
    ["In any action brought to enforce the rights of the state with respect to any fee, a certificate by the board showing the delinquency shall be prima facie evidence of the levy of the fee, of the delinquency of the amount of fee, interest, and penalty set forth therein, and of compliance by the board with this part in relation to the computation and levy of the fee. In that action, a writ of attachment may be issued in the manner provided by Chapter 5 (commencing with Section 485.010) of Title 6.5 of Part 2 of the Code of Civil Procedure."]
  -- CA:46412@RTC46412.19913006
  | .ca46412 =>
    ["In any suit brought to enforce the rights of the state with respect to fees, a certificate by the board showing the delinquency shall be prima facie evidence of the levy of the fee, of the delinquency of the amount of fee, interest, and penalty set forth therein, and of compliance by the board with all provisions of this part in relation to the computation and levy of the fee. In the action, a writ of attachment may be issued in the manner provided by Chapter 5 (commencing with Section 485.010) of Title 6.5 of Part 2 of the Code of Civil Procedure."]
  -- CA:50122@RTC50122.198914426
  | .ca50122 =>
    ["In any action brought to enforce the rights of the state with respect to any fee, a certificate by the board showing the delinquency shall be prima facie evidence of the levy of the fee, of the delinquency of the amount of fee and penalty set forth in the certificate, and of compliance by the board with this part in relation to the computation and levy of the fee. In that action, a writ of attachment may be issued in the manner provided by Chapter 5 (commencing with Section 485.010) of Title 6.5 of Part 2 of the Code of Civil Procedure."]
  -- CA:55122@RTC55122.19924071
  | .ca55122 =>
    ["In any suit brought to enforce the rights of the state with respect to the fee, a certificate by the board showing the delinquency shall be prima facie evidence of the levy of the fee, the delinquency of the amount of the fee, interest, and penalty set forth therein, and compliance by the board with all provisions of this part in relation to the computation and levy of the fee. In the action, a writ of attachment may be issued in the manner provided by Chapter 5 (commencing with Section 485.010) of Title 6.5 of Part 2 of the Code of Civil Procedure."]
  -- CA:6715@RTC6715.194136
  | .ca6715 =>
    ["In any action relating to the use tax brought under this part process may be served according to the Code of Civil Procedure and the Civil Code of this State or may be served upon any agent or clerk in this State employed by any retailer in a place of business maintained by the retailer in this State. In the latter case a copy of the process shall forthwith be sent by registered mail to the retailer at his principal or home office."]
  -- CA:11531@RTC11531.198749821
  | .ca11531 =>
    ["The remedies of the state provided for in this chapter are cumulative, and no action taken by the board or Attorney General constitutes an election by the state to pursue any remedy to the exclusion of any other remedy for which provision is made in this part."]
  -- CA:19251@RTC19251.19933126
  | .ca19251 =>
    ["The remedies of the state provided for in this chapter are cumulative, and no action taken by the Franchise Tax Board constitutes an election by the state to pursue any remedy to the exclusion of any other remedy for which provision is made in this part."]
  -- CA:30351@RTC30351.19591040
  | .ca30351 =>
    ["The remedies of the State provided for in this chapter are cumulative, and no action taken by the board or Attorney General constitutes an election by the State to pursue any remedy to the exclusion of any other remedy for which provision is made in this part."]
  -- CA:32385@RTC32385.19631397
  | .ca32385 =>
    ["The remedies of the State provided for in this chapter are cumulative, and no action taken by the board or Attorney General constitutes an election by the State or any of its officers to pursue any remedy to the exclusion of any other remedy for which provision is made in this part."]
  -- CA:38572@RTC38572.198518618
  | .ca38572 =>
    ["The remedies of the state provided for in this chapter are cumulative, and no action taken by the board or Attorney General constitutes an election by the state to pursue any remedy to the exclusion of any other remedy for which provision is made in this part."]
  -- CA:43445@RTC43445.19817563
  | .ca43445 =>
    ["The remedies of the state provided for in this chapter are cumulative, and no action taken by the board or Attorney General constitutes an election by the state or any of its officers to pursue any remedy to the exclusion of any other remedy for which provision is made in this part."]
  -- CA:45606@RTC45606.198713196
  | .ca45606 =>
    ["The remedies of the state provided for in this chapter are cumulative, and no action taken by the board or by the Attorney General constitutes an election by the state or any of its officers to pursue any remedy to the exclusion of any other remedy for which provision is made in this part."]
  -- CA:46461@RTC46461.19913006
  | .ca46461 =>
    ["The remedies of the state provided for in this chapter are cumulative, and no action taken by the board or the Attorney General constitutes an election by the state or any of its officers to pursue any remedy to the exclusion of any other remedy for which provision is made in this part."]
  -- CA:50137@RTC50137.198914426
  | .ca50137 =>
    ["The remedies of the state provided for in this chapter are cumulative, and no action taken by the board or by the Attorney General constitutes an election by the state or any of its officers to pursue any remedy to the exclusion of any other remedy for which provision is made in this part."]
  -- CA:55206@RTC55206.19924071
  | .ca55206 =>
    ["The remedies of the state provided for in this chapter are cumulative, and no action taken by the board or by the Attorney General constitutes an election by the state or any of its officers to pursue any remedy to the exclusion of any other remedy for which provision is made in this part."]
  -- CA:60491@RTC60491.199491217
  | .ca60491 =>
    ["The remedies of the state provided for in this chapter are cumulative, and no action taken by the board constitutes an election by the state to pursue any remedy to the exclusion of any other remedy for which provision is made in this part."]
  -- CA:6827@RTC6827.194136
  | .ca6827 =>
    ["The remedies of the State provided for in this chapter are cumulative, and no action taken by the board or Attorney General constitutes an election by the State to pursue any remedy to the exclusion of any other remedy for which provision is made in this part."]
  -- CA:7982@RTC7982.194137
  | .ca7982 =>
    ["The remedies of the State provided for in this chapter are cumulative, and no action taken by the Controller or the Attorney General constitutes an election by the State to pursue any remedy to the exclusion of any other remedy for which provision is made in this part."]
  -- CA:9031@RTC9031.194138
  | .ca9031 =>
    ["The remedies of the State provided for in this chapter are cumulative, and no action taken by the board constitutes an election by the State to pursue any remedy to the exclusion of any other remedy for which provision is made in this part."]
  -- CA:11532@RTC11532.198749821
  | .ca11532 =>
    ["In all proceedings under this chapter the board may act on behalf of the people of the State of California."]
  -- CA:19252@RTC19252.19933126
  | .ca19252 =>
    ["In all proceedings under this chapter the Franchise Tax Board may act on behalf of the people of the State of California."]
  -- CA:30352@RTC30352.19591040
  | .ca30352 =>
    ["In all proceedings under this chapter the board may act on behalf of the people of the State of California."]
  -- CA:38573@RTC38573.198518619
  | .ca38573 =>
    ["In all proceedings under this chapter the board may act on behalf of the people of the State of California."]
  -- CA:6828@RTC6828.194136
  | .ca6828 =>
    ["In all proceedings under this chapter the board may act on behalf of the people of the State of California."]
  -- CA:11651@RTC11651.194141
  | .ca11651 =>
    ["The board shall enforce the provisions of this part and may prescribe, adopt, and enforce rules and regulations relating to the administration and enforcement of this part. The board may prescribe the extent to which any ruling or regulation shall be applied without retroactive effect."]
  -- CA:30451@RTC30451.19591040
  | .ca30451 =>
    ["The board shall enforce the provisions of this part and may prescribe, adopt, and enforce rules and regulations relating to the administration and enforcement of this part. The board may prescribe the extent to which any ruling or regulation shall be applied without retroactive effect."]
  -- CA:32451@RTC32451.19551842
  | .ca32451 =>
    ["The board shall enforce the provisions of this part and may prescribe, adopt, and enforce rules and regulations relating to the administration and enforcement of this part."]
  -- CA:38701@RTC38701.1976176
  | .ca38701 =>
    ["The board shall enforce the provisions of this part and may prescribe, adopt, and enforce rules and regulations relating to the application, administration and enforcement of this part. The board may prescribe the extent to which any ruling or regulation shall be applied without retroactive effect."]
  -- CA:40171@RTC40171.1974991
  | .ca40171 =>
    ["The board shall enforce the provisions of this part and may prescribe, adopt, and enforce rules and regulations relating to the administration and enforcement of this part. The board may prescribe the extent to which any ruling or regulation shall be applied without retroactive effect."]
  -- CA:41128@RTC41128.202274733
  | .ca41128 =>
    ["The department shall enforce the provisions of this part and may prescribe, adopt, and enforce rules and regulations relating to the administration and enforcement of this part. The department shall not prescribe, adopt, or enforce any rule or regulation that has the effect, directly or indirectly, of altering the terms and conditions of service of a service supplier serving the general public, other than the imposition of the surcharges."]
  -- CA:43501@RTC43501.19817563
  | .ca43501 =>
    ["The board shall enforce the provisions of this part and may prescribe, adopt, and enforce rules and regulations relating to the administration and enforcement of this part."]
  -- CA:45851@RTC45851.198713196
  | .ca45851 =>
    ["The board shall enforce this part and may prescribe, adopt, and enforce rules and regulations relating to the administration and enforcement of this part."]
  -- CA:46601@RTC46601.19913006
  | .ca46601 =>
    ["The board shall enforce this part and may prescribe, adopt, and enforce rules and regulations relating to the administration and enforcement of this part."]
  -- CA:55301@RTC55301.19924071
  | .ca55301 =>
    ["The board shall enforce this part and may prescribe, adopt, and enforce rules and regulations relating to the administration and enforcement of this part."]
  -- CA:60601@RTC60601.199491217
  | .ca60601 =>
    ["The board shall enforce this part and may prescribe, adopt, and enforce rules and regulations relating to the administration and enforcement of this part. The board may prescribe the extent to which any ruling or regulation shall be applied without retroactive effect."]
  -- CA:7051@RTC7051.194136
  | .ca7051 =>
    ["The board shall enforce the provisions of this part and may prescribe, adopt, and enforce rules and regulations relating to the administration and enforcement of this part. The board may prescribe the extent to which any ruling or regulation shall be applied without retroactive effect."]
  -- CA:8251@RTC8251.194137
  | .ca8251 =>
    ["The board shall enforce the provisions of this part, except in so far as duties and powers are vested in the Controller, and may prescribe, adopt, and enforce rules and regulations relating to the administration and enforcement of this part. The board may prescribe the extent to which any ruling or regulation shall be applied without retroactive effect."]
  -- CA:9251@RTC9251.194138
  | .ca9251 =>
    ["The board shall enforce the provisions of this part and may prescribe, adopt, and enforce rules and regulations relating to the administration and enforcement of this part. The board may prescribe the extent to which any ruling or regulation shall be applied without retroactive effect."]
  -- CA:30452@RTC30452.19591040
  | .ca30452 =>
    ["The board may employ accountants, auditors, investigators, assistants, and clerks necessary for the efficient administration of this part and may designate representatives to conduct hearings, or perform any other duties imposed by this part or other laws of this State upon the board."]
  -- CA:32454@RTC32454.19551842
  | .ca32454 =>
    ["The board may employ accountants, auditors, investigators and other expert and clerical assistance necessary to enforce its powers and perform its duties under this part."]
  -- CA:38702@RTC38702.1976176
  | .ca38702 =>
    ["The board may employ accountants, auditors, appraisers, investigators, assistants, and clerks necessary for the efficient administration of this part and may designate representatives to conduct hearings, prescribe regulations, or perform any other duties imposed by this part or other laws of this state upon the board."]
  -- CA:43503@RTC43503.19817563
  | .ca43503 =>
    ["The board may employ accountants, auditors, investigators, and other expert and clerical assistance necessary to enforce its powers and perform its duties under this part."]
  -- CA:45853@RTC45853.198713196
  | .ca45853 =>
    ["The board may employ accountants, auditors, investigators, and other expert and clerical assistance necessary to enforce its powers and perform its duties under this part."]
  -- CA:46604@RTC46604.19913006
  | .ca46604 =>
    ["The board may employ accountants, auditors, investigators, and other expert and clerical assistance necessary to enforce its powers and perform its duties under this part."]
  -- CA:50154@RTC50154.198914426
  | .ca50154 =>
    ["The board may employ accountants, auditors, investigators, and other expert and clerical assistance necessary to enforce its powers and perform its duties under this part."]
  -- CA:55303@RTC55303.19924071
  | .ca55303 =>
    ["The board may employ accountants, auditors, investigators, and other expert and clerical assistance necessary to enforce its powers and perform its duties under this part."]
  -- CA:7052@RTC7052.194136
  | .ca7052 =>
    ["The board may employ accountants, auditors, investigators, assistants, and clerks necessary for the efficient administration of this part and may designate representatives to conduct hearings, prescribe regulations, or perform any other duties imposed by this part or other laws of this State upon the board."]
  -- CA:9252@RTC9252.194138
  | .ca9252 =>
    ["The board may employ accountants, auditors, investigators, assistants, and clerks necessary for the efficient administration of this part."]
  -- CA:19376@RTC19376.19933126
  | .ca19376 =>
    ["(a) For the purpose of collecting taxes, interest, additions to tax, and penalties, the Franchise Tax Board may enter into agreement with one or more private persons, companies, associations, or corporations providing debt collection services outside this state with respect to the collection of taxes, interest, additions to tax, and penalties. That agreement may provide, at the discretion of the Franchise Tax Board, the rate of payment and the manner in which compensation for services shall be paid. The compensation may be added to the amount of the tax, interest, additions to tax, and penalties, and collected as a part thereof, by the contractor from the tax debtor. The Franchise Tax Board shall provide the necessary information for the contractor to fulfill its obligation under this agreement.",
    "(b) At the discretion of the Franchise Tax Board, the contractor may, as part of the collection process, refer the tax debt for litigation by its legal representatives in the name of the Franchise Tax Board."]
  -- CA:19377@RTC19377.19933126
  | .ca19377 =>
    ["(a) The Franchise Tax Board may enter into agreement with one or more persons for the purpose of collecting delinquent accounts with respect to amounts assessed or imposed under Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part, provided the agreements do not cause the net displacement of civil service employees. The agreement may provide for the rate and manner of payment for the contracted collection services. However, the consideration payable by the Franchise Tax Board under the agreement shall not be included in the amounts to be collected from the tax debtor by the contractor providing collection services.",
    "(b) For purposes of this section, “displacement” includes layoff, demotion, involuntary transfer to a new class, involuntary transfer to a new location requiring a change of residence, and time base reductions. “Displacement” does not include changes in shifts or days off, nor does it include reassignment to any other position within the same class and general location."]
  -- CA:19377.5@RTC19377.5.201145513
  | .ca19377x5 =>
    ["(a) The Franchise Tax Board may enter into an agreement with the Internal Revenue Service or any other state imposing an income tax or tax measured by income for the purpose of collecting delinquent tax debts with respect to amounts assessed or imposed under Part 10 (commencing with Section 17001), this part, or Part 11 (commencing with Section 23001), provided the agreements do not cause the net displacement of civil service employees. The agreement may provide, at the discretion of the Franchise Tax Board, the rate of payment and the manner in which compensation for services shall be paid.",
    "(b) At the discretion of the Franchise Tax Board, the Internal Revenue Service or the other state collecting the tax debt pursuant to subdivision (a) may, as part of the collection process, refer the tax debt for litigation by its legal representatives in the name of the Franchise Tax Board.",
    "(c) For purposes of this section, “displacement” includes layoff, demotion, involuntary transfer to a new class, involuntary transfer to a new location requiring a change of residence, and time base reductions. “Displacement” does not include changes in shifts or days off, nor does it include reassignment to any other position within the same class and general location."]
  -- CA:19291@RTC19291.20193838
  | .ca19291 =>
    ["(a) The Franchise Tax Board may enter into an agreement to collect any delinquent tax debt due to the Internal Revenue Service or any other state imposing an income tax or tax measured by income if, pursuant to Section 19377.5, the Internal Revenue Service or that state has entered into an agreement to collect delinquent tax debts due the Franchise Tax Board.",
    "(b) Upon written notice to the debtor from the Franchise Tax Board, any amount referred to the Franchise Tax Board under subdivision (a) shall be treated as final and due and payable to the State of California, and shall be collected from the debtor by the Franchise Tax Board in any manner authorized under the law for collection of a delinquent income tax liability, including, but not limited to, the recording of a notice of state tax lien under Article 2 (commencing with Section 7170) of Chapter 14 of Division 7 of Title 1 of the Government Code, and the issuance of an order and levy under Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure in the manner provided for earnings withholding orders for taxes.",
    "(c) Part 10 (commencing with Section 17001), this part, Part 10.7 (commencing with Section 21001), and Part 11 (commencing with Section 23001) shall apply to amounts referred under this section in the same manner and with the same force and effect and to the full extent as if the language of those laws had been incorporated in full into this section, except to the extent that any provision is either inconsistent with this section or is not relevant to this section.",
    "(d) The activities required to implement and administer this section shall not interfere with the primary mission of the Franchise Tax Board to administer Part 10 (commencing with Section 17001) and Part 11 (commencing with Section 23001).",
    "(e) In no event shall a collection under this section be construed as a payment of income taxes imposed under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001), a penalty imposed under Part 32 (commencing with Section 61000), or a premium assistance subsidy under Title 25 (commencing with Section 100800) of the Government Code."]
  -- CA:38575@RTC38575.198749833
  | .ca38575 =>
    ["(a) For the purpose of collecting taxes, interest, additions to tax, and penalties, the board may enter into agreements with one or more private persons, companies, associations, or corporations providing debt collection services outside this state with respect to the collection of taxes, interest, additions to tax, and penalties. The agreements may provide, at the discretion of the board, the rate of payment and the manner in which compensation for services shall be paid. The compensation shall not be added to the amount required to be collected by the collection agency or provider of debt collection services from the tax debtor. The board shall provide the necessary information for the contractor to fulfill its obligation under the agreement.",
    "(b) With the approval of the board, the contractor may, as part of the collection process, refer the tax debt for litigation by its legal representatives in the name of the board."]
  -- CA:6830@RTC6830.199555510
  | .ca6830 =>
    ["(a) For the purpose of identifying persons or businesses who may owe taxes or other amounts, or for the purpose of collecting taxes, interest, additions to tax, and penalties, the board may enter into agreement with one or more private persons, companies, associations, or corporations providing these services outside this state with respect to the identification of persons or businesses who may owe taxes or other amounts, or the collection of taxes, interest, additions to tax, and penalties. The agreement may provide, at the discretion of the board, the rate of payment and the manner in which compensation for services shall be paid. The compensation may be added to the amount required to be identified or collected by the collection agency or provider of these services from the tax debtor. The board shall provide the necessary information for the contractor to fulfill its obligation under that agreement.",
    "(b) With the approval of the board, the contractor may, as part of the collection process, refer the tax debt for litigation by its legal representatives in the name of the board."]
  -- CA:6835@RTC6835.20114556
  | .ca6835 =>
    ["(a) The board may enter into an agreement with the Internal Revenue Service or any other state imposing a sales and use tax, or a similar tax, for the purpose of collecting delinquent tax debts with respect to amounts assessed or imposed under this part, provided the agreements do not cause the net displacement of civil service employees. The agreement may provide, at the discretion of the board, the rate of payment and the manner in which compensation for services shall be paid.",
    "(b) At the discretion of the board, the Internal Revenue Service or the other state collecting the tax debt pursuant to subdivision (a) may, as part of the collection process, refer the tax debt for litigation by its legal representatives in the name of the board.",
    "(c) For purposes of this section, “displacement” includes layoff, demotion, involuntary transfer to a new class, involuntary transfer to a new location requiring a change of residence, and time base reductions. “Displacement” does not include changes in shifts or days off, nor does it include reassignment to any other position within the same class and general location."]
  -- CA:6850@RTC6850.20114557
  | .ca6850 =>
    ["(a) The board may enter into an agreement to collect any delinquent tax debt due to the Internal Revenue Service or any other state imposing a sales and use tax, or similar tax, if, pursuant to Section 6835, the Internal Revenue Service or such a state has entered into an agreement to collect delinquent tax debts due to the board.",
    "(b) Upon written notice to the debtor from the board, any amount referred to the board under subdivision (a) shall be treated as final and due and payable to the State of California, and shall be collected from the debtor by the board in any manner authorized under the law for collection of a delinquent sales and use tax liability, including, but not limited to, the recording of a notice of state tax lien under Article 2 (commencing with Section 7170) of Chapter 14 of Division 7 of Title 1 of the Government Code, and the issuance of an order and levy under Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure in the manner provided for earnings withholding orders for taxes.",
    "(c) This part shall apply to amounts referred under this section in the same manner and with the same force and effect and to the full extent as if the language of those laws had been incorporated in full into this section, except to the extent that any provision is either inconsistent with this section or is not relevant to this section.",
    "(d) The activities required to implement and administer this section shall not interfere with the primary mission of the board to administer this part.",
    "(e) In no event shall a collection under this section be construed as a payment of sales and use taxes imposed under this part, or in accordance with Part 1.5 (commencing with Section 7200), or Part 1.6 (commencing with Section 7251), of Division 2."]
end TaxLaw.StateProcedureStateJudicialCollectionLaw
