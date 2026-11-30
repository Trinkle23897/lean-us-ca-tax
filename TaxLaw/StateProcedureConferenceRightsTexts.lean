import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.StateProcedureConferenceRightsLaw
open Lean

inductive Code where
  | ca30458x8
  | ca32468
  | ca43519
  | ca45864
  | ca46619
  | ca50156x8
  | ca55329
  | ca60629
  | ca8268
  | ca9268
  | ca41168
  | ca21011
  | ca30458x4
  | ca32464
  | ca40204
  | ca60625
  | ca8264
  | ca9264
  | ca43515
  | ca55325
  | ca45860
  | ca50156x4
  | ca41164
  | ca46615
  | ca21007
  | ca30458x2
  | ca32462
  | ca60623
  | ca8262
  | ca9262
  | ca43513
  | ca55323
  | ca45858
  | ca46613
  | ca40202
  | ca41162
  | ca50156x2
  | ca21005
  | ca21001
  | ca21002
  | ca21003x1
  | ca21003x5
  | ca21006
  | ca21004
  | ca21015
  | ca21023
  | ca21024
  | ca21025
  | ca21026
  | ca21027
  | ca30459
  | ca32470
  | ca40210
  | ca41170
  | ca43521
  | ca45866
  | ca50156x10
  | ca55331
  | ca8270
  | ca60631
  | ca46621
  | ca9270
  | ca21014
  | ca30353
  | ca32388
  | ca40166
  | ca41127x5
  | ca43447
  | ca45608
  | ca46463
  | ca50138x5
  | ca55208
  | ca60492
  | ca7983
  | ca9032
  | ca38576
  | ca30459x3
  | ca32473
  | ca40213
  | ca41173
  | ca43524
  | ca45869
  | ca46624
  | ca50156x13
  | ca8273
  | ca9273
  | ca55334
  | ca60633
  | ca11253x5
  | ca38504x5
  | ca41127x7
  | ca43448x5
  | ca45609x5
  | ca46464x5
  | ca50138x7
  | ca55209x5
  | ca60493x5
  | ca9033x5
  | ca30354x5
  | ca32389x5
  | ca40167x5
  | ca30354x7
  | ca32390
  | ca38577
  | ca43449
  | ca60495
  | ca9035
  | ca45610
  | ca46466
  | ca50138x8
  | ca55211
  | ca40168
  | ca41127x8
  | ca11534
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .ca30458x8 => "30458.8"
  | .ca32468 => "32468"
  | .ca43519 => "43519"
  | .ca45864 => "45864"
  | .ca46619 => "46619"
  | .ca50156x8 => "50156.8"
  | .ca55329 => "55329"
  | .ca60629 => "60629"
  | .ca8268 => "8268"
  | .ca9268 => "9268"
  | .ca41168 => "41168"
  | .ca21011 => "21011"
  | .ca30458x4 => "30458.4"
  | .ca32464 => "32464"
  | .ca40204 => "40204"
  | .ca60625 => "60625"
  | .ca8264 => "8264"
  | .ca9264 => "9264"
  | .ca43515 => "43515"
  | .ca55325 => "55325"
  | .ca45860 => "45860"
  | .ca50156x4 => "50156.4"
  | .ca41164 => "41164"
  | .ca46615 => "46615"
  | .ca21007 => "21007"
  | .ca30458x2 => "30458.2"
  | .ca32462 => "32462"
  | .ca60623 => "60623"
  | .ca8262 => "8262"
  | .ca9262 => "9262"
  | .ca43513 => "43513"
  | .ca55323 => "55323"
  | .ca45858 => "45858"
  | .ca46613 => "46613"
  | .ca40202 => "40202"
  | .ca41162 => "41162"
  | .ca50156x2 => "50156.2"
  | .ca21005 => "21005"
  | .ca21001 => "21001"
  | .ca21002 => "21002"
  | .ca21003x1 => "21003.1"
  | .ca21003x5 => "21003.5"
  | .ca21006 => "21006"
  | .ca21004 => "21004"
  | .ca21015 => "21015"
  | .ca21023 => "21023"
  | .ca21024 => "21024"
  | .ca21025 => "21025"
  | .ca21026 => "21026"
  | .ca21027 => "21027"
  | .ca30459 => "30459"
  | .ca32470 => "32470"
  | .ca40210 => "40210"
  | .ca41170 => "41170"
  | .ca43521 => "43521"
  | .ca45866 => "45866"
  | .ca50156x10 => "50156.10"
  | .ca55331 => "55331"
  | .ca8270 => "8270"
  | .ca60631 => "60631"
  | .ca46621 => "46621"
  | .ca9270 => "9270"
  | .ca21014 => "21014"
  | .ca30353 => "30353"
  | .ca32388 => "32388"
  | .ca40166 => "40166"
  | .ca41127x5 => "41127.5"
  | .ca43447 => "43447"
  | .ca45608 => "45608"
  | .ca46463 => "46463"
  | .ca50138x5 => "50138.5"
  | .ca55208 => "55208"
  | .ca60492 => "60492"
  | .ca7983 => "7983"
  | .ca9032 => "9032"
  | .ca38576 => "38576"
  | .ca30459x3 => "30459.3"
  | .ca32473 => "32473"
  | .ca40213 => "40213"
  | .ca41173 => "41173"
  | .ca43524 => "43524"
  | .ca45869 => "45869"
  | .ca46624 => "46624"
  | .ca50156x13 => "50156.13"
  | .ca8273 => "8273"
  | .ca9273 => "9273"
  | .ca55334 => "55334"
  | .ca60633 => "60633"
  | .ca11253x5 => "11253.5"
  | .ca38504x5 => "38504.5"
  | .ca41127x7 => "41127.7"
  | .ca43448x5 => "43448.5"
  | .ca45609x5 => "45609.5"
  | .ca46464x5 => "46464.5"
  | .ca50138x7 => "50138.7"
  | .ca55209x5 => "55209.5"
  | .ca60493x5 => "60493.5"
  | .ca9033x5 => "9033.5"
  | .ca30354x5 => "30354.5"
  | .ca32389x5 => "32389.5"
  | .ca40167x5 => "40167.5"
  | .ca30354x7 => "30354.7"
  | .ca32390 => "32390"
  | .ca38577 => "38577"
  | .ca43449 => "43449"
  | .ca60495 => "60495"
  | .ca9035 => "9035"
  | .ca45610 => "45610"
  | .ca46466 => "46466"
  | .ca50138x8 => "50138.8"
  | .ca55211 => "55211"
  | .ca40168 => "40168"
  | .ca41127x8 => "41127.8"
  | .ca11534 => "11534"

def Code.words : Code → List String
  -- CA:30458.8@RTC30458.8.19924386
  | .ca30458x8 =>
    ["Procedures of the board, relating to appeals staff review conferences before a staff attorney or supervising tax auditor independent of the assessing department, shall include all of the following:",
    "(a) Any conference shall be held at a reasonable time at a board office that is convenient to the taxpayer.",
    "(b) The conference may be recorded only if prior notice is given to the taxpayer and the taxpayer is entitled to receive a copy of the recording.",
    "(c) The taxpayer shall be informed prior to any conference that he or she has a right to have present at the conference his or her attorney, accountant, or other designated agent."]
  -- CA:32468@RTC32468.19924388
  | .ca32468 =>
    ["Procedures of the board, relating to appeals staff review conferences before a staff attorney or supervising tax auditor independent of the assessing department, shall include all of the following:",
    "(a) Any conference shall be held at a reasonable time at a board office that is convenient to the taxpayer.",
    "(b) The conference may be recorded only if prior notice is given to the taxpayer and the taxpayer is entitled to receive a copy of the recording.",
    "(c) The taxpayer shall be informed prior to any conference that he or she has a right to have present at the conference his or her attorney, accountant, or other designated agent."]
  -- CA:43519@RTC43519.199243812
  | .ca43519 =>
    ["Procedures of the board, relating to appeals staff review conferences before a staff attorney or supervising tax auditor independent of the assessing department, shall include all of the following:",
    "(a) Any conference shall be held at a reasonable time at a board office that is convenient to the taxpayer.",
    "(b) The conference may be recorded only if prior notice is given to the taxpayer and the taxpayer is entitled to receive a copy of the recording.",
    "(c) The taxpayer shall be informed prior to any conference that he or she has a right to have present at the conference his or her attorney, accountant, or other designated agent."]
  -- CA:45864@RTC45864.199243814
  | .ca45864 =>
    ["Procedures of the board, relating to appeals staff review conferences before a staff attorney or supervising tax auditor independent of the assessing department, shall include all of the following:",
    "(a) Any conference shall be held at a reasonable time at a board office that is convenient to the taxpayer.",
    "(b) The conference may be recorded only if prior notice is given to the fee payer and the fee payer is entitled to receive a copy of the recording.",
    "(c) The fee payer shall be informed prior to any conference that he or she has a right to have present at the conference his or her attorney, accountant, or other designated agent."]
  -- CA:46619@RTC46619.199549733
  | .ca46619 =>
    ["Procedures of the board, relating to appeals staff review conferences before a staff attorney or supervising tax auditor independent of the assessing department, shall include all of the following:",
    "(a) Any conference shall be held at a reasonable time at a board office that is convenient to the feepayer.",
    "(b) The conference may be recorded only if prior notice is given to the feepayer and the feepayer is entitled to receive a copy of the recording.",
    "(c) The feepayer shall be informed prior to any conference that he or she has a right to have present at the conference his or her attorney, accountant, or other designated agent."]
  -- CA:50156.8@RTC50156.8.199243816
  | .ca50156x8 =>
    ["Procedures of the board, relating to appeals staff review conferences before a staff attorney or supervising tax auditor independent of the assessing department, shall include all of the following:",
    "(a) Any conference shall be held at a reasonable time at a board office that is convenient to the fee payer.",
    "(b) The conference may be recorded only if prior notice is given to the fee payer and the fee payer is entitled to receive a copy of the recording.",
    "(c) The fee payer shall be informed prior to any conference that he or she has a right to have present at the conference his or her attorney, accountant, or other designated agent."]
  -- CA:55329@RTC55329.19924071
  | .ca55329 =>
    ["Procedures of the board, relating to appeals staff review conferences before a staff attorney or supervising tax auditor independent of the assessing department, shall include all of the following:",
    "(a) Any conference shall be held at a reasonable time at a board office that is convenient to the taxpayer.",
    "(b) The conference may be recorded only if prior notice is given to the taxpayer and the taxpayer is entitled to receive a copy of the recording.",
    "(c) The taxpayer shall be informed prior to any conference that he or she has a right to have present at the conference his or her attorney, accountant, or other designated agent."]
  -- CA:60629@RTC60629.199491217
  | .ca60629 =>
    ["Procedures of the board, relating to appeals staff review conferences before a staff attorney or supervising tax auditor independent of the assessing department, shall include all of the following:",
    "(a) Any conference shall be held at a reasonable time at a board office that is convenient to the taxpayer.",
    "(b) The conference may be recorded only if prior notice is given to the taxpayer and the taxpayer is entitled to receive a copy of the recording.",
    "(c) The taxpayer shall be informed prior to any conference that he or she has a right to have present at the conference his or her attorney, accountant, or other designated agent."]
  -- CA:8268@RTC8268.19924382
  | .ca8268 =>
    ["Procedures of the board, relating to appeals staff review conferences before a staff attorney or supervising tax auditor independent of the assessing department, shall include all of the following:",
    "(a) Any conference shall be held at a reasonable time at a board office that is convenient to the taxpayer.",
    "(b) The conference may be recorded only if prior notice is given to the taxpayer and the taxpayer is entitled to receive a copy of the recording.",
    "(c) The taxpayer shall be informed prior to any conference that he or she has a right to have present at the conference his or her attorney, accountant, or other designated agent."]
  -- CA:9268@RTC9268.19924384
  | .ca9268 =>
    ["Procedures of the board, relating to appeals staff review conferences before a staff attorney or supervising tax auditor independent of the assessing department, shall include all of the following:",
    "(a) Any conference shall be held at a reasonable time at a board office that is convenient to the taxpayer.",
    "(b) The conference may be recorded only if prior notice is given to the taxpayer and the taxpayer is entitled to receive a copy of the recording.",
    "(c) The taxpayer shall be informed prior to any conference that he or she has a right to have present at the conference his or her attorney, accountant, or other designated agent."]
  -- CA:41168@RTC41168.2021432146
  | .ca41168 =>
    ["Procedures of the department, relating to appeals staff review conferences before a staff attorney or supervising tax auditor independent of the assessing department, shall include all of the following:",
    "(a) Any conference shall be held at a reasonable time at a department office that is convenient to the taxpayer.",
    "(b) The conference may be recorded only if prior notice is given to the taxpayer and the taxpayer is entitled to receive a copy of the recording.",
    "(c) The taxpayer shall be informed prior to any conference that the taxpayer has a right to have present at the conference an attorney, accountant, or other designated agent."]
  -- CA:21011@RTC21011.1994124362
  | .ca21011 =>
    ["Procedures of the board, relating to protest hearings before board audit staff or legal staff, shall include all of the following:",
    "(a) Any hearing shall be held at a reasonable time at a board office which is convenient to the taxpayer when possible.",
    "(b) The hearing may be recorded only if prior notice is given to the taxpayer and the taxpayer is entitled to receive a copy of the recording.",
    "(c) The taxpayer shall be informed prior to any hearing that he or she has a right to have present at the hearing his or her designated agent."]
  -- CA:30458.4@RTC30458.4.19924386
  | .ca30458x4 =>
    ["The board shall prepare and publish brief but comprehensive statements in simple and nontechnical language that explain procedures, remedies, and the rights and obligations of the board and taxpayers. As appropriate, statements shall be provided to taxpayers with the initial notice of audit, the notice of proposed additional taxes, any subsequent notice of tax due, or other substantive notices. Additionally, the board shall include this language for statements in the annual tax information bulletins that are mailed to taxpayers."]
  -- CA:32464@RTC32464.19924388
  | .ca32464 =>
    ["The board shall prepare and publish brief but comprehensive statements in simple and nontechnical language that explain procedures, remedies, and the rights and obligations of the board and taxpayers. As appropriate, statements shall be provided to taxpayers with the initial notice of audit, the notice of proposed additional taxes, any subsequent notice of tax due, or other substantive notices. Additionally, the board shall include this language for statements in the annual tax information bulletins that are mailed to taxpayers."]
  -- CA:40204@RTC40204.19924389
  | .ca40204 =>
    ["The board shall prepare and publish brief but comprehensive statements in simple and nontechnical language that explain procedures, remedies, and the rights and obligations of the board and taxpayers. As appropriate, statements shall be provided to taxpayers with the initial notice of audit, the notice of proposed additional taxes, any subsequent notice of tax due, or other substantive notices. Additionally, the board shall include this language for statements in the annual tax information bulletins that are mailed to taxpayers."]
  -- CA:60625@RTC60625.199491217
  | .ca60625 =>
    ["The board shall prepare and publish brief but comprehensive statements in simple and nontechnical language that explain procedures, remedies, and the rights and obligations of the board and taxpayers. As appropriate, statements shall be provided to taxpayers with the initial notice of audit, the notice of proposed additional taxes, any subsequent notice of tax due, or other substantive notices. Additionally, the board shall include this language for statements in the annual tax information bulletins that are mailed to taxpayers."]
  -- CA:8264@RTC8264.19924382
  | .ca8264 =>
    ["The board shall prepare and publish brief but comprehensive statements in simple and nontechnical language that explain procedures, remedies, and the rights and obligations of the board and taxpayers. As appropriate, statements shall be provided to taxpayers with the initial notice of audit, the notice of proposed additional taxes, any subsequent notice of tax due, or other substantive notices. Additionally, the board shall include this language for statements in the annual tax information bulletins that are mailed to taxpayers."]
  -- CA:9264@RTC9264.19924384
  | .ca9264 =>
    ["The board shall prepare and publish brief but comprehensive statements in simple and nontechnical language that explain procedures, remedies, and the rights and obligations of the board and taxpayers. As appropriate, statements shall be provided to taxpayers with the initial notice of audit, the notice of proposed additional taxes, any subsequent notice of tax due, or other substantive notices. Additionally, the board shall include this language for statements in the annual tax information bulletins that are mailed to taxpayers."]
  -- CA:43515@RTC43515.199243812
  | .ca43515 =>
    ["The board shall prepare and publish brief but comprehensive statements in simple and nontechnical language that explain procedure, remedies, and the rights and obligations of the board and taxpayers. As appropriate, statements shall be provided to taxpayers with the initial notice of audit, the notice of proposed additional taxes, any subsequent notice of tax due, or other substantive notices. Additionally, the board shall include this language for statements in the annual tax information bulletins that are mailed to taxpayers."]
  -- CA:55325@RTC55325.19924071
  | .ca55325 =>
    ["The board shall prepare and publish brief but comprehensive statements in simple and nontechnical language that explain procedure, remedies, and the rights and obligations of the board and taxpayers. As appropriate, statements shall be provided to taxpayers with the initial notice of audit, the notice of proposed additional taxes, any subsequent notice of tax due, or other substantive notices. Additionally, the board shall include this language for statements in the annual tax information bulletins that are mailed to taxpayers."]
  -- CA:45860@RTC45860.199243814
  | .ca45860 =>
    ["The board shall prepare and publish brief but comprehensive statements in simple and nontechnical language that explain procedures, remedies, and the rights and obligations of the board and fee payers. As appropriate, statements shall be provided to fee payers with the initial notice of audit, the notice of proposed additional fees, any subsequent notice of fees due, or other substantive notices. Additionally, the board shall include this language for statements in the annual fee information bulletins that are mailed to taxpayers."]
  -- CA:50156.4@RTC50156.4.199243816
  | .ca50156x4 =>
    ["The board shall prepare and publish brief but comprehensive statements in simple and nontechnical language that explain procedures, remedies, and the rights and obligations of the board and fee payers. As appropriate, statements shall be provided to fee payers with the initial notice of audit, the notice of proposed additional fees, any subsequent notice of fees due, or other substantive notices. Additionally, the board shall include this language for statements in the annual fee information bulletins that are mailed to taxpayers."]
  -- CA:41164@RTC41164.2021432142
  | .ca41164 =>
    ["The department shall prepare and publish brief but comprehensive statements in simple and nontechnical language that explain procedures, remedies, and the rights and obligations of the department and taxpayers. As appropriate, statements shall be provided to taxpayers with the initial notice of audit, the notice of proposed additional surcharges, any subsequent notice of surcharge due, or other substantive notices. Additionally, the department shall include this language for statements in the annual tax information bulletins that are mailed to taxpayers."]
  -- CA:46615@RTC46615.199549733
  | .ca46615 =>
    ["The board shall prepare and publish brief but comprehensive statements in simple and nontechnical language that explain procedures, remedies, and the rights and obligations of the board and feepayers. As appropriate, statements shall be provided to feepayers with the initial notice of audit, the notice of proposed additional fees, any subsequent notice of fees due, or other substantive notices. Additionally, the board shall include this language for statements in the annual fee information bulletins that are mailed to feepayers."]
  -- CA:21007@RTC21007.20004143
  | .ca21007 =>
    ["The board shall prepare and publish brief but comprehensive statements in simple and nontechnical language which explain procedures, remedies, and the rights and obligations of the board and taxpayers. As appropriate, these statements shall be provided to taxpayers with the initial notice of audit, the notice of proposed additional taxes, any subsequent notice of tax due, or other substantive notices. Additionally, the board shall include an appropriate statement in the tax booklets which are mailed annually to individuals and corporations. The board also shall include an appropriate statement in the tax booklets informing taxpayers they may be requested by the board to furnish a copy of California or federal tax returns that are the subject of or related to a federal audit."]
  -- CA:30458.2@RTC30458.2.199992918
  | .ca30458x2 =>
    ["(a) The board shall develop and implement an education and information program directed at, but not limited to, all of the following groups:",
    "(1) Taxpayers newly registered with the board.",
    "(2) Board audit and compliance staff.",
    "(b) The education and information program shall include all of the following:",
    "(1) A program of written communication with newly registered taxpayers explaining in simplified terms their duties and responsibilities.",
    "(2) Participation in seminars and similar programs organized by federal, state, and local agencies.",
    "(3) Revision of taxpayer educational materials currently produced by the board that explain the most common areas of taxpayer nonconformance in simplified terms.",
    "(4) Implementation of a continuing education program for audit and compliance personnel to include the application of new legislation to taxpayer activities and areas of recurrent taxpayer noncompliance or inconsistency of administration.",
    "(c) Electronic media used pursuant to this section shall not represent the voice, picture, or name of members of the board or of the Controller."]
  -- CA:32462@RTC32462.199992925
  | .ca32462 =>
    ["(a) The board shall develop and implement an education and information program directed at, but not limited to, all of the following groups:",
    "(1) Taxpayers newly registered with the board.",
    "(2) Board audit and compliance staff.",
    "(b) The education and information program shall include all of the following:",
    "(1) A program of written communication with newly registered taxpayers explaining in simplified terms their duties and responsibilities.",
    "(2) Participation in seminars and similar programs organized by federal, state, and local agencies.",
    "(3) Revision of taxpayer educational materials currently produced by the board that explain the most common areas of taxpayer nonconformance in simplified terms.",
    "(4) Implementation of a continuing education program for audit and compliance personnel to include the application of new legislation to taxpayer activities and areas of recurrent taxpayer noncompliance or inconsistency of administration.",
    "(c) Electronic media used pursuant to this section shall not represent the voice, picture, or name of members of the board or of the Controller."]
  -- CA:60623@RTC60623.199992984
  | .ca60623 =>
    ["(a) The board shall develop and implement an education and information program directed at, but not limited to, all of the following groups:",
    "(1) Taxpayers newly registered with the board.",
    "(2) Board audit and compliance staff.",
    "(b) The education and information program shall include all of the following:",
    "(1) A program of written communication with newly registered taxpayers explaining in simplified terms their duties and responsibilities.",
    "(2) Participation in seminars and similar programs organized by federal, state, and local agencies.",
    "(3) Revision of taxpayer educational materials currently produced by the board that explain the most common areas of taxpayer nonconformance in simplified terms.",
    "(4) Implementation of a continuing education program for audit and compliance personnel to include the application of new legislation to taxpayer activities and areas of recurrent taxpayer noncompliance or inconsistency of administration.",
    "(c) Electronic media used pursuant to this section shall not represent the voice, picture, or name of members of the board or of the Controller."]
  -- CA:8262@RTC8262.19999293
  | .ca8262 =>
    ["(a) The board shall develop and implement an education and information program directed at, but not limited to, all of the following groups:",
    "(1) Taxpayers newly registered with the board.",
    "(2) Board audit and compliance staff.",
    "(b) The education and information program shall include all of the following:",
    "(1) A program of written communication with newly registered taxpayers explaining in simplified terms their duties and responsibilities.",
    "(2) Participation in seminars and similar programs organized by federal, state, and local agencies.",
    "(3) Revision of taxpayer educational materials currently produced by the board that explain the most common areas of taxpayer nonconformance in simplified terms.",
    "(4) Implementation of a continuing education program for audit and compliance personnel to include the application of new legislation to taxpayer activities and areas of recurrent taxpayer noncompliance or inconsistency of administration.",
    "(c) Electronic media used pursuant to this section shall not represent the voice, picture, or name of members of the board or of the Controller."]
  -- CA:9262@RTC9262.19999298
  | .ca9262 =>
    ["(a) The board shall develop and implement an education and information program directed at, but not limited to, all of the following groups:",
    "(1) Taxpayers newly registered with the board.",
    "(2) Board audit and compliance staff.",
    "(b) The education and information program shall include all of the following:",
    "(1) A program of written communication with newly registered taxpayers explaining in simplified terms their duties and responsibilities.",
    "(2) Participation in seminars and similar programs organized by federal, state, and local agencies.",
    "(3) Revision of taxpayer educational materials currently produced by the board that explain the most common areas of taxpayer nonconformance in simplified terms.",
    "(4) Implementation of a continuing education program for audit and compliance personnel to include the application of new legislation to taxpayer activities and areas of recurrent taxpayer noncompliance or inconsistency of administration.",
    "(c) Electronic media used pursuant to this section shall not represent the voice, picture, or name of members of the board or of the Controller."]
  -- CA:43513@RTC43513.199992948
  | .ca43513 =>
    ["(a) The board shall develop and implement an education and information program directed at, but not limited to, all of the following groups:",
    "(1) Taxpayers newly registered with the board.",
    "(2) Board audit and compliance staff.",
    "(b) The education and information program shall include all of the following:",
    "(1) A program of written communication with newly registered taxpayers explaining in simplified terms their duties and responsibilities.",
    "(2) Participation in seminars and similar programs organized by federal, state, and local agencies.",
    "(3) Revision of taxpayer educational materials currently produced by the board that explain the most common areas of taxpayer nonconformance in simplified terms.",
    "(4) Implementation of a continuing education program for audit and compliance personnel to include the application of new legislation to taxpayer activities and areas of recurrent taxpayer noncompliance of inconsistency of administration.",
    "(c) Electronic media used pursuant to this section shall not represent the voice, picture, or name of members of the board or of the Controller."]
  -- CA:55323@RTC55323.199992977
  | .ca55323 =>
    ["(a) The board shall develop and implement an education and information program directed at, but not limited to, all of the following groups:",
    "(1) Taxpayers newly registered with the board.",
    "(2) Board audit and compliance staff.",
    "(b) The education and information program shall include all of the following:",
    "(1) A program of written communication with newly registered taxpayers explaining in simplified terms their duties and responsibilities.",
    "(2) Participation in seminars and similar programs organized by federal, state, and local agencies.",
    "(3) Revision of taxpayer educational materials currently produced by the board that explain the most common areas of taxpayer nonconformance in simplified terms.",
    "(4) Implementation of a continuing education program for audit and compliance personnel to include the application of new legislation to taxpayer activities and areas of recurrent taxpayer noncompliance of inconsistency of administration.",
    "(c) Electronic media used pursuant to this section shall not represent the voice, picture, or name of members of the board or of the Controller."]
  -- CA:45858@RTC45858.199992955
  | .ca45858 =>
    ["(a) The board shall develop and implement an education and information program directed at, but not limited to, all of the following groups:",
    "(1) Fee payers newly registered with the board.",
    "(2) Board audit and compliance staff.",
    "(b) The education and information program shall include all of the following:",
    "(1) A program of written communication with newly registered fee payers explaining in simplified terms their duties and responsibilities.",
    "(2) Participation in seminars and similar programs organized by federal, state, and local agencies.",
    "(3) Revision of fee payer educational materials currently produced by the board that explain the most common areas of fee payer nonconformance in simplified terms.",
    "(4) Implementation of a continuing education program for audit and compliance personnel to include the application of new legislation to fee payer activities and areas of recurrent fee payer noncompliance or inconsistency of administration.",
    "(c) Electronic media used pursuant to this section shall not represent the voice, picture, or name of members of the board or of the Controller."]
  -- CA:46613@RTC46613.199992962
  | .ca46613 =>
    ["(a) The board shall develop and implement an education and information program directed at, but not limited to, all of the following groups:",
    "(1) Fee payers newly registered with the board.",
    "(2) Board audit and compliance staff.",
    "(b) The education and information program shall include all of the following:",
    "(1) A program of written communication with newly registered fee payers explaining in simplified terms their duties and responsibilities.",
    "(2) Participation in seminars and similar programs organized by federal, state, and local agencies.",
    "(3) Revision of fee payer educational materials currently produced by the board that explain the most common areas of fee payer nonconformance in simplified terms.",
    "(4) Implementation of a continuing education program for audit and compliance personnel to include the application of new legislation to fee payer activities and areas of recurrent fee payer noncompliance or inconsistency of administration.",
    "(c) Electronic media used pursuant to this section shall not represent the voice, picture, or name of members of the board or of the Controller."]
  -- CA:40202@RTC40202.199992935
  | .ca40202 =>
    ["(a) The board shall develop and implement an education and information program directed at, but not limited to, all of the following groups:",
    "(1) Taxpayers newly registered with the board.",
    "(2) Board audit and compliance staff.",
    "(b) The education and information program shall include all of the following:",
    "(1) A program of written communication with newly registered taxpayers explaining in simplified terms their duties and responsibilities.",
    "(2) Participation in seminars and similar programs organized by federal, state, and local agencies.",
    "(3) Revision of taxpayer education materials currently produced by the board that explain the most common areas of taxpayer nonconformance in simplified terms.",
    "(4) Implementation of a continuing education program for audit and compliance personnel to include the application of new legislation to taxpayer activities and areas of recurrent taxpayer noncompliance or inconsistency of administration.",
    "(c) Electronic media used pursuant to this section shall not represent the voice, picture, or name of members of the board or of the Controller."]
  -- CA:41162@RTC41162.2021432140
  | .ca41162 =>
    ["(a) The department shall develop and implement an education and information program directed at, but not limited to, all of the following groups:",
    "(1) Taxpayers newly registered with the department.",
    "(2) Department audit and compliance staff.",
    "(b) The education and information program shall include all of the following:",
    "(1) A program of written communication with newly registered taxpayers explaining in simplified terms their duties and responsibilities.",
    "(2) Participation in seminars and similar programs organized by federal, state, and local agencies.",
    "(3) Revision of taxpayer educational materials currently produced by the department that explain the most common areas of taxpayer nonconformance in simplified terms.",
    "(4) Implementation of a continuing education program for audit and compliance personnel to include the application of new legislation to taxpayer activities and areas of recurrent taxpayer noncompliance or inconsistency of administration."]
  -- CA:50156.2@RTC50156.2.199992970
  | .ca50156x2 =>
    ["(a) The board shall develop and implement an education and information program directed at, but not limited to, all of the following groups:",
    "(1) Fee payers newly registered with the board.",
    "(2) Board audit and compliance staff.",
    "(b) The education and information program shall include all of the following:",
    "(1) A program of written communication with newly registered fee payers explaining in simplified terms their duties and responsibilities.",
    "(2) Participation in seminars and similar programs organized by federal, state, and local agencies.",
    "(3) Revision of fee payer educational materials currently produced by the board that explain the most common areas of fee payer nonconformance in simplified terms.",
    "(4) Implementation of a continuing education program for audit and compliance personnel to include the application of new legislation to fee payer activities, and areas of recurrent fee payer noncompliance or inconsistency of administration.",
    "(c) Electronic media used to comply with this section shall not represent the voice, picture, or name of members of the board or the Controller."]
  -- CA:21005@RTC21005.198815732
  | .ca21005 =>
    ["(a) The board, in consultation with the Taxpayers’ Rights Advocate, shall develop and implement a taxpayer education and information program directed at, but not limited to, the following:",
    "(1) Taxpayer or industry groups identified in the annual report described in Section 21006.",
    "(2) Board audit and compliance staff.",
    "(3) (A) Identifying forms, procedures, regulations, or laws which are confusing and lead to taxpayer errors.",
    "(B) Taking appropriate action, including recommending remedial legislation to change those items identified pursuant to subparagraph (A).",
    "(b) The education and information program shall include all of the following:",
    "(1) Communication with the taxpayer groups specified in Section 21006 which explains in simplified terms the most common errors made by the taxpayers or industry group and how those errors may be avoided or corrected.",
    "(2) Participating in small business seminars and similar programs organized by state and local agencies.",
    "(3) Revision of taxpayer educational materials currently produced by the board to explain in simplified terms the most common errors made by taxpayers and how those errors may be avoided or corrected.",
    "(4) Implementation of a continuing education program for audit personnel to include the application of new legislation to taxpayer activities and to minimize recurrent taxpayer noncompliance or inconsistency of administration."]
  -- CA:21001@RTC21001.198815732
  | .ca21001 =>
    ["This part shall be known and may be cited as the “Katz-Harris Taxpayers’ Bill of Rights Act.”"]
  -- CA:21002@RTC21002.20016703
  | .ca21002 =>
    ["The Legislature finds and declares that taxes are the most sensitive point of contact between citizens and their government, and that there is a delicate balance between revenue collection and freedom from government oppression. It is the intent of the Legislature to place guarantees in California law to ensure that the rights, privacy, and property of California taxpayers are adequately protected during the process of the assessment and collection of taxes.",
    "The Legislature further finds that the California tax system is based largely on self-assessment, and the development of understandable tax laws and taxpayers informed of those laws will improve both self-assessment and the relationship between taxpayers and government. It is the further intent of the Legislature to promote improved taxpayer self-assessment by improving the clarity of tax laws and efforts to inform the public of the proper application of those laws.",
    "The Legislature further finds and declares that the purpose of any tax proceeding between the Franchise Tax Board and a taxpayer is the determination of the taxpayer’s correct tax liability. It is the intent of the Legislature that, in the furtherance of this purpose, the Franchise Tax Board may inquire into, and shall allow the taxpayer every opportunity to present, all relevant information pertaining to the taxpayer’s liability."]
  -- CA:21003.1@RTC21003.1.202523175
  | .ca21003x1 =>
    ["Unless otherwise specifically provided, the terms “Internal Revenue Code,” “Internal Revenue Code of 1954,” or “Internal Revenue Code of 1986,” for purposes of this part, mean Title 26 of the United States Code, including all amendments thereto, as enacted on the specified date for the applicable taxable year as defined in paragraph (1) of subdivision (a) of Section 17024.5."]
  -- CA:21003.5@RTC21003.5.2020385
  | .ca21003x5 =>
    ["For the purposes of this part, except as otherwise provided, the determination of whether an individual is an employee shall be governed by Article 1.5 (commencing with Section 2775) of Chapter 2 of Division 3 of the Labor Code."]
  -- CA:21006@RTC21006.2021662
  | .ca21006 =>
    ["(a) The board shall perform annually a systematic identification of areas of recurrent taxpayer noncompliance and shall report its findings to the Legislature by January 15 of each year.",
    "(b) As part of the identification process described in subdivision (a), the board shall do both of the following:",
    "(1) Compile and analyze sample data from its audit process, including, but not limited to, all of the following:",
    "(A) The statute or regulation violated by the taxpayer.",
    "(B) The amount of tax involved.",
    "(C) The industry or business engaged in by the taxpayer.",
    "(D) The number of years covered in the audit period.",
    "(E) Whether professional tax preparation assistance was utilized by the taxpayer.",
    "(F) Whether income tax or bank and corporation tax returns were filed by the taxpayer.",
    "(2) Conduct an annual hearing before the board itself where industry representatives and individual taxpayers are allowed to present their proposals on changes to the Personal Income Tax Law or the Corporation Tax Law which may further facilitate achievement of the legislative findings.",
    "(c) The board shall include in its report recommendations for improving taxpayer compliance and uniform administration, including, but not limited to, all of the following:",
    "(1) Changes in statute or board regulations.",
    "(2) Improvement of training of board personnel.",
    "(3) Improvement of taxpayer communication and education.",
    "(4) Increased enforcement capabilities.",
    "(d) The board shall include in its report a summary of cases where relief was granted pursuant to subdivision (c) of Section 21004, including the nature of the error or delay, and the steps taken by the board to remedy systemic issues that caused the error or delay."]
  -- CA:21004@RTC21004.20155411
  | .ca21004 =>
    ["(a) The board shall establish the position of the Taxpayers’ Rights Advocate. The advocate or his or her designee shall be responsible for coordinating resolution of taxpayer complaints and problems, including any taxpayer complaints regarding unsatisfactory treatment of taxpayers by board employees. The advocate shall report directly to the executive officer of the board.",
    "(b) The advocate or his or her designee shall give highest priority to reviewing and taking prompt and appropriate action, including staying actions where taxpayers have suffered or will suffer irreparable loss as the result of board action. Applicable statutes of limitation shall be tolled during the pendency of a stay. Any penalties and interest which would otherwise accrue shall not be affected by the granting of a stay.",
    "(c) (1) On and after January 1, 2016, the Taxpayers’ Rights Advocate, in coordination with the Chief Counsel of the Franchise Tax Board, shall provide relief pursuant to this subdivision and abate any penalties, fees, additions to tax, or interest assessed if it is determined that the penalties, fees, additions to tax, or interest that have been assessed, or any part thereof, is attributable to any of the following:",
    "(A) Erroneous action or erroneous inaction by the board in processing documents filed or payments made by taxpayers.",
    "(B) Unreasonable delay caused by the board.",
    "(C) Erroneous written advice that does not qualify for relief under Section 21012.",
    "(2) Relief shall be granted pursuant to this subdivision only if no significant aspect of that error or delay can be attributed to the taxpayer involved and relief is not available under any other provision of this part, Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), or Part 11 (commencing with Section 23001), including any relief granted under any regulation or other administrative pronouncement of the board.",
    "(3) (A) (i) Any relief granted pursuant to this subdivision in which the total reduction in penalties, fees, additions to tax, or interest exceeds five hundred dollars ($500) shall be submitted to the executive officer for concurrence.",
    "(ii) The total relief granted pursuant to this subdivision to a taxpayer with respect to penalties, fees, additions to tax, or interest for a taxable year may not exceed ten thousand dollars ($10,000).",
    "(iii) Beginning on January 1, 2017, and annually thereafter, the amount specified in clause (ii) shall be recomputed in accordance with subparagraph (B) of paragraph (3) of subdivision (b) of Section 19442, modified by substituting “January 1, 2017” for “January 1, 2004.”",
    "(B) Whenever relief is granted under this subdivision, the board itself shall be notified and there shall be placed on file for at least one year in the office of the executive officer of the board a public record with respect to that relief. The public record shall include the following:",
    "(i) The taxpayer’s name.",
    "(ii) The total amount involved.",
    "(iii) The amount payable or refundable due to the error or delay.",
    "(iv) A summary of why the relief is warranted.",
    "(4) A refund may be paid as a result of relief granted under this subdivision only if the applicable statute of limitations, with respect to filing a claim for refund, remains open as of the date that the basis for providing relief, as authorized in subparagraphs (A) to (C), inclusive, of paragraph (1), as determined by the board.",
    "(d) No other entity may participate in the grant or denial of relief pursuant to this section.",
    "(e) Notwithstanding any other law or rule of law, all determinations made under paragraph (1) of subdivision (c) shall not be subject to review in any administrative or judicial proceeding.",
    "(f) (1) The amendments made by Section 1 of Chapter 349 of the Statutes of 2012 shall become operative on January 1, 2013.",
    "(2) The amendments made by the act adding this paragraph shall become operative on January 1, 2016."]
  -- CA:21015@RTC21015.19954904
  | .ca21015 =>
    ["(a) The board may either refrain from imposing or waive the penalties authorized under Section 19011 and subdivision (a) of Section 19141.5, where it is determined, on a case-by-case basis, that the failure to comply did not jeopardize the best interests of the state and is not due to any willful neglect or any intent not to comply.",
    "(b) This section shall be operative for penalties that may be or were assessed or imposed on or after January 1, 1995."]
  -- CA:21023@RTC21023.199760018
  | .ca21023 =>
    ["(a) Notwithstanding Article 2 (commencing with Section 19542) of Chapter 7 of Part 10.2, if any amount with respect to a joint return is due and payable and the individuals filing the return are no longer married or no longer reside in the same household, the board shall, upon request in writing by either of these individuals, disclose in writing to the requesting individual whether the board has attempted to collect the amount due from the other individual, the general nature of the collection activities, and the amount collected.",
    "(b) This section is operative for requests made on or after January 1, 1998."]
  -- CA:21024@RTC21024.199760019
  | .ca21024 =>
    ["For appeals filed under Section 19045 or 19324, on or after January 1, 1998, the board shall have the burden of producing reasonable and probative information, in addition to the information described in subdivision (a), concerning the amount assessed if a taxpayer does both of the following:",
    "(a) Asserts a reasonable dispute with respect to either of the following:",
    "(1) An item of income reported on an information return filed with the board pursuant to Section 18637, 18638, 18639, 18640, 18641, 18642, 18643, 18644, 18645, 18646, or 18647 by a third party.",
    "(2) Wage information reported or furnished to the Employment Development Department and accessible to the board under subdivision (g) of Section 1088 of, or subdivision (e) of Section 13050 of, the Unemployment Insurance Code or an exchange of information agreement.",
    "(b) Fully cooperates with the board, including, but not limited to, providing, within a reasonable period of time, access to and inspection of all witnesses, information, and documents within the control of the taxpayer as reasonably requested by the board."]
  -- CA:21025@RTC21025.201471166
  | .ca21025 =>
    ["If a payment is received on or after January 1, 1998, by the board from a taxpayer and the board cannot associate the payment with the taxpayer, the board shall make reasonable efforts to notify the taxpayer of the inability within 60 days after the receipt of the payment."]
  -- CA:21026@RTC21026.2017561238
  | .ca21026 =>
    ["(a) Except as otherwise provided in subdivision (b), for taxable years beginning on or after January 1, 1998, the board shall, not less than annually, mail a written notice to each taxpayer who has a tax delinquent account of the amount of the tax delinquency as of the date of the notice.",
    "(b) Subdivision (a) shall not apply to accounts where a previously mailed notice to the address of record was returned to the board as undeliverable, or to accounts that are discharged from accountability pursuant to Article 2.5 (commencing with Section 12433) of Chapter 5 of Part 2 of Division 3 of Title 2 of the Government Code."]
  -- CA:21027@RTC21027.200154320
  | .ca21027 =>
    ["(a) (1) For purposes of Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), Part 11 (commencing with Section 23001), or this part or any other law that is applicable to the mailing of any returns, payments, or any other items required to be filed under Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), Part 11 (commencing with Section 23001), or this part, any reference in Section 11003 of the Government Code to the United States mail shall be treated as including a reference to any designated delivery service, and any reference in that section to a post office cancellation mark shall be treated as including a reference to any date recorded electronically by a designated delivery service, kept in the regular course of the designated delivery service’s business, or marks on the cover in which any item is to be delivered to the board that indicate the date on which the item was given to the designated delivery service for delivery.",
    "(2) For purposes of this section, “designated delivery service” means any delivery service provided by a trade or business if that service is designated by the Secretary of the Treasury under the authority of Section 7502(f) of the Internal Revenue Code, as amended by Public Law 104-168.",
    "(b) As revised by Treasury Decision 8932, January 10, 2001, regulations of the Secretary of the Treasury under the authority of Section 7502(c)(2) of the Internal Revenue Code (relating to prima facie evidence of delivery and postmark date for electronic filing) shall be applicable for prima facie evidence of delivery and the postmark date for purposes of Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), Part 11 (commencing with Section 23001), this part, or Section 11003 of the Government Code."]
  -- CA:30459@RTC30459.19924386
  | .ca30459 =>
    ["(a) An officer or employee of the board acting in connection with any law administered by the board shall not knowingly authorize, require, or conduct any investigation of, or surveillance over, any person for nontax administration related purposes.",
    "(b) Any person violating subdivision (a) shall be subject to disciplinary action in accordance with the State Civil Service Act, including dismissal from office or discharge from employment.",
    "(c) This section shall not apply with respect to any otherwise lawful investigation concerning organized crime activities.",
    "(d) The provisions of this section are not intended to prohibit, restrict, or prevent the exchange of information where the person is being investigated for multiple violations which include cigarette and tobacco products tax violations.",
    "(e) For the purposes of this section:",
    "(1) “Investigation” means any oral or written inquiry directed to any person, organization, or governmental agency.",
    "(2) “Surveillance” means the monitoring of persons, places, or events by means of electronic interception, overt or covert observations, or photography, and the use of informants."]
  -- CA:32470@RTC32470.19924388
  | .ca32470 =>
    ["(a) An officer or employee of the board acting in connection with any law administered by the board shall not knowingly authorize, require, or conduct any investigation of, or surveillance over, any person for nontax administration related purposes.",
    "(b) Any person violating subdivision (a) shall be subject to disciplinary action in accordance with the State Civil Service Act, including dismissal from office or discharge from employment.",
    "(c) This section shall not apply with respect to any otherwise lawful investigation concerning organized crime activities.",
    "(d) The provisions of this section are not intended to prohibit, restrict, or prevent the exchange of information where the person is being investigated for multiple violations which include alcoholic beverage tax violations.",
    "(e) For the purposes of this section:",
    "(1) “Investigation” means any oral or written inquiry directed to any person, organization, or governmental agency.",
    "(2) “Surveillance” means the monitoring of persons, places, or events by means of electronic interception, overt or covert observations, or photography, and the use of informants."]
  -- CA:40210@RTC40210.19924389
  | .ca40210 =>
    ["(a) An officer or employee of the board acting in connection with any law administered by the board shall not knowingly authorize, require, or conduct any investigation of, or surveillance over, any person for nontax administration related purposes.",
    "(b) Any person violating subdivision (a) shall be subject to disciplinary action in accordance with the State Civil Service Act, including dismissal from office or discharge from employment.",
    "(c) This section shall not apply with respect to any otherwise lawful investigation concerning organized crime activities.",
    "(d) The provisions of this section are not intended to prohibit, restrict, or prevent the exchange of information where the person is being investigated for multiple violations which include energy resources surcharge violations.",
    "(e) For the purposes of this section:",
    "(1) “Investigation” means any oral or written inquiry directed to any person, organization, or governmental agency.",
    "(2) “Surveillance” means the monitoring of persons, places, or events by means of electronic interception, overt or covert observations, or photography, and the use of informants."]
  -- CA:41170@RTC41170.2021432148
  | .ca41170 =>
    ["(a) An officer or employee of the department acting in connection with any law administered by the department shall not knowingly authorize, require, or conduct any investigation of, or surveillance over, any person for nontax administration related purposes.",
    "(b) Any person violating subdivision (a) shall be subject to disciplinary action in accordance with the State Civil Service Act, including dismissal from office or discharge from employment.",
    "(c) This section shall not apply with respect to any otherwise lawful investigation concerning organized crime activities.",
    "(d) The provisions of this section are not intended to prohibit, restrict, or prevent the exchange of information where the person is being investigated for multiple violations which include emergency telephone users surcharge violations.",
    "(e) For the purposes of this section:",
    "(1) “Investigation” means any oral or written inquiry directed to any person, organization, or governmental agency.",
    "(2) “Surveillance” means the monitoring of persons, places, or events by means of electronic interception, overt or covert observations, or photography, and the use of informants."]
  -- CA:43521@RTC43521.199243812
  | .ca43521 =>
    ["(a) An officer or employee of the board acting in connection with any law administered by the board shall not knowingly authorize, require, or conduct any investigation of, or surveillance over, any person for nontax administration related purposes.",
    "(b) Any person violating subdivision (a) shall be subject to disciplinary action in accordance with the State Civil Service Act, including dismissal from office or discharge from employment.",
    "(c) This section shall not apply with respect to any otherwise lawful investigation concerning organized crime activities.",
    "(d) The provisions of this section are not intended to prohibit, restrict, or prevent the exchange of information where the person is being investigated for multiple violations which include hazardous substances tax violations.",
    "(e) For the purposes of this section:",
    "(1) “Investigation” means any oral or written inquiry directed to any person, organization, or governmental agency.",
    "(2) “Surveillance” means the monitoring of persons, places, or events by means of electronic interception, overt or covert observations, or photography, and the use of informants."]
  -- CA:45866@RTC45866.199365654
  | .ca45866 =>
    ["(a) An officer or employee of the board acting in connection with any law administered by the board shall not knowingly authorize, require, or conduct any investigation of, or surveillance over, any person for nontax administration related purposes.",
    "(b) Any person violating subdivision (a) shall be subject to disciplinary action in accordance with the State Civil Service Act, including dismissal from office or discharge from employment.",
    "(c) This section shall not apply with respect to any otherwise lawful investigation concerning organized crime activities.",
    "(d) The provisions of this section are not intended to prohibit, restrict, or prevent the exchange of information where the person is being investigated for multiple violations which include integrated waste management fee violations.",
    "(e) For the purposes of this section:",
    "(1) “Investigation” means any oral or written inquiry directed to any person, organization, or governmental agency.",
    "(2) “Surveillance” means the monitoring of persons, places, or events by means of electronic interception, overt or covert observations, or photography, and the use of informants."]
  -- CA:50156.10@RTC50156.10.1993589177
  | .ca50156x10 =>
    ["(a) An officer or employee of the board acting in connection with any law administered by the board shall not knowingly authorize, require, or conduct any investigation of, or surveillance over, any person for nontax administration related purposes.",
    "(b) Any person violating subdivision (a) shall be subject to disciplinary action in accordance with the State Civil Service Act, including dismissal from office or discharge from employment.",
    "(c) This section shall not apply with respect to any otherwise lawful investigation concerning organized crime activities.",
    "(d) The provisions of this section are not intended to prohibit, restrict, or prevent the exchange of information where the person is being investigated for multiple violations that include underground storage tank fee violations.",
    "(e) For the purposes of this section:",
    "(1) “Investigation” means any oral or written inquiry directed to any person, organization, or governmental agency.",
    "(2) “Surveillance” means the monitoring of persons, places, or events by means of electronic interception, overt or covert observations, or photography, and the use of informants."]
  -- CA:55331@RTC55331.19924071
  | .ca55331 =>
    ["(a) An officer or employee of the board acting in connection with any law administered by the board shall not knowingly authorize, require, or conduct any investigation of, or surveillance over, any person for nontax administration related purposes.",
    "(b) Any person violating subdivision (a) shall be subject to disciplinary action in accordance with the State Civil Service Act, including dismissal from office or discharge from employment.",
    "(c) This section shall not apply with respect to any otherwise lawful investigation concerning organized crime activities.",
    "(d) The provisions of this section are not intended to prohibit, restrict, or prevent the exchange of information where the person is being investigated for multiple violations which include hazardous substances tax violations.",
    "(e) For the purposes of this section:",
    "(1) “Investigation” means any oral or written inquiry directed to any person, organization, or governmental agency.",
    "(2) “Surveillance” means the monitoring of persons, places, or events by means of electronic interception, overt or covert observations, or photography, and the use of informants."]
  -- CA:8270@RTC8270.2000105341
  | .ca8270 =>
    ["(a) An officer or employee of the board acting in connection with any law administered by the board shall not knowingly authorize, require, or conduct any investigation of, or surveillance over, any person for nontax administration related purposes.",
    "(b) Any person violating subdivision (a) shall be subject to disciplinary action in accordance with the State Civil Service Act, including dismissal from office or discharge from employment.",
    "(c) This section shall not apply with respect to any otherwise lawful investigation concerning organized crime activities.",
    "(d) The provisions of this section are not intended to prohibit, restrict, or prevent the exchange of information where the person is being investigated for multiple violations which include motor vehicle fuel tax violations.",
    "(e) For the purposes of this section:",
    "(1) “Investigation” means any oral or written inquiry directed to any person, organization, or governmental agency.",
    "(2) “Surveillance” means the monitoring of persons, places, or events by means of electronic interception, overt or covert observations, or photography, and the use of informants."]
  -- CA:60631@RTC60631.199491217
  | .ca60631 =>
    ["(a) An officer or employee of the board acting in connection with any law administered by the board shall not knowingly authorize, require, or conduct any investigation of, or surveillance over, any person for non-tax-administration-related purposes.",
    "(b) Any person violating subdivision (a) shall be subject to disciplinary action in accordance with the State Civil Service Act, including dismissal from office or discharge from employment.",
    "(c) This section shall not apply with respect to any otherwise lawful investigation concerning organized crime activities.",
    "(d) The provisions of this section are not intended to prohibit, restrict, or prevent the exchange of information where the person is being investigated for multiple violations which include diesel fuel tax violations.",
    "(e) For the purposes of this section:",
    "(1) “Investigation” means any oral or written inquiry directed to any person, organization, or governmental agency.",
    "(2) “Surveillance” means the monitoring of persons, places, or events by means of electronic interception, overt or covert observations, or photography, and the use of informants."]
  -- CA:46621@RTC46621.199549733
  | .ca46621 =>
    ["(a) An officer or employee of the board acting in connection with any law administered by the board shall not knowingly authorize, require, or conduct any investigation of, or surveillance over, any person for nonfee administration related purposes.",
    "(b) Any person violating subdivision (a) shall be subject to disciplinary action in accordance with the State Civil Service Act, including dismissal from office or discharge from employment.",
    "(c) This section shall not apply with respect to any otherwise lawful investigation concerning organized crime activities.",
    "(d) The provisions of this section are not intended to prohibit, restrict, or prevent the exchange of information where the person is being investigated for multiple violations which include underground storage tank fee violations.",
    "(e) For the purposes of this section:",
    "(1) “Investigation” means any oral or written inquiry directed to any person, organization, or governmental agency.",
    "(2) “Surveillance” means the monitoring of persons, places, or events by means of electronic interception, overt or covert observations, or photography, and the use of informants."]
  -- CA:9270@RTC9270.2006538618
  | .ca9270 =>
    ["(a) An officer or employee of the board acting in connection with any law administered by the board shall not knowingly authorize, require, or conduct any investigation of, or surveillance over, any person for nontax administration related purposes.",
    "(b) Any person violating subdivision (a) shall be subject to disciplinary action in accordance with the State Civil Service Act, including dismissal from office or discharge from employment.",
    "(c) This section shall not apply with respect to any otherwise lawful investigation concerning organized crime activities.",
    "(d) This section is not intended to prohibit, restrict, or prevent the exchange of information if the person is being investigated for multiple violations that include use fuel tax violations.",
    "(e) For the purposes of this section:",
    "(1) “Investigation” means any oral or written inquiry directed to any person, organization, or governmental agency.",
    "(2) “Surveillance” means the monitoring of persons, places, or events by means of electronic interception, overt or covert observations, or photography, and the use of informants."]
  -- CA:21014@RTC21014.198815732
  | .ca21014 =>
    ["(a) An officer or employee of the board acting in connection with any law administered by the board shall not knowingly authorize, require, or conduct any investigation of, or surveillance over, any person for nontax administration related purposes.",
    "(b) Any person violating subdivision (a) shall be subject to disciplinary action in accordance with the State Civil Service Act, including dismissal from office or discharge from employment.",
    "(c) This section shall not apply with respect to any otherwise lawful investigation concerning organized crime activities.",
    "(d) The provisions of this section are not intended to prohibit, restrict, or prevent the exchange of information where the person is being investigated for multiple violations which include income or franchise tax violations.",
    "(e) For the purposes of this section:",
    "(1) “Investigation” means any oral or written inquiry directed to any person, organization, or governmental agency.",
    "(2) “Surveillance” means the monitoring of persons, places, or events by means of electronic interception, overt or covert observations, or photography, and the use of informants.",
    "(f) This section shall not be construed to prohibit audits by the board on behalf of the Fair Political Practices Commission for purposes of administering and enforcing the Political Reform Act of 1974 (Title 9 (commencing with Section 81000) of the Government Code). This section also shall not be construed to prohibit the board from carrying out its duties with respect to other nontax laws."]
  -- CA:30353@RTC30353.199610037
  | .ca30353 =>
    ["The board shall not be subject to subdivisions (c) and (d) of Section 16307 of the Corporations Code unless, at the time of application for or issuance of a permit, license, or registration number under this part, the applicant furnishes to the board a written partnership agreement that provides that all business assets shall be held in the name of the partnership."]
  -- CA:32388@RTC32388.199610038
  | .ca32388 =>
    ["The board shall not be subject to subdivisions (c) and (d) of Section 16307 of the Corporations Code unless, at the time of application for or issuance of a permit, license, or registration number under this part, the applicant furnishes to the board a written partnership agreement that provides that all business assets shall be held in the name of the partnership."]
  -- CA:40166@RTC40166.1996100310
  | .ca40166 =>
    ["The board shall not be subject to subdivisions (c) and (d) of Section 16307 of the Corporations Code unless, at the time of application for or issuance of a permit, license, or registration number under this part, the applicant furnishes to the board a written partnership agreement that provides that all business assets shall be held in the name of the partnership."]
  -- CA:41127.5@RTC41127.5.2021432124
  | .ca41127x5 =>
    ["The department shall not be subject to subdivisions (c) and (d) of Section 16307 of the Corporations Code unless, at the time of application for or issuance of a permit, license, or registration number under this part, the applicant furnishes to the department a written partnership agreement that provides that all business assets shall be held in the name of the partnership."]
  -- CA:43447@RTC43447.1996100312
  | .ca43447 =>
    ["The board shall not be subject to subdivisions (c) and (d) of Section 16307 of the Corporations Code unless, at the time of application for or issuance of a permit, license, or registration number under this part, the applicant furnishes to the board a written partnership agreement that provides that all business assets shall be held in the name of the partnership."]
  -- CA:45608@RTC45608.1996100313
  | .ca45608 =>
    ["The board shall not be subject to subdivisions (c) and (d) of Section 16307 of the Corporations Code unless, at the time of application for or issuance of a permit, license, or registration number under this part, the applicant furnishes to the board a written partnership agreement that provides that all business assets shall be held in the name of the partnership."]
  -- CA:46463@RTC46463.1996100314
  | .ca46463 =>
    ["The board shall not be subject to subdivisions (c) and (d) of Section 16307 of the Corporations Code unless, at the time of application for or issuance of a permit, license, or registration number under this part, the applicant furnishes to the board a written partnership agreement that provides that all business assets shall be held in the name of the partnership."]
  -- CA:50138.5@RTC50138.5.1996100315
  | .ca50138x5 =>
    ["The board shall not be subject to subdivisions (c) and (d) of Section 16307 of the Corporations Code unless, at the time of application for or issuance of a permit, license, or registration number under this part, the applicant furnishes to the board a written partnership agreement that provides that all business assets shall be held in the name of the partnership."]
  -- CA:55208@RTC55208.1996100316
  | .ca55208 =>
    ["The board shall not be subject to subdivisions (c) and (d) of Section 16307 of the Corporations Code unless, at the time of application for or issuance of a permit, license, or registration number under this part, the applicant furnishes to the board a written partnership agreement that provides that all business assets shall be held in the name of the partnership."]
  -- CA:60492@RTC60492.1996100317
  | .ca60492 =>
    ["The board shall not be subject to subdivisions (c) and (d) of Section 16307 of the Corporations Code unless, at the time of application for or issuance of a permit, license, or registration number under this part, the applicant furnishes to the board a written partnership agreement that provides that all business assets shall be held in the name of the partnership."]
  -- CA:7983@RTC7983.199860913
  | .ca7983 =>
    ["The board shall not be subject to subdivisions (c) and (d) of Section 16307 of the Corporations Code unless, at the time of application for or issuance of a permit, license, or registration number under this part, the applicant furnishes to the board a written partnership agreement that provides that all business assets shall be held in the name of the partnership."]
  -- CA:9032@RTC9032.199610035
  | .ca9032 =>
    ["The board shall not be subject to subdivisions (c) and (d) of Section 16307 of the Corporations Code unless, at the time of application for or issuance of a permit, license, or registration number under this part, the applicant furnishes to the board a written partnership agreement that provides that all business assets shall be held in the name of the partnership."]
  -- CA:38576@RTC38576.199610039
  | .ca38576 =>
    ["The board shall not be subject to subdivisions (c) and (d) of Section 16307 of the Corporations Code unless, at the time of registration, the timber owner furnishes the board a written partnership agreement that provides that all business assets shall be held in the name of the partnership."]
  -- CA:30459.3@RTC30459.3.1993589160
  | .ca30459x3 =>
    ["Exemptions from levy under Chapter 4 (commencing with Section 703.010) of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure shall be adjusted for purposes of enforcing the collection of debts under this part to reflect changes in the California Consumer Price Index whenever the change is more than 5 percent higher than any previous adjustment."]
  -- CA:32473@RTC32473.1993589162
  | .ca32473 =>
    ["Exemptions from levy under Chapter 4 (commencing with Section 703.010) of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure shall be adjusted for purposes of enforcing the collection of debts under this part to reflect changes in the California Consumer Price Index whenever the change is more than 5 percent higher than any previous adjustment."]
  -- CA:40213@RTC40213.1993589165
  | .ca40213 =>
    ["Exemptions from levy under Chapter 4 (commencing with Section 703.010) of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure shall be adjusted for purposes of enforcing the collection of debts under this part to reflect changes in the California Consumer Price Index whenever the change is more than 5 percent higher than any previous adjustment."]
  -- CA:41173@RTC41173.1993589167
  | .ca41173 =>
    ["Exemptions from levy under Chapter 4 (commencing with Section 703.010) of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure shall be adjusted for purposes of enforcing the collection of debts under this part to reflect changes in the California Consumer Price Index whenever the change is more than 5 percent higher than any previous adjustment."]
  -- CA:43524@RTC43524.1993589169
  | .ca43524 =>
    ["Exemptions from levy under Chapter 4 (commencing with Section 703.010) of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure shall be adjusted for purposes of enforcing the collection of debts under this part to reflect changes in the California Consumer Price Index whenever the change is more than 5 percent higher than any previous adjustment."]
  -- CA:45869@RTC45869.1993589172
  | .ca45869 =>
    ["Exemptions from levy under Chapter 4 (commencing with Section 703.010) of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure shall be adjusted for purposes of enforcing the collection of debts under this part to reflect changes in the California Consumer Price Index whenever the change is more than 5 percent higher than any previous adjustment."]
  -- CA:46624@RTC46624.199549733
  | .ca46624 =>
    ["Exemptions from levy under Chapter 4 (commencing with Section 703.010) of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure shall be adjusted for purposes of enforcing the collection of debts under this part to reflect changes in the California Consumer Price Index whenever the change is more than 5 percent higher than any previous adjustment."]
  -- CA:50156.13@RTC50156.13.1993589179
  | .ca50156x13 =>
    ["Exemptions from levy under Chapter 4 (commencing with Section 703.010) of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure shall be adjusted for purposes of enforcing the collection of debts under this part to reflect changes in the California Consumer Price Index whenever the change is more than 5 percent higher than any previous adjustment."]
  -- CA:8273@RTC8273.1993589142
  | .ca8273 =>
    ["Exemptions from levy under Chapter 4 (commencing with Section 703.010) of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure shall be adjusted for purposes of enforcing the collection of debts under this part to reflect changes in the California Consumer Price Index whenever the change is more than 5 percent higher than any previous adjustment."]
  -- CA:9273@RTC9273.1993589144
  | .ca9273 =>
    ["Exemptions from levy under Chapter 4 (commencing with Section 703.010) of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure shall be adjusted for purposes of enforcing the collection of debts under this part to reflect changes in the California Consumer Price Index whenever the change is more than 5 percent higher than any previous adjustment."]
  -- CA:55334@RTC55334.19924071
  | .ca55334 =>
    ["Exemptions from levy under Chapter 4 (commencing with Section 703.010) of Title 9 of the Code of Civil Procedure shall be adjusted for purposes of enforcing the collection of debts under this part to reflect changes in the California Consumer Price Index whenever the change is more than 5 percent higher than any previous adjustment."]
  -- CA:60633@RTC60633.199491217
  | .ca60633 =>
    ["Exemptions from levy under Chapter 4 (commencing with Section 703.010) of Title 9 of the Code of Civil Procedure shall be adjusted for purposes of enforcing the collection of debts under this part to reflect changes in the California Consumer Price Index whenever the change is more than 5 percent higher than any previous adjustment."]
  -- CA:11253.5@RTC11253.5.2000105220
  | .ca11253x5 =>
    ["The board, beginning no later than January 1, 2001, shall provide each taxpayer who has an installment payment agreement in effect under Section 11253 an annual statement setting forth the initial balance at the beginning of the year, the payments made during the year, and the remaining balance as of the end of the year."]
  -- CA:38504.5@RTC38504.5.2000105238
  | .ca38504x5 =>
    ["The board, beginning no later than January 1, 2001, shall provide each taxpayer who has an installment payment agreement in effect under Section 38504 an annual statement setting forth the initial balance at the beginning of the year, the payments made during the year, and the remaining balance as of the end of the year."]
  -- CA:41127.7@RTC41127.7.2021432126
  | .ca41127x7 =>
    ["The department, beginning no later than January 1, 2001, shall provide each taxpayer who has an installment payment agreement in effect under Section 41127.6 an annual statement setting forth the initial balance at the beginning of the year, the payments made during the year, and the remaining balance as of the end of the year."]
  -- CA:43448.5@RTC43448.5.2000105260
  | .ca43448x5 =>
    ["The board, beginning no later than January 1, 2001, shall provide each taxpayer who has an installment payment agreement in effect under Section 43448 an annual statement setting forth the initial balance at the beginning of the year, the payments made during the year, and the remaining balance as of the end of the year."]
  -- CA:45609.5@RTC45609.5.2000105268
  | .ca45609x5 =>
    ["The board, beginning no later than January 1, 2001, shall provide each taxpayer who has an installment payment agreement in effect under Section 45609 an annual statement setting forth the initial balance at the beginning of the year, the payments made during the year, and the remaining balance as of the end of the year."]
  -- CA:46464.5@RTC46464.5.2000105276
  | .ca46464x5 =>
    ["The board, beginning no later than January 1, 2001, shall provide each taxpayer who has an installment payment agreement in effect under Section 46464 an annual statement setting forth the initial balance at the beginning of the year, the payments made during the year, and the remaining balance as of the end of the year."]
  -- CA:50138.7@RTC50138.7.2000105284
  | .ca50138x7 =>
    ["The board, beginning no later than January 1, 2001, shall provide each taxpayer who has an installment payment agreement in effect under Section 50138.6 an annual statement setting forth the initial balance at the beginning of the year, the payments made during the year, and the remaining balance as of the end of the year."]
  -- CA:55209.5@RTC55209.5.2000105292
  | .ca55209x5 =>
    ["The board, beginning no later than January 1, 2001, shall provide each taxpayer who has an installment payment agreement in effect under Section 55209 an annual statement setting forth the initial balance at the beginning of the year, the payments made during the year, and the remaining balance as of the end of the year."]
  -- CA:60493.5@RTC60493.5.20001052100
  | .ca60493x5 =>
    ["The board, beginning no later than January 1, 2001, shall provide each taxpayer who has an installment payment agreement in effect under Section 60493 an annual statement setting forth the initial balance at the beginning of the year, the payments made during the year, and the remaining balance as of the end of the year."]
  -- CA:9033.5@RTC9033.5.2000105216
  | .ca9033x5 =>
    ["The board, beginning no later than January 1, 2001, shall provide each taxpayer who has an installment payment agreement in effect under Section 9033 an annual statement setting forth the initial balance at the beginning of the year, the payments made during the year, and the remaining balance as of the end of the year."]
  -- CA:30354.5@RTC30354.5.2000105226
  | .ca30354x5 =>
    ["The board, beginning no later than January 1, 2001, shall provide each taxpayer who has an installment payment agreement in effect under Section 30354 an annual statement setting forth the initial balance at the beginning of the year, the payments made during the year and the remaining balance as of the end of the year."]
  -- CA:32389.5@RTC32389.5.2000105234
  | .ca32389x5 =>
    ["The board, beginning no later than July 1, 2000, shall provide each taxpayer who has an installment payment agreement in effect under Section 32389 an annual statement setting forth the initial balance at the beginning of the year, the payments made during the year, and the remaining balance as of the end of the year."]
  -- CA:40167.5@RTC40167.5.2000105245
  | .ca40167x5 =>
    ["The board shall, beginning no later than January 1, 2001, provide each taxpayer who has an installment payment agreement in effect under Section 40167 an annual statement setting forth the initial balance at the beginning of the year, the payments made during the year, and the remaining balance as of the end of the year."]
  -- CA:30354.7@RTC30354.7.202143227
  | .ca30354x7 =>
    ["(a) A collection cost recovery fee shall be imposed on any person that fails to pay an amount of tax, interest, penalty, or other amount due and payable under this part. The collection cost recovery fee shall be in an amount less than or equal to the California Department of Tax and Fee Administration’s costs for collection, as reasonably determined by the California Department of Tax and Fee Administration. The collection cost recovery fee shall be imposed only if the California Department of Tax and Fee Administration has mailed its demand notice, to that person for payment, that advises that continued failure to pay the amount due may result in collection action, including the imposition of a collection cost recovery fee.",
    "(b) Interest shall not accrue with respect to the collection cost recovery fee provided by this section.",
    "(c) The collection cost recovery fee imposed pursuant to this section shall be collected in the same manner as the collection of any other tax imposed by this part.",
    "(d) (1) If the California Department of Tax and Fee Administration finds that a person’s failure to pay any amount under this part is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person shall be relieved of the collection cost recovery fee provided by this section.",
    "(2) Any person seeking to be relieved of the collection cost recovery fee shall file with the California Department of Tax and Fee Administration a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(e) Subdivision (a) shall be operative with respect to a demand notice for payment which is mailed on or after January 1, 2011.",
    "(f) Collection cost recovery fee revenues shall be deposited in the same manner as revenues derived from any other tax imposed by this part."]
  -- CA:32390@RTC32390.202143230
  | .ca32390 =>
    ["(a) A collection cost recovery fee shall be imposed on any person that fails to pay an amount of tax, interest, penalty, or other amount due and payable under this part. The collection cost recovery fee shall be in an amount less than or equal to the California Department of Tax and Fee Administration’s costs for collection, as reasonably determined by the California Department of Tax and Fee Administration. The collection cost recovery fee shall be imposed only if the California Department of Tax and Fee Administration has mailed its demand notice, to that person for payment, that advises that continued failure to pay the amount due may result in collection action, including the imposition of a collection cost recovery fee.",
    "(b) Interest shall not accrue with respect to the collection cost recovery fee provided by this section.",
    "(c) The collection cost recovery fee imposed pursuant to this section shall be collected in the same manner as the collection of any other tax imposed by this part.",
    "(d) (1) If the California Department of Tax and Fee Administration finds that a person’s failure to pay any amount under this part is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person shall be relieved of the collection cost recovery fee provided by this section.",
    "(2) Any person seeking to be relieved of the collection cost recovery fee shall file with the California Department of Tax and Fee Administration a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(e) Subdivision (a) shall be operative with respect to a demand notice for payment which is mailed on or after January 1, 2011.",
    "(f) Collection cost recovery fee revenues shall be deposited in the same manner as revenues derived from any other tax imposed by this part."]
  -- CA:38577@RTC38577.202143237
  | .ca38577 =>
    ["(a) A collection cost recovery fee shall be imposed on any person that fails to pay an amount of tax, interest, penalty, or other amount due and payable under this part. The collection cost recovery fee shall be in an amount less than or equal to the California Department of Tax and Fee Administration’s costs for collection, as reasonably determined by the California Department of Tax and Fee Administration. The collection cost recovery fee shall be imposed only if the California Department of Tax and Fee Administration has mailed its demand notice, to that person for payment, that advises that continued failure to pay the amount due may result in collection action, including the imposition of a collection cost recovery fee.",
    "(b) Interest shall not accrue with respect to the collection cost recovery fee provided by this section.",
    "(c) The collection cost recovery fee imposed pursuant to this section shall be collected in the same manner as the collection of any other tax imposed by this part.",
    "(d) (1) If the California Department of Tax and Fee Administration finds that a person’s failure to pay any amount under this part is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person shall be relieved of the collection cost recovery fee provided by this section.",
    "(2) Any person seeking to be relieved of the collection cost recovery fee shall file with the California Department of Tax and Fee Administration a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(e) Subdivision (a) shall be operative with respect to a demand notice for payment which is mailed on or after January 1, 2011.",
    "(f) Collection cost recovery fee revenues shall be deposited in the same manner as revenues derived from any other tax imposed by this part."]
  -- CA:43449@RTC43449.2021432154
  | .ca43449 =>
    ["(a) A collection cost recovery fee shall be imposed on any person that fails to pay an amount of tax, interest, penalty, or other amount due and payable under this part. The collection cost recovery fee shall be in an amount less than or equal to the California Department of Tax and Fee Administration’s costs for collection, as reasonably determined by the California Department of Tax and Fee Administration. The collection cost recovery fee shall be imposed only if the California Department of Tax and Fee Administration has mailed its demand notice, to that person for payment, that advises that continued failure to pay the amount due may result in collection action, including the imposition of a collection cost recovery fee.",
    "(b) Interest shall not accrue with respect to the collection cost recovery fee provided by this section.",
    "(c) The collection cost recovery fee imposed pursuant to this section shall be collected in the same manner as the collection of any other tax imposed by this part.",
    "(d) (1) If the California Department of Tax and Fee Administration finds that a person’s failure to pay any amount under this part is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person shall be relieved of the collection cost recovery fee provided by this section.",
    "(2) Any person seeking to be relieved of the collection cost recovery fee shall file with the California Department of Tax and Fee Administration a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(e) Subdivision (a) shall be operative with respect to a demand notice for payment which is mailed on or after January 1, 2011.",
    "(f) Collection cost recovery fee revenues shall be deposited in the same manner as revenues derived from any other tax imposed by this part."]
  -- CA:60495@RTC60495.202228149
  | .ca60495 =>
    ["(a) A collection cost recovery fee shall be imposed on any person that fails to pay an amount of tax, interest, penalty, or other amount due and payable under this part. The collection cost recovery fee shall be in an amount less than or equal to the California Department of Tax and Fee Administration’s costs for collection, as reasonably determined by the California Department of Tax and Fee Administration. The collection cost recovery fee shall be imposed only if the California Department of Tax and Fee Administration has mailed its demand notice, to that person for payment, that advises that continued failure to pay the amount due may result in collection action, including the imposition of a collection cost recovery fee.",
    "(b) Interest shall not accrue with respect to the collection cost recovery fee provided by this section.",
    "(c) The collection cost recovery fee imposed pursuant to this section shall be collected in the same manner as the collection of any other tax imposed by this part.",
    "(d) (1) If the California Department of Tax and Fee Administration finds that a person’s failure to pay any amount under this part is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person shall be relieved of the collection cost recovery fee provided by this section.",
    "(2) Any person seeking to be relieved of the collection cost recovery fee shall file with the California Department of Tax and Fee Administration a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(e) Subdivision (a) shall be operative with respect to a demand notice for payment which is mailed on or after January 1, 2011.",
    "(f) Collection cost recovery fee revenues shall be deposited in the same manner as revenues derived from any other tax imposed by this part."]
  -- CA:9035@RTC9035.202143218
  | .ca9035 =>
    ["(a) A collection cost recovery fee shall be imposed on any person that fails to pay an amount of tax, interest, penalty, or other amount due and payable under this part. The collection cost recovery fee shall be in an amount less than or equal to the California Department of Tax and Fee Administration’s costs for collection, as reasonably determined by the California Department of Tax and Fee Administration. The collection cost recovery fee shall be imposed only if the California Department of Tax and Fee Administration has mailed its demand notice, to that person for payment, that advises that continued failure to pay the amount due may result in collection action, including the imposition of a collection cost recovery fee.",
    "(b) Interest shall not accrue with respect to the collection cost recovery fee provided by this section.",
    "(c) The collection cost recovery fee imposed pursuant to this section shall be collected in the same manner as the collection of any other tax imposed by this part.",
    "(d) (1) If the California Department of Tax and Fee Administration finds that a person’s failure to pay any amount under this part is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person shall be relieved of the collection cost recovery fee provided by this section.",
    "(2) Any person seeking to be relieved of the collection cost recovery fee shall file with the California Department of Tax and Fee Administration a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(e) Subdivision (a) shall be operative with respect to a demand notice for payment which is mailed on or after January 1, 2011.",
    "(f) Collection cost recovery fee revenues shall be deposited in the same manner as revenues derived from any other tax imposed by this part."]
  -- CA:45610@RTC45610.2021432163
  | .ca45610 =>
    ["(a) A collection cost recovery fee shall be imposed on any person that fails to pay an amount of fee, interest, penalty, or other amount due and payable under this part. The collection cost recovery fee shall be in an amount less than or equal to the California Department of Tax and Fee Administration’s costs for collection, as reasonably determined by the California Department of Tax and Fee Administration. The collection cost recovery fee shall be imposed only if the California Department of Tax and Fee Administration has mailed its demand notice, to that person for payment, that advises that continued failure to pay the amount due may result in collection action, including the imposition of a collection cost recovery fee.",
    "(b) Interest shall not accrue with respect to the collection cost recovery fee provided by this section.",
    "(c) The collection cost recovery fee imposed pursuant to this section shall be collected in the same manner as the collection of any other fee imposed by this part.",
    "(d) (1) If the California Department of Tax and Fee Administration finds that a person’s failure to pay any amount under this part is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person shall be relieved of the collection cost recovery fee provided by this section.",
    "(2) Any person seeking to be relieved of the collection cost recovery fee shall file with the California Department of Tax and Fee Administration a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(e) Subdivision (a) shall be operative with respect to a demand notice for payment which is mailed on or after January 1, 2011.",
    "(f) Collection cost recovery fee revenues shall be deposited in the same manner as revenues derived from any other fee imposed by this part."]
  -- CA:46466@RTC46466.2021432165
  | .ca46466 =>
    ["(a) A collection cost recovery fee shall be imposed on any person that fails to pay an amount of fee, interest, penalty, or other amount due and payable under this part. The collection cost recovery fee shall be in an amount less than or equal to the California Department of Tax and Fee Administration’s costs for collection, as reasonably determined by the California Department of Tax and Fee Administration. The collection cost recovery fee shall be imposed only if the California Department of Tax and Fee Administration has mailed its demand notice, to that person for payment, that advises that continued failure to pay the amount due may result in collection action, including the imposition of a collection cost recovery fee.",
    "(b) Interest shall not accrue with respect to the collection cost recovery fee provided by this section.",
    "(c) The collection cost recovery fee imposed pursuant to this section shall be collected in the same manner as the collection of any other fee imposed by this part.",
    "(d) (1) If the California Department of Tax and Fee Administration finds that a person’s failure to pay any amount under this part is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person shall be relieved of the collection cost recovery fee provided by this section.",
    "(2) Any person seeking to be relieved of the collection cost recovery fee shall file with the California Department of Tax and Fee Administration a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(e) Subdivision (a) shall be operative with respect to a demand notice for payment which is mailed on or after January 1, 2011.",
    "(f) Collection cost recovery fee revenues shall be deposited in the same manner as revenues derived from any other fee imposed by this part."]
  -- CA:50138.8@RTC50138.8.2021432167
  | .ca50138x8 =>
    ["(a) A collection cost recovery fee shall be imposed on any person that fails to pay an amount of fee, interest, penalty, or other amount due and payable under this part. The collection cost recovery fee shall be in an amount less than or equal to the California Department of Tax and Fee Administration’s costs for collection, as reasonably determined by the California Department of Tax and Fee Administration. The collection cost recovery fee shall be imposed only if the California Department of Tax and Fee Administration has mailed its demand notice, to that person for payment, that advises that continued failure to pay the amount due may result in collection action, including the imposition of a collection cost recovery fee.",
    "(b) Interest shall not accrue with respect to the collection cost recovery fee provided by this section.",
    "(c) The collection cost recovery fee imposed pursuant to this section shall be collected in the same manner as the collection of any other fee imposed by this part.",
    "(d) (1) If the California Department of Tax and Fee Administration finds that a person’s failure to pay any amount under this part is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person shall be relieved of the collection cost recovery fee provided by this section.",
    "(2) Any person seeking to be relieved of the collection cost recovery fee shall file with the California Department of Tax and Fee Administration a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(e) Subdivision (a) shall be operative with respect to a demand notice for payment which is mailed on or after January 1, 2011.",
    "(f) Collection cost recovery fee revenues shall be deposited in the same manner as revenues derived from any other fee imposed by this part."]
  -- CA:55211@RTC55211.2021432170
  | .ca55211 =>
    ["(a) A collection cost recovery fee shall be imposed on any person that fails to pay an amount of fee, interest, penalty, or other amount due and payable under this part. The collection cost recovery fee shall be in an amount less than or equal to the California Department of Tax and Fee Administration’s costs for collection, as reasonably determined by the California Department of Tax and Fee Administration. The collection cost recovery fee shall be imposed only if the California Department of Tax and Fee Administration has mailed its demand notice, to that person for payment, that advises that continued failure to pay the amount due may result in collection action, including the imposition of a collection cost recovery fee.",
    "(b) Interest shall not accrue with respect to the collection cost recovery fee provided by this section.",
    "(c) The collection cost recovery fee imposed pursuant to this section shall be collected in the same manner as the collection of any other fee imposed by this part.",
    "(d) (1) If the California Department of Tax and Fee Administration finds that a person’s failure to pay any amount under this part is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person shall be relieved of the collection cost recovery fee provided by this section.",
    "(2) Any person seeking to be relieved of the collection cost recovery fee shall file with the California Department of Tax and Fee Administration a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(e) Subdivision (a) shall be operative with respect to a demand notice for payment which is mailed on or after January 1, 2011.",
    "(f) Collection cost recovery fee revenues shall be deposited in the same manner as revenues derived from any other fee imposed by this part."]
  -- CA:40168@RTC40168.202143241
  | .ca40168 =>
    ["(a) A collection cost recovery fee shall be imposed on any person that fails to pay an amount of surcharge, interest, penalty, or other amount due and payable under this part. The collection cost recovery fee shall be in an amount less than or equal to the California Department of Tax and Fee Administration’s costs for collection, as reasonably determined by the California Department of Tax and Fee Administration. The collection cost recovery fee shall be imposed only if the California Department of Tax and Fee Administration has mailed its demand notice, to that person for payment, that advises that continued failure to pay the amount due may result in collection action, including the imposition of a collection cost recovery fee.",
    "(b) Interest shall not accrue with respect to the collection cost recovery fee provided by this section.",
    "(c) The collection cost recovery fee imposed pursuant to this section shall be collected in the same manner as the collection of any other surcharge imposed by this part.",
    "(d) (1) If the California Department of Tax and Fee Administration finds that a person’s failure to pay any amount under this part is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person shall be relieved of the collection cost recovery fee provided by this section.",
    "(2) Any person seeking to be relieved of the collection cost recovery fee shall file with the California Department of Tax and Fee Administration a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(e) Subdivision (a) shall be operative with respect to a demand notice for payment which is mailed on or after January 1, 2011.",
    "(f) Collection cost recovery fee revenues shall be deposited in the same manner as revenues derived from any other surcharge imposed by this part."]
  -- CA:41127.8@RTC41127.8.2021432127
  | .ca41127x8 =>
    ["(a) A collection cost recovery fee shall be imposed on any person that fails to pay an amount of surcharge, interest, penalty, or other amount due and payable under this part. The collection cost recovery fee shall be in an amount less than or equal to the department’s costs for collection, as reasonably determined by the department. The collection cost recovery fee shall be imposed only if the department has mailed its demand notice, to that person for payment, that advises that continued failure to pay the amount due may result in collection action, including the imposition of a collection cost recovery fee.",
    "(b) Interest shall not accrue with respect to the collection cost recovery fee provided by this section.",
    "(c) The collection cost recovery fee imposed pursuant to this section shall be collected in the same manner as the collection of any other surcharge imposed by this part.",
    "(d) (1) If the department finds that a person’s failure to pay any amount under this part is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person shall be relieved of the collection cost recovery fee provided by this section.",
    "(2) Any person seeking to be relieved of the collection cost recovery fee shall file with the department a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(e) Subdivision (a) shall be operative with respect to a demand notice for payment which is mailed on or after January 1, 2011.",
    "(f) Collection cost recovery fee revenues shall be deposited in the same manner as revenues derived from any other surcharge imposed by this part."]
  -- CA:11534@RTC11534.20107218
  | .ca11534 =>
    ["(a) A collection cost recovery fee shall be imposed on any person that fails to pay an amount of tax, interest, penalty, or other amount due and payable under this part. The collection cost recovery fee shall be in an amount equal to the board’s costs for collection, as reasonably determined by the board. The collection cost recovery fee shall be imposed only if the board has mailed its demand notice, to that person for payment, that advises that continued failure to pay the amount due may result in collection action, including the imposition of a collection cost recovery fee.",
    "(b) Interest shall not accrue with respect to the collection cost recovery fee provided by this section.",
    "(c) The collection cost recovery fee imposed pursuant to this section shall be collected in the same manner as the collection of any other tax imposed by this part.",
    "(d) (1) If the board finds that a person’s failure to pay any amount under this part is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person shall be relieved of the collection cost recovery fee provided by this section.",
    "(2) Any person seeking to be relieved of the collection cost recovery fee shall file with the board a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(e) Subdivision (a) shall be operative with respect to a demand notice for payment which is mailed on or after January 1, 2011.",
    "(f) Collection cost recovery fee revenues shall be deposited in the same manner as revenues derived from any other tax imposed by this part."]
end TaxLaw.StateProcedureConferenceRightsLaw
