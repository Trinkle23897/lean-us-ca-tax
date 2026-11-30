import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.StateProcedureExciseErrorExpenseLaw
open Lean

inductive Code where
  | ca30459x4
  | ca32474
  | ca40214
  | ca41174
  | ca43525
  | ca55335
  | ca60633x1
  | ca9274
  | ca45870
  | ca50156x14
  | ca46625
  | ca32469
  | ca40209
  | ca41169
  | ca8269
  | ca9269
  | ca11657
  | ca30458x9
  | ca38708
  | ca43520
  | ca45865
  | ca46620
  | ca50156x9
  | ca55330
  | ca60630
  | ca32476
  | ca40216
  | ca8277
  | ca9277
  | ca30459x7
  | ca41176
  | ca43527
  | ca45872
  | ca46627
  | ca50156x16
  | ca55337
  | ca60635
  | ca41172
  | ca43523
  | ca9272
  | ca30459x2
  | ca32472
  | ca40212
  | ca45868
  | ca46623
  | ca50156x12
  | ca55333
  | ca60632
  | ca8272
  | ca30283x5
  | ca32256x5
  | ca43158x5
  | ca60212
  | ca8878x5
  | ca45156x5
  | ca50112x4
  | ca55046
  | ca11409
  | ca38455
  | ca40103x5
  | ca41097x5
  | ca46157x5
  | ca7658x1
  | ca45157
  | ca46158
  | ca50112x5
  | ca55045
  | ca32257
  | ca38454
  | ca7657x1
  | ca11408
  | ca30284
  | ca40104
  | ca41098
  | ca43159
  | ca60210
  | ca8879
  | ca30459x6
  | ca60634
  | ca8276
  | ca9276
  | ca19179
  | ca19225
  | ca21015x5
  | ca21015x6
  | ca21012
  | ca21013
  | ca21016
  | ca21017
  | ca21018
  | ca21019
  | ca21020
  | ca21021
  | ca21022
  | ca21028
  | ca19521
  | ca19011
  | ca19011x5
  | ca30192
  | ca40069
  | ca43172
  | ca60252
  | ca8762
  | ca45162
  | ca46162
  | ca50112x9
  | ca55052
  | ca32262
  | ca41062
  | ca7659x92
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .ca30459x4 => "30459.4"
  | .ca32474 => "32474"
  | .ca40214 => "40214"
  | .ca41174 => "41174"
  | .ca43525 => "43525"
  | .ca55335 => "55335"
  | .ca60633x1 => "60633.1"
  | .ca9274 => "9274"
  | .ca45870 => "45870"
  | .ca50156x14 => "50156.14"
  | .ca46625 => "46625"
  | .ca32469 => "32469"
  | .ca40209 => "40209"
  | .ca41169 => "41169"
  | .ca8269 => "8269"
  | .ca9269 => "9269"
  | .ca11657 => "11657"
  | .ca30458x9 => "30458.9"
  | .ca38708 => "38708"
  | .ca43520 => "43520"
  | .ca45865 => "45865"
  | .ca46620 => "46620"
  | .ca50156x9 => "50156.9"
  | .ca55330 => "55330"
  | .ca60630 => "60630"
  | .ca32476 => "32476"
  | .ca40216 => "40216"
  | .ca8277 => "8277"
  | .ca9277 => "9277"
  | .ca30459x7 => "30459.7"
  | .ca41176 => "41176"
  | .ca43527 => "43527"
  | .ca45872 => "45872"
  | .ca46627 => "46627"
  | .ca50156x16 => "50156.16"
  | .ca55337 => "55337"
  | .ca60635 => "60635"
  | .ca41172 => "41172"
  | .ca43523 => "43523"
  | .ca9272 => "9272"
  | .ca30459x2 => "30459.2"
  | .ca32472 => "32472"
  | .ca40212 => "40212"
  | .ca45868 => "45868"
  | .ca46623 => "46623"
  | .ca50156x12 => "50156.12"
  | .ca55333 => "55333"
  | .ca60632 => "60632"
  | .ca8272 => "8272"
  | .ca30283x5 => "30283.5"
  | .ca32256x5 => "32256.5"
  | .ca43158x5 => "43158.5"
  | .ca60212 => "60212"
  | .ca8878x5 => "8878.5"
  | .ca45156x5 => "45156.5"
  | .ca50112x4 => "50112.4"
  | .ca55046 => "55046"
  | .ca11409 => "11409"
  | .ca38455 => "38455"
  | .ca40103x5 => "40103.5"
  | .ca41097x5 => "41097.5"
  | .ca46157x5 => "46157.5"
  | .ca7658x1 => "7658.1"
  | .ca45157 => "45157"
  | .ca46158 => "46158"
  | .ca50112x5 => "50112.5"
  | .ca55045 => "55045"
  | .ca32257 => "32257"
  | .ca38454 => "38454"
  | .ca7657x1 => "7657.1"
  | .ca11408 => "11408"
  | .ca30284 => "30284"
  | .ca40104 => "40104"
  | .ca41098 => "41098"
  | .ca43159 => "43159"
  | .ca60210 => "60210"
  | .ca8879 => "8879"
  | .ca30459x6 => "30459.6"
  | .ca60634 => "60634"
  | .ca8276 => "8276"
  | .ca9276 => "9276"
  | .ca19179 => "19179"
  | .ca19225 => "19225"
  | .ca21015x5 => "21015.5"
  | .ca21015x6 => "21015.6"
  | .ca21012 => "21012"
  | .ca21013 => "21013"
  | .ca21016 => "21016"
  | .ca21017 => "21017"
  | .ca21018 => "21018"
  | .ca21019 => "21019"
  | .ca21020 => "21020"
  | .ca21021 => "21021"
  | .ca21022 => "21022"
  | .ca21028 => "21028"
  | .ca19521 => "19521"
  | .ca19011 => "19011"
  | .ca19011x5 => "19011.5"
  | .ca30192 => "30192"
  | .ca40069 => "40069"
  | .ca43172 => "43172"
  | .ca60252 => "60252"
  | .ca8762 => "8762"
  | .ca45162 => "45162"
  | .ca46162 => "46162"
  | .ca50112x9 => "50112.9"
  | .ca55052 => "55052"
  | .ca32262 => "32262"
  | .ca41062 => "41062"
  | .ca7659x92 => "7659.92"

def Code.words : Code → List String
  -- CA:30459.4@RTC30459.4.20132533
  | .ca30459x4 =>
    ["(a) A taxpayer may file a claim with the board for reimbursement of bank charges and any other reasonable third-party check charge fees incurred by the taxpayer as the direct result of an erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action by the board. Bank and third-party charges include a financial institution’s or third party’s customary charge for complying with the levy or notice to withhold instructions and reasonable charges for overdrafts that are a direct consequence of the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action. The charges are those paid by the taxpayer and not waived or reimbursed by the financial institution or third party. Each claimant applying for reimbursement shall file a claim with the board that shall be in a form as may be prescribed by the board. In order for the board to grant a claim, the board shall determine that both of the following conditions have been satisfied:",
    "(1) The erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action was caused by board error.",
    "(2) Prior to the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action, the taxpayer responded to all contacts by the board and provided the board with any requested information or documentation sufficient to establish the taxpayer’s position. This provision may be waived by the board for reasonable cause.",
    "(b) Claims pursuant to this section shall be filed within 90 days from the date the bank and third-party charges were incurred by the taxpayer. Within 30 days from the date the claim is received, the board shall respond to the claim. If the board denies the claim, the taxpayer shall be notified in writing of the reason or reasons for the denial of the claim."]
  -- CA:32474@RTC32474.20132534
  | .ca32474 =>
    ["(a) A taxpayer may file a claim with the board for reimbursement of bank charges and any other reasonable third-party check charge fees incurred by the taxpayer as the direct result of an erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action by the board. Bank and third-party charges include a financial institution’s or third party’s customary charge for complying with the levy or notice to withhold instructions and reasonable charges for overdrafts that are a direct consequence of the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action. The charges are those paid by the taxpayer and not waived or reimbursed by the financial institution or third party. Each claimant applying for reimbursement shall file a claim with the board that shall be in a form as may be prescribed by the board. In order for the board to grant a claim, the board shall determine that both of the following conditions have been satisfied:",
    "(1) The erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action was caused by board error.",
    "(2) Prior to the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action, the taxpayer responded to all contacts by the board and provided the board with any requested information or documentation sufficient to establish the taxpayer’s position. This provision may be waived by the board for reasonable cause.",
    "(b) Claims pursuant to this section shall be filed within 90 days from the date the bank and third-party charges were incurred by the taxpayer. Within 30 days from the date the claim is received, the board shall respond to the claim. If the board denies the claim, the taxpayer shall be notified in writing of the reason or reasons for the denial of the claim."]
  -- CA:40214@RTC40214.20132535
  | .ca40214 =>
    ["(a) A taxpayer may file a claim with the board for reimbursement of bank charges and any other reasonable third-party check charge fees incurred by the taxpayer as the direct result of an erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action by the board. Bank and third-party charges include a financial institution’s or third party’s customary charge for complying with the levy or notice to withhold instructions and reasonable charges for overdrafts that are a direct consequence of the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action. The charges are those paid by the taxpayer and not waived or reimbursed by the financial institution or third party. Each claimant applying for reimbursement shall file a claim with the board that shall be in a form as may be prescribed by the board. In order for the board to grant a claim, the board shall determine that both of the following conditions have been satisfied:",
    "(1) The erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action was caused by board error.",
    "(2) Prior to the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action, the taxpayer responded to all contacts by the board and provided the board with any requested information or documentation sufficient to establish the taxpayer’s position. This provision may be waived by the board for reasonable cause.",
    "(b) Claims pursuant to this section shall be filed within 90 days from the date the bank and third-party charges were incurred by the taxpayer. Within 30 days from the date the claim is received, the board shall respond to the claim. If the board denies the claim, the taxpayer shall be notified in writing of the reason or reasons for the denial of the claim."]
  -- CA:41174@RTC41174.2021432150
  | .ca41174 =>
    ["(a) A taxpayer may file a claim with the department for reimbursement of bank charges and any other reasonable third-party check charge fees incurred by the taxpayer as the direct result of an erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action by the department. Bank and third-party charges include a financial institution’s or third party’s customary charge for complying with the levy or notice to withhold instructions and reasonable charges for overdrafts that are a direct consequence of the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action. The charges are those paid by the taxpayer and not waived or reimbursed by the financial institution or third party. Each claimant applying for reimbursement shall file a claim with the department that shall be in a form as may be prescribed by the department. In order for the department to grant a claim, the department shall determine that both of the following conditions have been satisfied:",
    "(1) The erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action was caused by department error.",
    "(2) Prior to the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action, the taxpayer responded to all contacts by the department and provided the department with any requested information or documentation sufficient to establish the taxpayer’s position. This provision may be waived by the department for reasonable cause.",
    "(b) Claims pursuant to this section shall be filed within 90 days from the date the bank and third-party charges were incurred by the taxpayer. Within 30 days from the date the claim is received, the department shall respond to the claim. If the department denies the claim, the taxpayer shall be notified in writing of the reason or reasons for the denial of the claim."]
  -- CA:43525@RTC43525.20132537
  | .ca43525 =>
    ["(a) A taxpayer may file a claim with the board for reimbursement of bank charges and any other reasonable third-party check charge fees incurred by the taxpayer as the direct result of an erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action by the board. Bank and third-party charges include a financial institution’s or third party’s customary charge for complying with the levy or notice to withhold instructions and reasonable charges for overdrafts that are a direct consequence of the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action. The charges are those paid by the taxpayer and not waived or reimbursed by the financial institution or third party. Each claimant applying for reimbursement shall file a claim with the board that shall be in a form as may be prescribed by the board. In order for the board to grant a claim, the board shall determine that both of the following conditions have been satisfied:",
    "(1) The erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action was caused by board error.",
    "(2) Prior to the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action, the taxpayer responded to all contacts by the board and provided the board with any requested information or documentation sufficient to establish the taxpayer’s position. This provision may be waived by the board for reasonable cause.",
    "(b) Claims pursuant to this section shall be filed within 90 days from the date the bank and third-party charges were incurred by the taxpayer. Within 30 days from the date the claim is received, the board shall respond to the claim. If the board denies the claim, the taxpayer shall be notified in writing of the reason or reasons for the denial of the claim."]
  -- CA:55335@RTC55335.201325311
  | .ca55335 =>
    ["(a) A taxpayer may file a claim with the board for reimbursement of bank charges and any other reasonable third-party check charge fees incurred by the taxpayer as the direct result of an erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action by the board. Bank and third-party charges include a financial institution’s or third party’s customary charge for complying with the levy or notice to withhold instructions and reasonable charges for overdrafts that are a direct consequence of the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action. The charges are those paid by the taxpayer and not waived or reimbursed by the financial institution or third party. Each claimant applying for reimbursement shall file a claim with the board that shall be in a form as may be prescribed by the board. In order for the board to grant a claim, the board shall determine that both of the following conditions have been satisfied:",
    "(1) The erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action was caused by board error.",
    "(2) Prior to the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action, the taxpayer responded to all contacts by the board and provided the board with any requested information or documentation sufficient to establish the taxpayer’s position. This provision may be waived by the board for reasonable cause.",
    "(b) Claims pursuant to this section shall be filed within 90 days from the date the bank and third-party charges were incurred by the taxpayer. Within 30 days from the date the claim is received, the board shall respond to the claim. If the board denies the claim, the taxpayer shall be notified in writing of the reason or reasons for the denial of the claim."]
  -- CA:60633.1@RTC60633.1.201325312
  | .ca60633x1 =>
    ["(a) A taxpayer may file a claim with the board for reimbursement of bank charges and any other reasonable third-party check charge fees incurred by the taxpayer as the direct result of an erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action by the board. Bank and third-party charges include a financial institution’s or third party’s customary charge for complying with the levy or notice to withhold instructions and reasonable charges for overdrafts that are a direct consequence of the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action. The charges are those paid by the taxpayer and not waived or reimbursed by the financial institution or third party. Each claimant applying for reimbursement shall file a claim with the board that shall be in a form as may be prescribed by the board. In order for the board to grant a claim, the board shall determine that both of the following conditions have been satisfied:",
    "(1) The erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action was caused by board error.",
    "(2) Prior to the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action, the taxpayer responded to all contacts by the board and provided the board with any requested information or documentation sufficient to establish the taxpayer’s position. This provision may be waived by the board for reasonable cause.",
    "(b) Claims pursuant to this section shall be filed within 90 days from the date the bank and third-party charges were incurred by the taxpayer. Within 30 days from the date the claim is received, the board shall respond to the claim. If the board denies the claim, the taxpayer shall be notified in writing of the reason or reasons for the denial of the claim."]
  -- CA:9274@RTC9274.20132532
  | .ca9274 =>
    ["(a) A taxpayer may file a claim with the board for reimbursement of bank charges and any other reasonable third-party check charge fees incurred by the taxpayer as the direct result of an erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action by the board. Bank and third-party charges include a financial institution’s or third party’s customary charge for complying with the levy or notice to withhold instructions and reasonable charges for overdrafts that are a direct consequence of the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action. The charges are those paid by the taxpayer and not waived or reimbursed by the financial institution or third party. Each claimant applying for reimbursement shall file a claim with the board that shall be in a form as may be prescribed by the board. In order for the board to grant a claim, the board shall determine that both of the following conditions have been satisfied:",
    "(1) The erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action was caused by board error.",
    "(2) Prior to the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action, the taxpayer responded to all contacts by the board and provided the board with any requested information or documentation sufficient to establish the taxpayer’s position. This provision may be waived by the board for reasonable cause.",
    "(b) Claims pursuant to this section shall be filed within 90 days from the date the bank and third-party charges were incurred by the taxpayer. Within 30 days from the date the claim is received, the board shall respond to the claim. If the board denies the claim, the taxpayer shall be notified in writing of the reason or reasons for the denial of the claim."]
  -- CA:45870@RTC45870.20132538
  | .ca45870 =>
    ["(a) A feepayer may file a claim with the board for reimbursement of bank charges and any other reasonable third-party check charge fees incurred by the feepayer as the direct result of an erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action by the board. Bank and third-party charges include a financial institution’s or third party’s customary charge for complying with the levy or notice to withhold instructions and reasonable charges for overdrafts that are a direct consequence of the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action. The charges are those paid by the feepayer and not waived or reimbursed by the financial institution or third party. Each claimant applying for reimbursement shall file a claim with the board that shall be in a form as may be prescribed by the board. In order for the board to grant a claim, the board shall determine that both of the following conditions have been satisfied:",
    "(1) The erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action was caused by board error.",
    "(2) Prior to the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action, the feepayer responded to all contacts by the board and provided the board with any requested information or documentation sufficient to establish the feepayer’s position. This provision may be waived by the board for reasonable cause.",
    "(b) Claims pursuant to this section shall be filed within 90 days from the date the bank and third-party charges were incurred by the feepayer. Within 30 days from the date the claim is received, the board shall respond to the claim. If the board denies the claim, the feepayer shall be notified in writing of the reason or reasons for the denial of the claim."]
  -- CA:50156.14@RTC50156.14.201325310
  | .ca50156x14 =>
    ["(a) A feepayer may file a claim with the board for reimbursement of bank charges and any other reasonable third-party check charge fees incurred by the feepayer as the direct result of an erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action by the board. Bank and third-party charges include a financial institution’s or third party’s customary charge for complying with the levy or notice to withhold instructions and reasonable charges for overdrafts that are a direct consequence of the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action. The charges are those paid by the feepayer and not waived or reimbursed by the financial institution or third party. Each claimant applying for reimbursement shall file a claim with the board that shall be in a form as may be prescribed by the board. In order for the board to grant a claim, the board shall determine that both of the following conditions have been satisfied:",
    "(1) The erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action was caused by board error.",
    "(2) Prior to the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action, the feepayer responded to all contacts by the board and provided the board with any requested information or documentation sufficient to establish the feepayer’s position. This provision may be waived by the board for reasonable cause.",
    "(b) Claims pursuant to this section shall be filed within 90 days from the date the bank and third-party charges were incurred by the feepayer. Within 30 days from the date the claim is received, the board shall respond to the claim. If the board denies the claim, the feepayer shall be notified in writing of the reason or reasons for the denial of the claim."]
  -- CA:46625@RTC46625.20132539
  | .ca46625 =>
    ["(a) A feepayer may file a claim with the board for reimbursement of bank charges and any other reasonable third-party check charge fees that are incurred by the feepayer as the direct result of an erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action by the board. Bank and third-party charges include a financial institution’s or third party’s customary charge for complying with either a levy or instructions in a notice to withhold, and reasonable charges for overdrafts that are a direct consequence of the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action. Bank charges include only those charges that are paid by the feepayer and not waived or reimbursed by the financial institution or third party. Each claimant applying for reimbursement pursuant to this section shall file a claim with the board that shall be in the form as may be prescribed by the board. The board shall not grant a claim unless it determines that both of the following conditions have been satisfied:",
    "(1) The erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action was caused by board error.",
    "(2) Prior to the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action, the feepayer responded to all contacts by the board and provided the board with any requested information or documentation sufficient to establish the feepayer’s position. This provision may be waived by the board for reasonable cause.",
    "(b) Claims pursuant to this section shall be filed within 90 days from the date the bank and third-party charges were incurred by the feepayer. The board shall respond to a claim filed pursuant to this section within 30 days of receipt. If the board denies a claim, the feepayer shall be notified in writing of the reason or reasons for denial."]
  -- CA:32469@RTC32469.2000105237
  | .ca32469 =>
    ["(a) Every taxpayer is entitled to be reimbursed for any reasonable fees and expenses related to a hearing before the board if all of the following conditions are met:",
    "(1) The taxpayer files a claim for the fee and expenses with the board within one year of the date the decision of the board becomes final.",
    "(2) The board, in its sole discretion, finds that the action taken by the board staff was unreasonable.",
    "(3) The board decides that the taxpayer be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the board in its sole discretion.",
    "(b) To determine whether the board staff has been unreasonable, the board shall consider whether the board staff has established that its position was substantially justified.",
    "(c) The amount of reimbursed fees and expenses shall be limited to the following:",
    "(1) Fees and expenses incurred after the date of the notice of determination, jeopardy determination, or a claim for refund.",
    "(2) If the board finds that the staff was unreasonable with respect to certain issues but reasonable with respect to other issues, the amount of reimbursed fees and expenses shall be limited to those that relate to the issues where the staff was unreasonable.",
    "(d) Any proposed award by the board pursuant to subdivision (a) shall be available as a public record for at least 10 days prior to the effective date of the award.",
    "(e) The amendments to this section by the act adding this subdivision shall be operative for claims filed on or after January 1, 2000."]
  -- CA:40209@RTC40209.2000105247
  | .ca40209 =>
    ["(a) Every taxpayer is entitled to be reimbursed for any reasonable fees and expenses related to a hearing before the board if all of the following conditions are met:",
    "(1) The taxpayer files a claim for the fee and expenses with the board within one year of the date the decision of the board becomes final.",
    "(2) The board, in its sole discretion, finds that the action taken by the board staff was unreasonable.",
    "(3) The board decides that the taxpayer be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the board in its sole discretion.",
    "(b) To determine whether the board staff has been unreasonable, the board shall consider whether the board staff has established that its position was substantially justified.",
    "(c) The amount of reimbursed fees and expenses shall be limited to the following:",
    "(1) Fees and expenses incurred after the date of the notice of determination, jeopardy determination, or a claim for refund.",
    "(2) If the board finds that the staff was unreasonable with respect to certain issues but reasonable with respect to other issues, the amount of reimbursed fees and expenses shall be limited to those that relate to the issues where the staff was unreasonable.",
    "(d) Any proposed award by the board pursuant to subdivision (a) shall be available as a public record for at least 10 days prior to the effective date of the award.",
    "(e) The amendments to this section by the act adding this subdivision shall be operative for claims filed on or after January 1, 2000."]
  -- CA:41169@RTC41169.2021432147
  | .ca41169 =>
    ["(a) Every taxpayer is entitled to be reimbursed for any reasonable fees and expenses related to a hearing before the department if all of the following conditions are met:",
    "(1) The taxpayer files a claim for the fee and expenses with the department within one year of the date the decision of the department becomes final.",
    "(2) The department, in its sole discretion, finds that the action taken by the department staff was unreasonable.",
    "(3) The department decides that the taxpayer be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the department in its sole discretion.",
    "(b) To determine whether the department staff has been unreasonable, the department shall consider whether the department staff has established that its position was substantially justified.",
    "(c) The amount of reimbursed fees and expenses shall be limited to the following:",
    "(1) Fees and expenses incurred after the date of the notice of determination, jeopardy determination, or a claim for refund.",
    "(2) If the department finds that the staff was unreasonable with respect to certain issues but reasonable with respect to other issues, the amount of reimbursed fees and expenses shall be limited to those that relate to the issues where the staff was unreasonable.",
    "(d) Any proposed award by the department pursuant to subdivision (a) shall be available as a public record for at least 10 days prior to the effective date of the award.",
    "(e) The amendments to this section by the act adding this subdivision shall be operative for claims filed on or after January 1, 2000."]
  -- CA:8269@RTC8269.2000105211
  | .ca8269 =>
    ["(a) Every taxpayer is entitled to be reimbursed for any reasonable fees and expenses related to a hearing before the board if all of the following conditions are met:",
    "(1) The taxpayer files a claim for the fee and expenses with the board within one year of the date the decision of the board becomes final.",
    "(2) The board, in its sole discretion, finds that the action taken by the board staff was unreasonable.",
    "(3) The board decides that the taxpayer be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the board in its sole discretion.",
    "(b) To determine whether the board staff has been unreasonable, the board shall consider whether the board staff has established that its position was substantially justified.",
    "(c) The amount of reimbursed fees and expenses shall be limited to the following:",
    "(1) Fees and expenses incurred after the date of the notice of determination, jeopardy determination, or a claim for refund.",
    "(2) If the board finds that the staff was unreasonable with respect to certain issues but reasonable with respect to other issues, the amount of reimbursed fees and expenses shall be limited to those that relate to the issues where the staff was unreasonable.",
    "(d) Any proposed award by the board pursuant to subdivision (a) shall be available as a public record for at least 10 days prior to the effective date of the award.",
    "(e) The amendments to this section by the act adding this subdivision shall be operative for claims filed on or after January 1, 2000."]
  -- CA:9269@RTC9269.2000105219
  | .ca9269 =>
    ["(a) Every taxpayer is entitled to be reimbursed for any reasonable fees and expenses related to a hearing before the board if all of the following conditions are met:",
    "(1) The taxpayer files a claim for the fee and expenses with the board within one year of the date the decision of the board becomes final.",
    "(2) The board, in its sole discretion, finds that the action taken by the board staff was unreasonable.",
    "(3) The board decides that the taxpayer be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the board in its sole discretion.",
    "(b) To determine whether the board staff has been unreasonable, the board shall consider whether the board staff has established that its position was substantially justified.",
    "(c) The amount of reimbursed fees and expenses shall be limited to the following:",
    "(1) Fees and expenses incurred after the date of the notice of determination, jeopardy determination, or a claim for refund.",
    "(2) If the board finds that the staff was unreasonable with respect to certain issues but reasonable with respect to other issues, the amount of reimbursed fees and expenses shall be limited to those that relate to the issues where the staff was unreasonable.",
    "(d) Any proposed award by the board pursuant to subdivision (a) shall be available as a public record for at least 10 days prior to the effective date of the award.",
    "(e) The amendments to this section by the act adding this subdivision shall be operative for claims filed on or after January 1, 2000."]
  -- CA:11657@RTC11657.2000105221.7
  | .ca11657 =>
    ["(a) Every taxpayer is entitled to be reimbursed for any reasonable fees and expenses related to a hearing before the board if all of the following conditions are met:",
    "(1) The taxpayer files a claim for the fee and expenses with the board within one year of the date the decision of the board becomes final.",
    "(2) The board, in its sole discretion, finds that the action taken by the board staff was unreasonable.",
    "(3) The board decides that the taxpayer be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the board in its sole discretion.",
    "(b) To determine whether the board staff has been unreasonable, the board shall consider whether the board staff has established that its position was substantially justified.",
    "(c) The amount of reimbursed fees and expenses shall be limited to the following:",
    "(1) Fees and expenses incurred after the date of the notice of determination, jeopardy determination, or denial of a claim for refund.",
    "(2) If the board finds that the staff was unreasonable with respect to certain issues but reasonable with respect to other issues, the amount of reimbursed fees and expenses shall be limited to those which relate to the issues where the staff was unreasonable.",
    "(d) Any proposed award by the board pursuant to this section shall be available as a public record for at least 10 days prior to the effective date of the award.",
    "(e) The amendments to this section by the act adding this subdivision shall be operative for claims filed on or after January 1, 2001."]
  -- CA:30458.9@RTC30458.9.2000105229
  | .ca30458x9 =>
    ["(a) Every taxpayer is entitled to be reimbursed for any reasonable fees and expenses related to a hearing before the board if all of the following conditions are met:",
    "(1) The taxpayer files a claim for the fees and expenses with the board within one year of the date the decision of the board becomes final.",
    "(2) The board, in its sole discretion, finds that the action taken by the board staff was unreasonable.",
    "(3) The board decides that the taxpayer be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the board in its sole discretion.",
    "(b) To determine whether the board staff has been unreasonable, the board shall consider whether the board staff has established that its position was substantially justified.",
    "(c) The amount of reimbursed fees and expenses shall be limited to the following:",
    "(1) Fees and expenses incurred after the date of the notice of determination, jeopardy determination, or a claim for refund.",
    "(2) If the board finds that the staff was unreasonable with respect to certain issues but reasonable with respect to other issues, the amount of reimbursed fees and expenses shall be limited to those that relate to the issues where the state was unreasonable.",
    "(d) Any proposed award by the board pursuant to subdivision (a) shall be available as a public record for at least 10 days prior to the effective date of the award.",
    "(e) The amendments to this section by the act adding this subdivision shall be operative for claims filed on or after January 1, 2000."]
  -- CA:38708@RTC38708.2000105239.5
  | .ca38708 =>
    ["(a) Every taxpayer is entitled to be reimbursed for any reasonable fees and expenses related to a hearing before the board if all of the following conditions are met:",
    "(1) The taxpayer files a claim for the fee and expenses with the board within one year of the date the decision of the board becomes final.",
    "(2) The board, in its sole discretion, finds that the action taken by the board staff was unreasonable.",
    "(3) The board decides that the taxpayer be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the board in its sole discretion.",
    "(b) To determine whether the board staff has been unreasonable, the board shall consider whether the board staff has established that its position was substantially justified.",
    "(c) The amount of reimbursed fees and expenses shall be limited to the following:",
    "(1) Fees and expenses incurred after the date of the notice of determination, jeopardy determination, or denial of a claim for refund.",
    "(2) If the board finds that the staff was unreasonable with respect to certain issues but reasonable with respect to other issues, the amount of reimbursed fees and expenses shall be limited to those which relate to the issues where the staff was unreasonable.",
    "(d) Any proposed award by the board pursuant to this section shall be available as a public record for at least 10 days prior to the effective date of the award.",
    "(e) This section shall be operative for claims filed on or after January 1, 2001."]
  -- CA:43520@RTC43520.2000105263
  | .ca43520 =>
    ["(a) Every taxpayer is entitled to be reimbursed for any reasonable fees and expenses related to a hearing before the board if all of the following conditions are met:",
    "(1) The taxpayer files a claim for the fees and expenses with the board within one year of the date the decision of the board becomes final.",
    "(2) The board, in its sole discretion, finds that the action taken by the board staff was unreasonable.",
    "(3) The board decides that the taxpayer be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the board in its sole discretion.",
    "(b) To determine whether the board staff has been unreasonable, the board shall consider whether the board staff has established that its position was substantially justified.",
    "(c) The amount of reimbursed fees and expenses shall be limited to the following:",
    "(1) Fees and expenses incurred after the date of the notice of determination, jeopardy determination, or a claim for refund.",
    "(2) If the board finds that the staff was unreasonable with respect to certain issues but reasonable with respect to other issues, the amount of reimbursed fees and expenses shall be limited to those that relate to the issues where the staff was unreasonable.",
    "(d) Any proposed award by the board pursuant to subdivision (a) shall be available as a public record for at least 10 days prior to the effective date of the award.",
    "(e) The amendments to this section by the act adding this subdivision shall be operative for claims filed on or after January 1, 2000."]
  -- CA:45865@RTC45865.2000105271
  | .ca45865 =>
    ["(a) Every fee payer is entitled to be reimbursed for any reasonable fees and expenses related to a hearing before the board if all of the following conditions are met:",
    "(1) The fee payer files a claim for the fee and expenses with the board within one year of the date the decision of the board becomes final.",
    "(2) The board, in its sole discretion, finds that the action taken by the board staff was unreasonable.",
    "(3) The board decides that the fee payer be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the board in its sole discretion.",
    "(b) To determine whether the board staff has been unreasonable, the board shall consider whether the board staff has established that its position was substantially justified.",
    "(c) The amount of reimbursed fees and expenses shall be limited to the following:",
    "(1) Fees and expenses incurred after the date of the notice of determination, jeopardy determination, or a claim for refund.",
    "(2) If the board finds that the staff was unreasonable with respect to certain issues but reasonable with respect to other issues, the amount of reimbursed fees and expenses shall be limited to those that relate to the issues where the staff was unreasonable.",
    "(d) Any proposed award by the board pursuant to subdivision (a) shall be available as a public record for at least 10 days prior to the effective date of the award.",
    "(e) The amendments to this section by the act adding this subdivision shall be operative for claims filed on or after January 1, 2000."]
  -- CA:46620@RTC46620.2000105279
  | .ca46620 =>
    ["(a) Every fee payer is entitled to be reimbursed for any reasonable fees and expenses related to a hearing before the board if all of the following conditions are met:",
    "(1) The fee payer files a claim for the fee and expenses with the board within one year of the date the decision of the board becomes final.",
    "(2) The board, in its sole discretion, finds that the action taken by the board staff was unreasonable.",
    "(3) The board decides that the fee payer be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the board in its sole discretion.",
    "(b) To determine whether the board staff has been unreasonable, the board shall consider whether the board staff has established that its position was substantially justified.",
    "(c) The amount of reimbursed fees and expenses shall be limited to the following:",
    "(1) Fees and expenses incurred after the date of the notice of determination, jeopardy determination, or a claim for refund.",
    "(2) If the board finds that the staff was unreasonable with respect to certain issues but reasonable with respect to other issues, the amount of reimbursed fees and expenses shall be limited to those that relate to the issues where the staff was unreasonable.",
    "(d) Any proposed award by the board pursuant to this section shall be available as a public record for at least 10 days prior to the effective date of the award.",
    "(e) The amendments to this section by the act adding this subdivision shall be operative for claims filed on or after January 1, 2000."]
  -- CA:50156.9@RTC50156.9.2000105287
  | .ca50156x9 =>
    ["(a) Every fee payer is entitled to be reimbursed for any reasonable fees and expenses related to a hearing before the board if all of the following conditions are met:",
    "(1) The fee payer files a claim for the fee and expenses with the board within one year of the date the decision of the board becomes final.",
    "(2) The board, in its sole discretion, finds that the action taken by the board staff was unreasonable.",
    "(3) The board decides that the fee payer be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the board in its sole discretion.",
    "(b) To determine whether the board staff has been unreasonable, the board shall consider whether the board staff has established that its position was substantially justified.",
    "(c) The amount of reimbursed fees and expenses shall be limited to the following:",
    "(1) Fees and expenses incurred after the date of the notice of determination, jeopardy determination, or a claim for refunds.",
    "(2) If the board finds that the staff was unreasonable with respect to certain issues but reasonable with respect to other issues, the amount of reimbursed fees and expenses shall be limited to those that relate to the issues where the staff was unreasonable.",
    "(d) Any proposed award by the board pursuant to subdivision (a) shall be available as a public record for at least 10 days prior to the effective date of the award.",
    "(e) The amendments to this section by the act adding this subdivision shall be operative for claims filed on or after January 1, 2000."]
  -- CA:55330@RTC55330.2000105295
  | .ca55330 =>
    ["(a) Every taxpayer is entitled to be reimbursed for any reasonable fees and expenses related to a hearing before the board if all of the following conditions are met:",
    "(1) The taxpayer files a claim for the fees and expenses with the board within one year of the date the decision of the board becomes final.",
    "(2) The board, in its sole discretion, finds that the action taken by the board staff was unreasonable.",
    "(3) The board decides that the taxpayer be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the board in its sole discretion.",
    "(b) To determine whether the board staff has been unreasonable, the board shall consider whether the board staff has established that its position was substantially justified.",
    "(c) The amount of reimbursed fees and expenses shall be limited to the following:",
    "(1) Fees and expenses incurred after the date of the notice of determination, jeopardy determination, or a claim for refund.",
    "(2) If the board finds that the staff was unreasonable with respect to certain issues but reasonable with respect to other issues, the amount of reimbursed fees and expenses shall be limited to those that relate to the issues where the staff was found unreasonable.",
    "(d) Any proposed award by the board pursuant to this section shall be available as a public record for at least 10 days prior to the effective date of the award.",
    "(e) The amendments to this section by the act adding this subdivision shall be operative for claims filed on or after January 1, 2000."]
  -- CA:60630@RTC60630.20001052103
  | .ca60630 =>
    ["(a) Every taxpayer is entitled to be reimbursed for any reasonable fees and expenses related to a hearing before the board if all of the following conditions are met:",
    "(1) The taxpayer files a claim for the fee and expenses with the board within one year of the date the decision of the board becomes final.",
    "(2) The board, in its sole discretion, finds that the action taken by the board staff was unreasonable.",
    "(3) The board decides that the taxpayer shall be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the board in its sole discretion.",
    "(b) To determine whether the board staff has been unreasonable, the board shall consider whether the board staff has established that its position was substantially justified.",
    "(c) The amount of reimbursed fees and expenses shall be limited to the following:",
    "(1) Fees and expenses incurred after the date of the notice of determination, jeopardy determination, or a claim for refund.",
    "(2) If the board finds that the staff was unreasonable with respect to certain issues but reasonable with respect to other issues, the amount of reimbursed fees and expenses shall be limited to those that relate to the issues where the staff was unreasonable.",
    "(d) The board’s proposed award under this section shall be available as a public record for at least 10 days prior to the effective date of the award.",
    "(e) The amendments to this section by the act adding this subdivision shall be operative for claims filed on or after January 1, 2000."]
  -- CA:32476@RTC32476.19924388
  | .ca32476 =>
    ["(a) If any officer or employee of the board recklessly disregards board-published procedures, a taxpayer aggrieved by that action or omission may bring an action for damages against the State of California in superior court.",
    "(b) In any action brought under subdivision (a), upon finding of liability on the part of the State of California, the state shall be liable to the plaintiff in an amount equal to the sum of all of the following:",
    "(1) Actual and direct monetary damages sustained by the plaintiff as a result of the actions or omissions.",
    "(2) Reasonable litigation costs including any of the following:",
    "(A) Reasonable court costs.",
    "(B) Prevailing market rates for the kind or quality of services furnished in connection with any of the following:",
    "(i) The reasonable expenses of expert witnesses in connection with the civil proceeding, except that no expert witness shall be compensated at a rate in excess of the highest rate of compensation for expert witnesses paid by the State of California.",
    "(ii) The reasonable cost of any study, analysis, engineering report, test, or project that is found by the court to be necessary for the preparation of the party’s case.",
    "(iii) Reasonable fees paid or incurred for the services of attorneys in connection with the civil proceeding, except that those fees shall not be in excess of seventy-five dollars ($75) per hour unless the court determines that an increase in the cost of living or a special factor, such as the limited availability of qualified attorneys for the proceeding, justifies a higher rate.",
    "(c) In the awarding of damages under subdivision (b), the court shall take into consideration the negligence or omissions, if any, on the part of the plaintiff which contributed to the damages.",
    "(d) Whenever it appears to the court that the taxpayer’s position in the proceeding brought under subdivision (a) is frivolous, the court may impose a penalty against the plaintiff in an amount not to exceed ten thousand dollars ($10,000). A penalty so imposed shall be paid upon notice and demand from the board and shall be collected as a tax imposed under this part."]
  -- CA:40216@RTC40216.19924389
  | .ca40216 =>
    ["(a) If any officer or employee of the board recklessly disregards board-published procedures, a taxpayer aggrieved by that action or omission may bring an action for damages against the State of California in superior court.",
    "(b) In any action brought under subdivision (a), upon finding of liability on the part of the State of California, the state shall be liable to the plaintiff in an amount equal to the sum of all of the following:",
    "(1) Actual and direct monetary damages sustained by the plaintiff as a result of the actions or omissions.",
    "(2) Reasonable litigation costs including any of the following:",
    "(A) Reasonable court costs.",
    "(B) Prevailing market rates for the kind or quality of services furnished in connection with any of the following:",
    "(i) The reasonable expenses of expert witnesses in connection with the civil proceeding, except that no expert witness shall be compensated at a rate in excess of the highest rate of compensation for expert witnesses paid by the State of California.",
    "(ii) The reasonable cost of any study, analysis, engineering report, test, or project that is found by the court to be necessary for the preparation of the party’s case.",
    "(iii) Reasonable fees paid or incurred for the services of attorneys in connection with the civil proceeding, except that those fees shall not be in excess of seventy-five dollars ($75) per hour unless the court determines that an increase in the cost of living or a special factor, such as the limited availability of qualified attorneys for the proceeding, justifies a higher rate.",
    "(c) In the awarding of damages under subdivision (b), the court shall take into consideration the negligence or omissions, if any, on the part of the plaintiff which contributed to the damages.",
    "(d) Whenever it appears to the court that the taxpayer’s position in the proceeding brought under subdivision (a) is frivolous, the court may impose a penalty against the plaintiff in an amount not to exceed ten thousand dollars ($10,000). A penalty so imposed shall be paid upon notice and demand from the board and shall be collected as a tax imposed under this part."]
  -- CA:8277@RTC8277.19924382
  | .ca8277 =>
    ["(a) If any officer or employee of the board recklessly disregards board-published procedures, a taxpayer aggrieved by that action or omission may bring an action for damages against the State of California in superior court.",
    "(b) In any action brought under subdivision (a), upon finding of liability on the part of the State of California, the state shall be liable to the plaintiff in an amount equal to the sum of all of the following:",
    "(1) Actual and direct monetary damages sustained by the plaintiff as a result of the actions or omissions.",
    "(2) Reasonable litigation costs including any of the following:",
    "(A) Reasonable court costs.",
    "(B) Prevailing market rates for the kind or quality of services furnished in connection with any of the following:",
    "(i) The reasonable expenses of expert witnesses in connection with the civil proceeding, except that no expert witness shall be compensated at a rate in excess of the highest rate of compensation for expert witnesses paid by the State of California.",
    "(ii) The reasonable cost of any study, analysis, engineering report, test, or project that is found by the court to be necessary for the preparation of the party’s case.",
    "(iii) Reasonable fees paid or incurred for the services of attorneys in connection with the civil proceeding, except that those fees shall not be in excess of seventy-five dollars ($75) per hour unless the court determines that an increase in the cost of living or a special factor, such as the limited availability of qualified attorneys for the proceeding, justifies a higher rate.",
    "(c) In the awarding of damages under subdivision (b), the court shall take into consideration the negligence or omissions, if any, on the part of the plaintiff which contributed to the damages.",
    "(d) Whenever it appears to the court that the taxpayer’s position in the proceeding brought under subdivision (a) is frivolous, the court may impose a penalty against the plaintiff in an amount not to exceed ten thousand dollars ($10,000). A penalty so imposed shall be paid upon notice and demand from the board and shall be collected as a tax imposed under this part."]
  -- CA:9277@RTC9277.19924384
  | .ca9277 =>
    ["(a) If any officer or employee of the board recklessly disregards board-published procedures, a taxpayer aggrieved by that action or omission may bring an action for damages against the State of California in superior court.",
    "(b) In any action brought under subdivision (a), upon finding of liability on the part of the State of California, the state shall be liable to the plaintiff in an amount equal to the sum of all of the following:",
    "(1) Actual and direct monetary damages sustained by the plaintiff as a result of the actions or omissions.",
    "(2) Reasonable litigation costs including any of the following:",
    "(A) Reasonable court costs.",
    "(B) Prevailing market rates for the kind or quality of services furnished in connection with any of the following:",
    "(i) The reasonable expenses of expert witnesses in connection with the civil proceeding, except that no expert witness shall be compensated at a rate in excess of the highest rate of compensation for expert witnesses paid by the State of California.",
    "(ii) The reasonable cost of any study, analysis, engineering report, test, or project that is found by the court to be necessary for the preparation of the party’s case.",
    "(iii) Reasonable fees paid or incurred for the services of attorneys in connection with the civil proceeding, except that those fees shall not be in excess of seventy-five dollars ($75) per hour unless the court determines that an increase in the cost of living or a special factor, such as the limited availability of qualified attorneys for the proceeding, justifies a higher rate.",
    "(c) In the awarding of damages under subdivision (b), the court shall take into consideration the negligence or omissions, if any, on the part of the plaintiff which contributed to the damages.",
    "(d) Whenever it appears to the court that the taxpayer’s position in the proceeding brought under subdivision (a) is frivolous, the court may impose a penalty against the plaintiff in an amount not to exceed ten thousand dollars ($10,000). A penalty so imposed shall be paid upon notice and demand from the board and shall be collected as a tax imposed under this part."]
  -- CA:30459.7@RTC30459.7.19924386
  | .ca30459x7 =>
    ["(a) If any officer or employee of the board recklessly disregards board-published procedures, a taxpayer aggrieved by that action or omission may bring an action for damages against the State of California in superior court.",
    "(b) In any action brought under subdivision (a), upon finding of liability on the part of the State of California, the state shall be liable to the plaintiff in an amount equal to the sum of all of the following:",
    "(1) Actual and direct monetary damages sustained by the plaintiff as a result of the actions or omissions.",
    "(2) Reasonable litigation costs including any of the following:",
    "(A) Reasonable court costs.",
    "(B) Prevailing market rates for the kind or quality of services furnished in connection with any of the following:",
    "(i) The reasonable expenses of expert witnesses in connection with the civil proceeding, except that no expert witness shall be compensated at a rate in excess of the highest rate of compensation for expert witnesses paid by the State of California.",
    "(ii) The reasonable cost of any study, analysis, engineering report, test, or project that is found by the court to be necessary for the preparation of the party’s case.",
    "(iii) Reasonable fees paid or incurred for the services of attorneys in connection with the civil proceeding, except that those fees shall not be in excess of seventy-five dollars ($75) per hour unless the court determines that an increase in the cost of living or a special factor, such as the limited availability of qualified attorneys for the proceeding, justifies a higher rate.",
    "(c) In the awarding of damages under subdivision (b), the court shall take into consideration the negligence or omissions, if any, on the part of the plaintiff which contributed to the damages.",
    "(d) Whenever it appears to the court that the taxpayer’s position in the proceeding brought under subdivision (a) is frivolous, the court may impose a penalty against the plaintiff in an amount not to exceed ten thousand dollars ($10,000). A penalty so imposed shall be paid upon a notice and demand from the board and shall be collected as a tax imposed under this part."]
  -- CA:41176@RTC41176.2021432152
  | .ca41176 =>
    ["(a) If any officer or employee of the department recklessly disregards department-published procedures, a taxpayer aggrieved by that action or omission may bring an action for damages against the state in superior court.",
    "(b) In any action brought under subdivision (a), upon finding of liability on the part of the state, the state shall be liable to the plaintiff in an amount equal to the sum of all of the following:",
    "(1) Actual and direct monetary damages sustained by the plaintiff as a result of the actions or omissions.",
    "(2) Reasonable litigation costs, including any of the following:",
    "(A) Reasonable court costs.",
    "(B) Prevailing market rates for the kind or quality of services furnished in connection with any of the following:",
    "(i) The reasonable expenses of expert witnesses in connection with the civil proceeding, except that no expert witness shall be compensated at a rate in excess of the highest rate of compensation for expert witnesses paid by the state.",
    "(ii) The reasonable cost of any study, analysis, engineering report, test, or project that is found by the court to be necessary for the preparation of the party’s case.",
    "(iii) Reasonable fees paid or incurred for the services of attorneys in connection with the civil proceeding, except that those fees shall not be in excess of seventy-five dollars ($75) per hour unless the court determines that an increase in the cost of living or a special factor, including the limited availability of qualified attorneys for the proceeding, justifies a higher rate.",
    "(c) In the awarding of damages under subdivision (b), the court shall take into consideration the negligence or omissions, if any, on the part of the plaintiff that contributed to the damages.",
    "(d) Whenever it appears to the court that the taxpayer’s position in the proceeding brought under subdivision (a) is frivolous, the court may impose a penalty against the plaintiff in an amount not to exceed ten thousand dollars ($10,000). A penalty so imposed shall be paid upon notice and demand from the department and shall be collected as a surcharge imposed under this part."]
  -- CA:43527@RTC43527.199243812
  | .ca43527 =>
    ["(a) If any officer or employee of the board recklessly disregards board-published procedures, a taxpayer aggrieved by that action or omission may bring an action for damages against the State of California in superior court.",
    "(b) In any action brought under subdivision (a), upon finding of liability on the part of the State of California, the state shall be liable to the plaintiff in an amount equal to the sum of all of the following:",
    "(1) Actual and direct monetary damages sustained by the plaintiff as a result of the actions or omissions.",
    "(2) Reasonable litigation costs including any of the following:",
    "(A) Reasonable court costs.",
    "(B) Prevailing market rates for the kind or quality of services furnished in connection with any of the following:",
    "(i) The reasonable expenses of expert witnesses in connection with the civil proceedings, except that no expert witness shall be compensated at a rate in excess of the highest rate of compensation for expert witnesses paid by the State of California.",
    "(ii) The reasonable cost of any study, analysis, engineering report, test, or project that is found by the court to be necessary for the preparation of the party’s case.",
    "(iii) Reasonable fees paid or incurred for the services of attorneys in connection with the civil proceeding, except that those fees shall not be in excess of seventy-five dollars ($75) per hour unless the court determines that an increase in the cost of living or a special factor, such as the limited availability of qualified attorneys for the proceeding, justifies a higher rate.",
    "(c) In the awarding of damages under subdivision (b), the court shall take into consideration the negligence or omissions, if any, on the part of the plaintiff which contributed to the damages.",
    "(d) Whenever it appears to the court that the taxpayer’s position in the proceeding brought under subdivision (a) is frivolous, the court may impose a penalty against the plaintiff in an amount not to exceed ten thousand dollars ($10,000). A penalty so imposed shall be paid upon notice and demand from the board and shall be collected as a tax imposed under this part."]
  -- CA:45872@RTC45872.2006538634
  | .ca45872 =>
    ["(a) If any officer or employee of the board recklessly disregards board-published procedures, a fee payer aggrieved by that action or omission may bring an action for damages against the State of California in superior court.",
    "(b) In any action brought under subdivision (a), upon finding of liability on the part of the State of California, the state shall be liable to the plaintiff in an amount equal to the sum of all of the following:",
    "(1) Actual and direct monetary damages sustained by the plaintiff as a result of the actions or omissions.",
    "(2) Reasonable litigation costs, including any of the following:",
    "(A) Reasonable court costs.",
    "(B) Prevailing market rates for the kind or quality of services furnished in connection with any of the following:",
    "(i) The reasonable expenses of expert witnesses in connection with the civil proceeding, except that no expert witness shall be compensated at a rate in excess of the highest rate of compensation for expert witnesses paid by the State of California.",
    "(ii) The reasonable cost of any study, analysis, engineering report, test, or project that is found by the court to be necessary for the preparation of the party’s case.",
    "(iii) Reasonable fees paid or incurred for the services of attorneys in connection with the civil proceeding, except that those fees shall not be in excess of seventy-five dollars ($75) per hour unless the court determines that an increase in the cost of living or a special factor, such as the limited availability of qualified attorneys for the proceeding, justifies a higher rate.",
    "(c) In the awarding of damages under subdivision (b), the court shall take into consideration the negligence or omissions, if any, on the part of the plaintiff that contributed to the damages.",
    "(d) Whenever it appears to the court that the fee payer’s position in the proceeding brought under subdivision (a) is frivolous, the court may impose a penalty against the plaintiff in an amount not to exceed ten thousand dollars ($10,000). A penalty so imposed shall be paid upon notice and demand from the board and shall be collected as a tax imposed under this part."]
  -- CA:46627@RTC46627.199549733
  | .ca46627 =>
    ["(a) If any officer or employee of the board recklessly disregards board-published procedures, a feepayer aggrieved by that action or omission may bring an action for damages against the State of California in superior court.",
    "(b) In any action brought under subdivision (a), upon finding of liability on the part of the State of California, the state shall be liable to the plaintiff in an amount equal to the sum of all of the following:",
    "(1) Actual and direct monetary damages sustained by the plaintiff as a result of the actions or omissions.",
    "(2) Reasonable litigation costs including any of the following:",
    "(A) Reasonable court costs.",
    "(B) Based on prevailing market rates for the kind or quality of services furnished in connection with any of the following:",
    "(i) The reasonable expenses of expert witnesses in connection with the civil proceeding, except that no expert witness shall be compensated at a rate in excess of the highest rate of compensation for expert witnesses paid by the State of California.",
    "(ii) The reasonable cost of any study, analysis, engineering report, test, or project that is found by the court to be necessary for the preparation of the party’s case.",
    "(iii) Reasonable fees paid or incurred for the services of attorneys in connection with the civil proceeding, except that those fees shall not be in excess of seventy-five dollars ($75) per hour unless the court determines that an increase in the cost of living or a special factor, such as the limited availability of qualified attorneys for the proceeding, justifies a higher rate.",
    "(c) In the awarding of damages under subdivision (b), the court shall take into consideration the negligence or omissions, if any, on the part of the plaintiff which contributed to the damages.",
    "(d) Whenever it appears to the court that the feepayer’s position in the proceeding brought under subdivision (a) is frivolous, the court may impose a penalty against the plaintiff in an amount not to exceed ten thousand dollars ($10,000). A penalty so imposed shall be paid upon notice and demand from the board and shall be collected as a fee imposed under this part."]
  -- CA:50156.16@RTC50156.16.1993589181
  | .ca50156x16 =>
    ["(a) If any officer or employee of the board recklessly disregards board-published procedures, a fee payer aggrieved by that action or omission may bring an action for damages against the State of California in superior court.",
    "(b) In any action brought under subdivision (a), upon finding of liability on the part of the State of California, the state shall be liable to the plaintiff in an amount equal to the sum of all of the following:",
    "(1) Actual and direct monetary damages sustained by the plaintiff as a result of the actions or omissions.",
    "(2) Reasonable litigation costs including any of the following:",
    "(A) Reasonable court costs.",
    "(B) Prevailing market rates for the kind or quality of services furnished in connection with any of the following:",
    "(i) The reasonable expenses of expert witnesses in connection with the civil proceeding, except that no expert witness shall be compensated at a rate in excess of the highest rate of compensation for expert witnesses paid by the State of California.",
    "(ii) The reasonable cost of any study, analysis, engineering report, test, or project that is found by the court to be necessary for the preparation of the party’s case.",
    "(iii) Reasonable fees paid or incurred for the services of attorneys in connection with the civil proceeding, except that those fees shall not be in excess of seventy-five dollars ($75) per hour unless the court determines that an increase in the cost of living or a special factor, such as the limited availability of qualified attorneys for the proceeding, justifies a higher rate.",
    "(c) In the awarding of damages under subdivision (b), the court shall take into consideration the negligence or omissions, if any, on the part of the plaintiff that contributed to the damages.",
    "(d) Whenever it appears to the court that the fee payer’s position in the proceeding brought under subdivision (a) is frivolous, the court may impose a penalty against the plaintiff in an amount not to exceed ten thousand dollars ($10,000). A penalty so imposed shall be paid upon notice and demand from the board and shall be collected as a tax imposed under this part."]
  -- CA:55337@RTC55337.2004183335
  | .ca55337 =>
    ["(a) If any officer or employee of the board recklessly disregards board-published procedures, a taxpayer aggrieved by that action or omission may bring an action for damages against the State of California in superior court.",
    "(b) In any action brought under subdivision (a), upon finding of liability on the part of the State of California, the state shall be liable to the plaintiff in an amount equal to the sum of all of the following:",
    "(1) Actual and direct monetary damages sustained by the plaintiff as a result of the actions or omissions.",
    "(2) Reasonable litigation costs, including any of the following:",
    "(A) Reasonable court costs.",
    "(B) Prevailing market rates for the kind or quality of services furnished in connection with any of the following:",
    "(i) The reasonable expenses of expert witnesses in connection with the civil proceedings, except that no expert witness shall be compensated at a rate in excess of the highest rate of compensation for expert witnesses paid by the State of California.",
    "(ii) The reasonable cost of any study, analysis, engineering report, test, or project that is found by the court to be necessary for the preparation of the party’s case.",
    "(iii) Reasonable fees paid or incurred for the services of attorneys in connection with the civil proceeding, except that those fees shall not be in excess of seventy-five dollars ($75) per hour unless the court determines that an increase in the cost of living or a special factor, such as the limited availability of qualified attorneys for the proceeding, justifies a higher rate.",
    "(c) In the awarding of damages under subdivision (b), the court shall take into consideration the negligence or omissions, if any, on the part of the plaintiff which contributed to the damages.",
    "(d) Whenever it appears to the court that the taxpayer’s position in the proceeding brought under subdivision (a) is frivolous, the court may impose a penalty against the plaintiff in an amount not to exceed ten thousand dollars ($10,000). A penalty so imposed shall be paid upon notice and demand from the board and shall be collected as a tax imposed under this part."]
  -- CA:60635@RTC60635.199491217
  | .ca60635 =>
    ["(a) If any officer or employee of the board recklessly disregards board-published procedures, a taxpayer aggrieved by that action or omission may bring an action for damages against the State of California in superior court.",
    "(b) In any action brought under subdivision (a), upon finding of liability on the part of the State of California, the state shall be liable to the plaintiff in an amount equal to the sum of all of the following:",
    "(1) Actual and direct monetary damages sustained by the plaintiff as a result of the actions or omissions.",
    "(2) Reasonable litigation costs, including any of the following:",
    "(A) Reasonable court costs.",
    "(B) Prevailing market rates for the kind or quality of services furnished in connection with any of the following:",
    "(i) The reasonable expenses of expert witnesses in connection with the civil proceeding, except that no expert witness shall be compensated at a rate in excess of the highest rate of compensation for expert witnesses paid by the State of California.",
    "(ii) The reasonable cost of any study, analysis, engineering report, test, or project that is found by the court to be necessary for the preparation of the party’s case.",
    "(iii) Reasonable fees paid or incurred for the services of attorneys in connection with the civil proceeding, except that those fees shall not be in excess of seventy-five dollars ($75) per hour unless the court determines that an increase in the cost of living or a special factor, such as the limited availability of qualified attorneys for the proceeding, justifies a higher rate.",
    "(c) In the awarding of damages under subdivision (b), the court shall take into consideration the negligence or omissions, if any, on the part of the plaintiff which contributed to the damages.",
    "(d) Whenever it appears to the court that the taxpayer’s position in the proceeding brought under subdivision (a) is frivolous, the court may impose a penalty against the plaintiff in an amount not to exceed ten thousand dollars ($10,000). A penalty so imposed shall be paid upon notice and demand from the board and shall be collected as a tax imposed under this part."]
  -- CA:41172@RTC41172.20181816
  | .ca41172 =>
    ["(a) The California Department of Tax and Fee Administration shall release any levy or notice to withhold issued pursuant to this part on any property in the event that the expense of the sale process exceeds the liability for which the levy is made.",
    "(b) (1) (A) The Taxpayers’ Rights Advocate may order the release of any levy or notice to withhold issued pursuant to this part or, within 90 days from the receipt of funds pursuant to a levy or notice to withhold, order the return of any amount up to two thousand three hundred dollars ($2,300) of moneys received, upon his or her finding that the levy or notice to withhold threatens the health or welfare of the taxpayer or his or her spouse and dependents or family.",
    "(B) The amount the Taxpayers’ Rights Advocate may return to each taxpayer subject to a levy or notice to withhold, is limited to two thousand three hundred dollars ($2,300), or the adjusted amount as specified in paragraph (2), in any monthly period.",
    "(C) The Taxpayers’ Rights Advocate may order amounts returned in the case of a seizure of property as a result of a jeopardy determination, subject to the amounts set or adjusted pursuant to this section and if the ultimate collection of the amount due is no longer in jeopardy.",
    "(2) (A) The California Department of Tax and Fee Administration shall adjust the two-thousand-three-hundred-dollar ($2,300) amount specified in paragraph (1) as follows:",
    "(i) On or before March 1, 2016, and on or before March 1 each year thereafter, the California Department of Tax and Fee Administration shall multiply the amount applicable for the current fiscal year by the inflation factor adjustment calculated based on the percentage change in the Consumer Price Index, as recorded by the California Department of Industrial Relations for the most recent year available, and the formula set forth in paragraph (2) of subdivision (h) of Section 17041. The resulting amount will be the applicable amount for the succeeding fiscal year only when the applicable amount computed is equal to or exceeds a new operative threshold, as defined in subparagraph (B).",
    "(ii) When the applicable amount equals or exceeds an operative threshold specified in subparagraph (B), the resulting applicable amount, rounded to the nearest multiple of one hundred dollars ($100), shall be operative for purposes of paragraph (1) beginning July 1 of the succeeding fiscal year.",
    "(B) For purposes of this paragraph, “operative threshold” means an amount that exceeds by at least one hundred dollars ($100) the greater of either the amount specified in paragraph (1) or the amount computed pursuant to subparagraph (A) as the operative adjustment to the amount specified in paragraph (1).",
    "(c) The California Department of Tax and Fee Administration shall not sell any seized property until it has first notified the taxpayer in writing of the exemptions from levy under Chapter 4 (commencing with Section 703.010) of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure.",
    "(d) Except as provided in subparagraph (C) of paragraph (1) of subdivision (b), this section shall not apply to the seizure of any property as a result of a jeopardy determination."]
  -- CA:43523@RTC43523.20181817
  | .ca43523 =>
    ["(a) The California Department of Tax and Fee Administration shall release any levy or notice to withhold issued pursuant to this part on any property in the event that the expense of the sale process exceeds the liability for which the levy is made.",
    "(b) (1) (A) The Taxpayers’ Rights Advocate may order the release of any levy or notice to withhold issued pursuant to this part or, within 90 days from the receipt of funds pursuant to a levy or notice to withhold, order the return of any amount up to two thousand three hundred dollars ($2,300) of moneys received, upon his or her finding that the levy or notice to withhold threatens the health or welfare of the taxpayer or his or her spouse and dependents or family.",
    "(B) The amount the Taxpayers’ Rights Advocate may return to each taxpayer subject to a levy or notice to withhold, is limited to two thousand three hundred dollars ($2,300), or the adjusted amount as specified in paragraph (2), in any monthly period.",
    "(C) The Taxpayers’ Rights Advocate may order amounts returned in the case of a seizure of property as a result of a jeopardy determination, subject to the amounts set or adjusted pursuant to this section and if the ultimate collection of the amount due is no longer in jeopardy.",
    "(2) (A) The California Department of Tax and Fee Administration shall adjust the two-thousand-three-hundred-dollar ($2,300) amount specified in paragraph (1) as follows:",
    "(i) On or before March 1, 2016, and on or before March 1 each year thereafter, the California Department of Tax and Fee Administration shall multiply the amount applicable for the current fiscal year by the inflation factor adjustment calculated based on the percentage change in the Consumer Price Index, as recorded by the California Department of Industrial Relations for the most recent year available, and the formula set forth in paragraph (2) of subdivision (h) of Section 17041. The resulting amount will be the applicable amount for the succeeding fiscal year only when the applicable amount computed is equal to or exceeds a new operative threshold, as defined in subparagraph (B).",
    "(ii) When the applicable amount equals or exceeds an operative threshold specified in subparagraph (B), the resulting applicable amount, rounded to the nearest multiple of one hundred dollars ($100), shall be operative for purposes of paragraph (1) beginning July 1 of the succeeding fiscal year.",
    "(B) For purposes of this paragraph, “operative threshold” means an amount that exceeds by at least one hundred dollars ($100) the greater of either the amount specified in paragraph (1) or the amount computed pursuant to subparagraph (A) as the operative adjustment to the amount specified in paragraph (1).",
    "(c) The California Department of Tax and Fee Administration shall not sell any seized property until it has first notified the taxpayer in writing of the exemptions from levy under Chapter 4 (commencing with Section 703.010) of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure.",
    "(d) Except as provided in subparagraph (C) of paragraph (1) of subdivision (b), this section shall not apply to the seizure of any property as a result of a jeopardy determination."]
  -- CA:9272@RTC9272.20181812
  | .ca9272 =>
    ["(a) The California Department of Tax and Fee Administration shall release any levy or notice to withhold issued pursuant to this part on any property in the event that the expense of the sale process exceeds the liability for which the levy is made.",
    "(b) (1) (A) The Taxpayers’ Rights Advocate may order the release of any levy or notice to withhold issued pursuant to this part or, within 90 days from the receipt of funds pursuant to a levy or notice to withhold, order the return of any amount up to two thousand three hundred dollars ($2,300) of moneys received, upon his or her finding that the levy or notice to withhold threatens the health or welfare of the taxpayer or his or her spouse and dependents or family.",
    "(B) The amount the Taxpayers’ Rights Advocate may return to each taxpayer subject to a levy or notice to withhold, is limited to two thousand three hundred dollars ($2,300), or the adjusted amount as specified in paragraph (2), in any monthly period.",
    "(C) The Taxpayers’ Rights Advocate may order amounts returned in the case of a seizure of property as a result of a jeopardy determination, subject to the amounts set or adjusted pursuant to this section and if the ultimate collection of the amount due is no longer in jeopardy.",
    "(2) (A) The California Department of Tax and Fee Administration shall adjust the two-thousand-three-hundred-dollar ($2,300) amount specified in paragraph (1) as follows:",
    "(i) On or before March 1, 2016, and on or before March 1 each year thereafter, the California Department of Tax and Fee Administration shall multiply the amount applicable for the current fiscal year by the inflation factor adjustment calculated based on the percentage change in the Consumer Price Index, as recorded by the California Department of Industrial Relations for the most recent year available, and the formula set forth in paragraph (2) of subdivision (h) of Section 17041. The resulting amount will be the applicable amount for the succeeding fiscal year only when the applicable amount computed is equal to or exceeds a new operative threshold, as defined in subparagraph (B).",
    "(ii) When the applicable amount equals or exceeds an operative threshold specified in subparagraph (B), the resulting applicable amount, rounded to the nearest multiple of one hundred dollars ($100), shall be operative for purposes of paragraph (1) beginning July 1 of the succeeding fiscal year.",
    "(B) For purposes of this paragraph, “operative threshold” means an amount that exceeds by at least one hundred dollars ($100) the greater of either the amount specified in paragraph (1) or the amount computed pursuant to subparagraph (A) as the operative adjustment to the amount specified in paragraph (1).",
    "(c) The California Department of Tax and Fee Administration shall not sell any seized property until it has first notified the taxpayer in writing of the exemptions from levy under Chapter 4 (commencing with Section 703.010) of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure.",
    "(d) Except as provided in subparagraph (C) of paragraph (1) of subdivision (b), this section shall not apply to the seizure of any property as a result of a jeopardy determination."]
  -- CA:30459.2@RTC30459.2.2019497262
  | .ca30459x2 =>
    ["(a) The California Department of Tax and Fee Administration shall release any levy or notice to withhold issued pursuant to this part on any property in the event that the expense of the sale process exceeds the liability for which the levy is made.",
    "(b) (1) (A) The Taxpayers’ Rights Advocate may order the release of any levy or notice to withhold issued pursuant to this part or, within 90 days from the receipt of funds pursuant to a levy or notice to withhold, order the return of any amount up to two thousand three hundred dollars ($2,300) of moneys received, upon the Taxpayers’ Rights Advocate’s finding that the levy or notice to withhold threatens the health or welfare of the taxpayer or the taxpayer’s spouse and dependents or family.",
    "(B) The amount the Taxpayers’ Rights Advocate may return to each taxpayer subject to a levy or notice to withhold, is limited to two thousand three hundred dollars ($2,300), or the adjusted amount as specified in paragraph (2), in any monthly period.",
    "(C) The Taxpayers’ Rights Advocate may order amounts returned in the case of a seizure of property as a result of a jeopardy determination, subject to the amounts set or adjusted pursuant to this section and if the ultimate collection of the amount due is no longer in jeopardy.",
    "(2) (A) The California Department of Tax and Fee Administration shall adjust the two-thousand-three-hundred-dollar ($2,300) amount specified in paragraph (1) as follows:",
    "(i) On or before March 1, 2016, and on or before March 1 each year thereafter, the California Department of Tax and Fee Administration shall multiply the amount applicable for the current fiscal year by the inflation factor adjustment calculated based on the percentage change in the Consumer Price Index, as recorded by the California Department of Industrial Relations for the most recent year available, and the formula set forth in paragraph (2) of subdivision (h) of Section 17041. The resulting amount will be the applicable amount for the succeeding fiscal year only when the applicable amount computed is equal to or exceeds a new operative threshold, as defined in subparagraph (B).",
    "(ii) When the applicable amount equals or exceeds an operative threshold specified in subparagraph (B), the resulting applicable amount, rounded to the nearest multiple of one hundred dollars ($100), shall be operative for purposes of paragraph (1) beginning July 1 of the succeeding fiscal year.",
    "(B) For purposes of this paragraph, “operative threshold” means an amount that exceeds by at least one hundred dollars ($100) the greater of either the amount specified in paragraph (1) or the amount computed pursuant to subparagraph (A) as the operative adjustment to the amount specified in paragraph (1).",
    "(c) The California Department of Tax and Fee Administration shall not sell any seized property until it has first notified the taxpayer in writing of the exemptions from levy under Chapter 4 (commencing with Section 703.010) of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure.",
    "(d) Except as provided in subparagraph (C) of paragraph (1) of subdivision (b), this section does not apply to the seizure of any property as a result of a jeopardy determination."]
  -- CA:32472@RTC32472.20181814
  | .ca32472 =>
    ["(a) The State Board of Equalization shall release any levy or notice to withhold issued pursuant to this part on any property in the event that the expense of the sale process exceeds the liability for which the levy is made.",
    "(b) (1) (A) The Taxpayers’ Rights Advocate may order the release of any levy or notice to withhold issued pursuant to this part or, within 90 days from the receipt of funds pursuant to a levy or notice to withhold, order the return of any amount up to two thousand three hundred dollars ($2,300) of moneys received, upon his or her finding that the levy or notice to withhold threatens the health or welfare of the taxpayer or his or her spouse and dependents or family.",
    "(B) The amount the Taxpayers’ Rights Advocate may return to each taxpayer subject to a levy or notice to withhold, is limited to two thousand three hundred dollars ($2,300), or the adjusted amount as specified in paragraph (2), in any monthly period.",
    "(C) The Taxpayers’ Rights Advocate may order amounts returned in the case of a seizure of property as a result of a jeopardy determination, subject to the amounts set or adjusted pursuant to this section and if the ultimate collection of the amount due is no longer in jeopardy.",
    "(2) (A) The State Board of Equalization shall adjust the two-thousand-three-hundred-dollar ($2,300) amount specified in paragraph (1) as follows:",
    "(i) On or before March 1, 2016, and on or before March 1 each year thereafter, the State Board of Equalization shall multiply the amount applicable for the current fiscal year by the inflation factor adjustment calculated based on the percentage change in the Consumer Price Index, as recorded by the California Department of Industrial Relations for the most recent year available, and the formula set forth in paragraph (2) of subdivision (h) of Section 17041. The resulting amount will be the applicable amount for the succeeding fiscal year only when the applicable amount computed is equal to or exceeds a new operative threshold, as defined in subparagraph (B).",
    "(ii) When the applicable amount equals or exceeds an operative threshold specified in subparagraph (B), the resulting applicable amount, rounded to the nearest multiple of one hundred dollars ($100), shall be operative for purposes of paragraph (1) beginning July 1 of the succeeding fiscal year.",
    "(B) For purposes of this paragraph, “operative threshold” means an amount that exceeds by at least one hundred dollars ($100) the greater of either the amount specified in paragraph (1) or the amount computed pursuant to subparagraph (A) as the operative adjustment to the amount specified in paragraph (1).",
    "(c) The State Board of Equalization shall not sell any seized property until it has first notified the taxpayer in writing of the exemptions from levy under Chapter 4 (commencing with Section 703.010) of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure.",
    "(d) Except as provided in subparagraph (C) of paragraph (1) of subdivision (b), this section shall not apply to the seizure of any property as a result of a jeopardy determination."]
  -- CA:40212@RTC40212.20181815
  | .ca40212 =>
    ["(a) The California Department of Tax and Fee Administration shall release any levy or notice to withhold issued pursuant to this part on any property in the event that the expense of the sale process exceeds the liability for which the levy is made.",
    "(b) (1) (A) The Taxpayers’ Rights Advocate may order the release of any levy or notice to withhold issued pursuant to this part or, within 90 days from the receipt of funds pursuant to a levy or notice to withhold, order the return of any amount up to two thousand three hundred dollars ($2,300) of moneys received, upon his or her finding that the levy or notice to withhold threatens the health or welfare of the taxpayer or his or her spouse and dependents or family.",
    "(B) The amount the Taxpayers’ Rights Advocate may return to each taxpayer subject to a levy or notice to withhold, is limited to two thousand three hundred dollars ($2,300), or the adjusted amount as specified in paragraph (2), in any monthly period.",
    "(C) The Taxpayers’ Rights Advocate may order amounts returned in the case of a seizure of property as a result of a jeopardy determination, subject to the amounts set or adjusted pursuant to this section and if the ultimate collection of the amount due is no longer in jeopardy.",
    "(2) (A) The California Department of Tax and Fee Administration shall adjust the two-thousand-three-hundred-dollar ($2,300) amount specified in paragraph (1) as follows:",
    "(i) On or before March 1, 2016, and on or before March 1 each year thereafter, the California Department of Tax and Fee Administration shall multiply the amount applicable for the current fiscal year by the inflation factor adjustment calculated based on the percentage change in the Consumer Price Index, as recorded by the California Department of Industrial Relations for the most recent year available, and the formula set forth in paragraph (2) of subdivision (h) of Section 17041. The resulting amount will be the applicable amount for the succeeding fiscal year only when the applicable amount computed is equal to or exceeds a new operative threshold, as defined in subparagraph (B).",
    "(ii) When the applicable amount equals or exceeds an operative threshold specified in subparagraph (B), the resulting applicable amount, rounded to the nearest multiple of one hundred dollars ($100), shall be operative for purposes of paragraph (1) beginning July 1 of the succeeding fiscal year.",
    "(B) For purposes of this paragraph, “operative threshold” means an amount that exceeds by at least one hundred dollars ($100) the greater of either the amount specified in paragraph (1) or the amount computed pursuant to subparagraph (A) as the operative adjustment to the amount specified in paragraph (1).",
    "(c) The California Department of Tax and Fee Administration shall not sell any seized property until it first has notified the taxpayer in writing of the exemptions from levy under Chapter 4 (commencing with Section 703.010) of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure.",
    "(d) Except as provided in subparagraph (C) of paragraph (1) of subdivision (b), this section shall not apply to the seizure of any property as a result of a jeopardy determination."]
  -- CA:45868@RTC45868.20181818
  | .ca45868 =>
    ["(a) The California Department of Tax and Fee Administration shall release any levy or notice to withhold issued pursuant to this part on any property in the event that the expense of the sale process exceeds the liability for which the levy is made.",
    "(b) (1) (A) The Taxpayers’ Rights Advocate may order the release of any levy or notice to withhold issued pursuant to this part or, within 90 days from the receipt of funds pursuant to a levy or notice to withhold, order the return of any amount up to two thousand three hundred dollars ($2,300) of moneys received, upon his or her finding that the levy or notice to withhold threatens the health or welfare of the feepayer or his or her spouse and dependents or family.",
    "(B) The amount the Taxpayers’ Rights Advocate may return to each taxpayer subject to a levy or notice to withhold, is limited to two thousand three hundred dollars ($2,300), or the adjusted amount as specified in paragraph (2), in any monthly period.",
    "(C) The Taxpayers’ Rights Advocate may order amounts returned in the case of a seizure of property as a result of a jeopardy determination, subject to the amounts set or adjusted pursuant to this section and if the ultimate collection of the amount due is no longer in jeopardy.",
    "(2) (A) The California Department of Tax and Fee Administration shall adjust the two-thousand-three-hundred-dollar ($2,300) amount specified in paragraph (1) as follows:",
    "(i) On or before March 1, 2016, and on or before March 1 each year thereafter, the California Department of Tax and Fee Administration shall multiply the amount applicable for the current fiscal year by the inflation factor adjustment calculated based on the percentage change in the Consumer Price Index, as recorded by the California Department of Industrial Relations for the most recent year available, and the formula set forth in paragraph (2) of subdivision (h) of Section 17041. The resulting amount will be the applicable amount for the succeeding fiscal year only when the applicable amount computed is equal to or exceeds a new operative threshold, as defined in subparagraph (B).",
    "(ii) When the applicable amount equals or exceeds an operative threshold specified in subparagraph (B), the resulting applicable amount, rounded to the nearest multiple of one hundred dollars ($100), shall be operative for purposes of paragraph (1) beginning July 1 of the succeeding fiscal year.",
    "(B) For purposes of this paragraph, “operative threshold” means an amount that exceeds by at least one hundred dollars ($100) the greater of either the amount specified in paragraph (1) or the amount computed pursuant to subparagraph (A) as the operative adjustment to the amount specified in paragraph (1).",
    "(c) The California Department of Tax and Fee Administration shall not sell any seized property until it has first notified the feepayer in writing of the exemptions from levy under Chapter 4 (commencing with Section 703.010) of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure.",
    "(d) Except as provided in subparagraph (C) of paragraph (1) of subdivision (b), this section shall not apply to the seizure of any property as a result of a jeopardy determination."]
  -- CA:46623@RTC46623.20181819
  | .ca46623 =>
    ["(a) The California Department of Tax and Fee Administration shall release any levy or notice to withhold issued pursuant to this part on any property in the event the expense of the sale process exceeds the liability for which the levy is made.",
    "(b) (1) (A) The Taxpayers’ Rights Advocate may order the release of any levy or notice to withhold issued pursuant to this part or, within 90 days from the receipt of the funds pursuant to a levy or the notice to withhold, may order the return of any amount up to two thousand three hundred dollars ($2,300) of moneys received, upon his or her finding that the levy or notice to withhold threatens the health or welfare of the feepayer or his or her spouse and dependents.",
    "(B) The amount the Taxpayers’ Rights Advocate may return to each taxpayer subject to a levy or notice to withhold, is limited to two thousand three hundred dollars ($2,300), or the adjusted amount as specified in paragraph (2), in any monthly period.",
    "(C) The Taxpayers’ Rights Advocate may order amounts returned in the case of a seizure of property as a result of a jeopardy determination, subject to the amounts set or adjusted pursuant to this section and if the ultimate collection of the amount due is no longer in jeopardy.",
    "(2) (A) The California Department of Tax and Fee Administration shall adjust the two-thousand-three-hundred-dollar ($2,300) amount specified in paragraph (1) as follows:",
    "(i) On or before March 1, 2016, and on or before March 1 each year thereafter, the California Department of Tax and Fee Administration shall multiply the amount applicable for the current fiscal year by the inflation factor adjustment calculated based on the percentage change in the Consumer Price Index, as recorded by the California Department of Industrial Relations for the most recent year available, and the formula set forth in paragraph (2) of subdivision (h) of Section 17041. The resulting amount will be the applicable amount for the succeeding fiscal year only when the applicable amount computed is equal to or exceeds a new operative threshold, as defined in subparagraph (B).",
    "(ii) When the applicable amount equals or exceeds an operative threshold specified in subparagraph (B), the resulting applicable amount, rounded to the nearest multiple of one hundred dollars ($100), shall be operative for purposes of paragraph (1) beginning July 1 of the succeeding fiscal year.",
    "(B) For purposes of this paragraph, “operative threshold” means an amount that exceeds by at least one hundred dollars ($100) the greater of either the amount specified in paragraph (1) or the amount computed pursuant to subparagraph (A) as the operative adjustment to the amount specified in paragraph (1).",
    "(c) The California Department of Tax and Fee Administration shall not sell any seized property until it has first notified the taxpayer in writing of the exemptions from levy under Chapter 4 (commencing with Section 703.010) of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure.",
    "(d) Except as provided in subparagraph (C) of paragraph (1) of subdivision (b), this section shall not apply to the seizure of any property as a result of a jeopardy determination."]
  -- CA:50156.12@RTC50156.12.201818110
  | .ca50156x12 =>
    ["(a) The California Department of Tax and Fee Administration shall release any levy or notice to withhold issued pursuant to this part on any property in the event that the expense of the sale process exceeds the liability for which the levy is made.",
    "(b) (1) (A) The Taxpayers’ Rights Advocate may order the release of any levy or notice to withhold issued pursuant to this part or, within 90 days from the receipt of funds pursuant to a levy or notice to withhold, order the return of any amount up to two thousand three hundred dollars ($2,300) of moneys received, upon his or her finding that the levy or notice to withhold threatens the health or welfare of the feepayer or his or her spouse and dependents or family.",
    "(B) The amount the Taxpayers’ Rights Advocate may return to each taxpayer subject to a levy or notice to withhold, is limited to two thousand three hundred dollars ($2,300), or the adjusted amount as specified in paragraph (2), in any monthly period.",
    "(C) The Taxpayers’ Rights Advocate may order amounts returned in the case of a seizure of property as a result of a jeopardy determination, subject to the amounts set or adjusted pursuant to this section and if the ultimate collection of the amount due is no longer in jeopardy.",
    "(2) (A) The California Department of Tax and Fee Administration shall adjust the two-thousand-three-hundred-dollar ($2,300) amount specified in paragraph (1) as follows:",
    "(i) On or before March 1, 2016, and on or before March 1 each year thereafter, the California Department of Tax and Fee Administration shall multiply the amount applicable for the current fiscal year by the inflation factor adjustment calculated based on the percentage change in the Consumer Price Index, as recorded by the California Department of Industrial Relations for the most recent year available, and the formula set forth in paragraph (2) of subdivision (h) of Section 17041. The resulting amount will be the applicable amount for the succeeding fiscal year only when the applicable amount computed is equal to or exceeds a new operative threshold, as defined in subparagraph (B).",
    "(ii) When the applicable amount equals or exceeds an operative threshold specified in subparagraph (B), the resulting applicable amount, rounded to the nearest multiple of one hundred dollars ($100), shall be operative for purposes of paragraph (1) beginning July 1 of the succeeding fiscal year.",
    "(B) For purposes of this paragraph, “operative threshold” means an amount that exceeds by at least one hundred dollars ($100) the greater of either the amount specified in paragraph (1) or the amount computed pursuant to subparagraph (A) as the operative adjustment to the amount specified in paragraph (1).",
    "(c) The California Department of Tax and Fee Administration shall not sell any seized property until it has first notified the fee payer in writing of the exemptions from levy under Chapter 4 (commencing with Section 703.010) of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure.",
    "(d) Except as provided in subparagraph (C) of paragraph (1) of subdivision (b), this section shall not apply to the seizure of any property as a result of a jeopardy determination."]
  -- CA:55333@RTC55333.201818111
  | .ca55333 =>
    ["(a) The California Department of Tax and Fee Administration shall release any levy or notice to withhold issued pursuant to this part on any property in the event that the expense of the sale process exceeds the liability for which the levy is made.",
    "(b) (1) (A) The Taxpayers’ Rights Advocate may order the release of any levy or notice to withhold upon his or her finding that the levy or notice to withhold issued pursuant to this part or, within 90 days from the receipt of funds pursuant to a levy or notice to withhold, order the return of any amount up to two thousand three hundred dollars ($2,300) of moneys received, threatens the health or welfare of the taxpayer or his or her spouse and dependents or family.",
    "(B) The amount the Taxpayers’ Rights Advocate may return to each taxpayer subject to a levy or notice to withhold, is limited to two thousand three hundred dollars ($2,300), or the adjusted amount as specified in paragraph (2), in any monthly period.",
    "(C) The Taxpayers’ Rights Advocate may order amounts returned in the case of a seizure of property as a result of a jeopardy determination, subject to the amounts set or adjusted pursuant to this section and if the ultimate collection of the amount due is no longer in jeopardy.",
    "(2) (A) The California Department of Tax and Fee Administration shall adjust the two-thousand-three-hundred-dollar ($2,300) amount specified in paragraph (1) as follows:",
    "(i) On or before March 1, 2016, and on or before March 1 each year thereafter, the California Department of Tax and Fee Administration shall multiply the amount applicable for the current fiscal year by the inflation factor adjustment calculated based on the percentage change in the Consumer Price Index, as recorded by the California Department of Industrial Relations for the most recent year available, and the formula set forth in paragraph (2) of subdivision (h) of Section 17041. The resulting amount will be the applicable amount for the succeeding fiscal year only when the applicable amount computed is equal to or exceeds a new operative threshold, as defined in subparagraph (B).",
    "(ii) When the applicable amount equals or exceeds an operative threshold specified in subparagraph (B), the resulting applicable amount, rounded to the nearest multiple of one hundred dollars ($100), shall be operative for purposes of paragraph (1) beginning July 1 of the succeeding fiscal year.",
    "(B) For purposes of this paragraph, “operative threshold” means an amount that exceeds by at least one hundred dollars ($100) the greater of either the amount specified in paragraph (1) or the amount computed pursuant to subparagraph (A) as the operative adjustment to the amount specified in paragraph (1).",
    "(c) The California Department of Tax and Fee Administration shall not sell any seized property until it has first notified the taxpayer in writing of the exemptions from levy under Chapter 4 (commencing with Section 703.010) of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure.",
    "(d) Except as provided in subparagraph (C) of paragraph (1) of subdivision (b), this section shall not apply to the seizure of any property as a result of a jeopardy determination."]
  -- CA:60632@RTC60632.201818112
  | .ca60632 =>
    ["(a) The California Department of Tax and Fee Administration shall release any levy or notice to withhold issued pursuant to this part on any property in the event the expense of the sale process exceeds the liability for which the levy is made.",
    "(b) (1) (A) The Taxpayers’ Rights Advocate may order the release of any levy or notice to withhold issued pursuant to this part, or within 90 days from the receipt of the funds pursuant to a levy or notice to withhold may order the return of any amount up to two thousand three hundred dollars ($2,300) of moneys received, upon his or her finding that the levy or notice to withhold threatens the health or welfare of the taxpayer or his or her spouse or dependents.",
    "(B) The amount the Taxpayers’ Rights Advocate may return to each taxpayer subject to a levy or notice to withhold, is limited to two thousand three hundred dollars ($2,300), or the adjusted amount as specified in paragraph (2), in any monthly period.",
    "(C) The Taxpayers’ Rights Advocate may order amounts returned in the case of a seizure of property as a result of a jeopardy determination, subject to the amounts set or adjusted pursuant to this section and if the ultimate collection of the amount due is no longer in jeopardy.",
    "(2) (A) The California Department of Tax and Fee Administration shall adjust the two-thousand-three-hundred-dollar ($2,300) amount specified in paragraph (1) as follows:",
    "(i) On or before March 1, 2016, and on or before March 1 each year thereafter, the California Department of Tax and Fee Administration shall multiply the amount applicable for the current fiscal year by the inflation factor adjustment calculated based on the percentage change in the Consumer Price Index, as recorded by the California Department of Industrial Relations for the most recent year available, and the formula set forth in paragraph (2) of subdivision (h) of Section 17041. The resulting amount will be the applicable amount for the succeeding fiscal year only when the applicable amount computed is equal to or exceeds a new operative threshold, as defined in subparagraph (B).",
    "(ii) When the applicable amount equals or exceeds an operative threshold specified in subparagraph (B), the resulting applicable amount, rounded to the nearest multiple of one hundred dollars ($100), shall be operative for purposes of paragraph (1) beginning July 1 of the succeeding fiscal year.",
    "(B) For purposes of this paragraph, “operative threshold” means an amount that exceeds by at least one hundred dollars ($100) the greater of either the amount specified in paragraph (1) or the amount computed pursuant to subparagraph (A) as the operative adjustment to the amount specified in paragraph (1).",
    "(c) The California Department of Tax and Fee Administration shall not sell any seized property until it has first notified the taxpayer in writing of the exemptions from levy under Chapter 4 (commencing with Section 703.010) of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure.",
    "(d) Except as provided in subparagraph (C) of paragraph (1) of subdivision (b), this section does not apply to the seizure of any property as a result of a jeopardy determination."]
  -- CA:8272@RTC8272.1993589141
  | .ca8272 =>
    ["(a) The Controller shall release any levy or notice to withhold issued pursuant to this part on any property in the event the expense of the sale process exceeds the liability for which the levy is made.",
    "(b) The Controller shall not sell any seized property until it has first notified the taxpayer in writing of the exemptions from levy under Chapter 4 (commencing with Section 703.010) of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure.",
    "(c) This section shall not apply to the seizure of any property as a result of a jeopardy assessment."]
  -- CA:30283.5@RTC30283.5.200125123
  | .ca30283x5 =>
    ["(a) The board, in its discretion, may relieve all or any part of the interest imposed on a person by this part where the failure to pay tax is due in whole or in part to an unreasonable error or delay by an employee of the board acting in his or her official capacity.",
    "(b) For purposes of this section, an error or delay shall be deemed to have occurred only if no significant aspect of the error or delay is attributable to an act of, or a failure to act by, the taxpayer.",
    "(c) Any person seeking relief under this section shall file with the board a statement under penalty of perjury setting forth the facts on which the claim for relief is based and any other information which the board may require.",
    "(d) The board may grant relief only for interest imposed on tax liabilities that arise during taxable periods commencing on or after January 1, 2000."]
  -- CA:32256.5@RTC32256.5.200125126
  | .ca32256x5 =>
    ["(a) The board, in its discretion, may relieve all or any part of the interest imposed on a person by this part where the failure to pay tax is due in whole or in part to an unreasonable error or delay by an employee of the board acting in his or her official capacity.",
    "(b) For purposes of this section, an error or delay shall be deemed to have occurred only if no significant aspect of the error or delay is attributable to an act of, or a failure to act by, the taxpayer.",
    "(c) Any person seeking relief under this section shall file with the board a statement under penalty of perjury setting forth the facts on which the claim for relief is based and any other information which the board may require.",
    "(d) The board may grant relief only for interest imposed on tax liabilities that arise during taxable periods commencing on or after January 1, 2000."]
  -- CA:43158.5@RTC43158.5.200125131
  | .ca43158x5 =>
    ["(a) The board, in its discretion, may relieve all or any part of the interest imposed on a person by this part where the failure to pay fees is due in whole or in part to an unreasonable error or delay by an employee of the board acting in his or her official capacity.",
    "(b) For purposes of this section, an error or delay shall be deemed to have occurred only if no significant aspect of the error or delay is attributable to an act of, or a failure to act by, the taxpayer.",
    "(c) Any person seeking relief under this section shall file with the board a statement under penalty of perjury setting forth the facts on which the claim for relief is based and any other information which the board may require.",
    "(d) The board may grant relief only for interest imposed on tax liabilities that arise during taxable periods commencing on or after January 1, 2000."]
  -- CA:60212@RTC60212.200125136
  | .ca60212 =>
    ["(a) The board, in its discretion, may relieve all or any part of the interest imposed on a person by this part where the failure to pay tax is due in whole or in part to an unreasonable error or delay by an employee of the board acting in his or her official capacity.",
    "(b) For purposes of this section, an error or delay shall be deemed to have occurred only if no significant aspect of the error or delay is attributable to an act of, or a failure to act by, the taxpayer.",
    "(c) Any person seeking relief under this section shall file with the board a statement under penalty of perjury setting forth the facts on which the claim for relief is based and any other information which the board may require.",
    "(d) The board may grant relief only for interest imposed on tax liabilities that arise during taxable periods commencing on or after January 1, 2000."]
  -- CA:8878.5@RTC8878.5.200125115
  | .ca8878x5 =>
    ["(a) The board, in its discretion, may relieve all or any part of the interest imposed on a person by this part where the failure to pay tax is due in whole or in part to an unreasonable error or delay by an employee of the board acting in his or her official capacity.",
    "(b) For purposes of this section, an error or delay shall be deemed to have occurred only if no significant aspect of the error or delay is attributable to an act of, or a failure to act by, the taxpayer.",
    "(c) Any person seeking relief under this section shall file with the board a statement under penalty of perjury setting forth the facts on which the claim for relief is based and any other information which the board may require.",
    "(d) The board may grant relief only for interest imposed on tax liabilities that arise during taxable periods commencing on or after January 1, 2000."]
  -- CA:45156.5@RTC45156.5.200125132
  | .ca45156x5 =>
    ["(a) The board, in its discretion, may relieve all or any part of the interest imposed on a person by this part where the failure to pay fees is due in whole or in part to an unreasonable error or delay by an employee of the board acting in his or her official capacity.",
    "(b) For purposes of this section, an error or delay shall be deemed to have occurred only if no significant aspect of the error or delay is attributable to an act of, or a failure to act by, the feepayer.",
    "(c) Any person seeking relief under this section shall file with the board a statement under penalty of perjury setting forth the facts on which the claim for relief is based and any other information which the board may require.",
    "(d) The board may grant relief only for interest imposed on fee liabilities that arise during taxable periods commencing on or after January 1, 2000."]
  -- CA:50112.4@RTC50112.4.200125134
  | .ca50112x4 =>
    ["(a) The board, in its discretion, may relieve all or any part of the interest imposed on a person by this part where the failure to pay fees is due in whole or in part to an unreasonable error or delay by an employee of the board acting in his or her official capacity.",
    "(b) For purposes of this section, an error or delay shall be deemed to have occurred only if no significant aspect of the error or delay is attributable to an act of, or a failure to act by, the feepayer.",
    "(c) Any person seeking relief under this section shall file with the board a statement under penalty of perjury setting forth the facts on which the claim for relief is based and any other information which the board may require.",
    "(d) The board may grant relief only for interest imposed on fee liabilities that arise during taxable periods commencing on or after January 1, 2000."]
  -- CA:55046@RTC55046.200125135
  | .ca55046 =>
    ["(a) The board, in its discretion, may relieve all or any part of the interest imposed on a person by this part where the failure to pay fees is due in whole or in part to an unreasonable error or delay by an employee of the board acting in his or her official capacity.",
    "(b) For purposes of this section, an error or delay shall be deemed to have occurred only if no significant aspect of the error or delay is attributable to an act of, or a failure to act by, the feepayer.",
    "(c) Any person seeking relief under this section shall file with the board a statement under penalty of perjury setting forth the facts on which the claim for relief is based and any other information which the board may require.",
    "(d) The board may grant relief only for interest imposed on fee liabilities that arise during taxable periods commencing on or after January 1, 2000."]
  -- CA:11409@RTC11409.200125116
  | .ca11409 =>
    ["(a) The board, in its discretion, may relieve all or any part of the interest imposed on a person by this part where the failure to pay tax is due in whole or in part to an unreasonable error or delay by an employee of the board acting in his or her official capacity.",
    "(b) For purposes of this section, an error or delay shall be deemed to have occurred only if the person filed a timely report and no significant aspect of the error or delay is attributable to an act of, or a failure to act by, the taxpayer.",
    "(c) Any person seeking relief under this section shall file with the board a statement under penalty of perjury setting forth the facts on which the claim for relief is based and any other information which the board may require.",
    "(d) The board may grant relief only for interest imposed on tax liabilities that arise during taxable periods commencing on or after January 1, 2000."]
  -- CA:38455@RTC38455.200125127
  | .ca38455 =>
    ["(a) The board, in its discretion, may relieve all or any part of the interest imposed on a person by this part where the failure to pay tax is due in whole or in part to an unreasonable error or delay by an employee of the board acting in his or her official capacity.",
    "(b) For purposes of this section, an error or delay shall be deemed to have occurred only if the person filed a timely report and no significant aspect of the error or delay is attributable to an act of, or a failure to act by, the taxpayer.",
    "(c) Any person seeking relief under this section shall file with the board a statement under penalty of perjury setting forth the facts on which the claim for relief is based and any other information which the board may require.",
    "(d) The board may grant relief only for interest imposed on tax liabilities that arise during taxable periods commencing on or after January 1, 2000."]
  -- CA:40103.5@RTC40103.5.200125128
  | .ca40103x5 =>
    ["(a) The board, in its discretion, may relieve all or any part of the interest imposed on a person by this part where the failure to pay the surcharge is due in whole or in part to an unreasonable error or delay by an employee of the board acting in his or her official capacity.",
    "(b) For purposes of this section, an error or delay shall be deemed to have occurred only if no significant aspect of the error or delay is attributable to an act of, or a failure to act by, the person liable for the surcharge.",
    "(c) Any person seeking relief under this section shall file with the board a statement under penalty of perjury setting forth the facts on which the claim for relief is based and any other information which the board may require.",
    "(d) The board may grant relief only for interest imposed on surcharge liabilities that arise during taxable periods commencing on or after January 1, 2000."]
  -- CA:41097.5@RTC41097.5.202143297
  | .ca41097x5 =>
    ["(a) The department, in its discretion, may relieve all or any part of the interest imposed on a person by this part if the failure to pay the surcharge is due in whole or in part to an unreasonable error or delay by an employee of the department acting in the employee’s official capacity.",
    "(b) For purposes of this section, an error or delay shall be deemed to have occurred only if no significant aspect of the error or delay is attributable to an act of, or a failure to act by, the taxpayer.",
    "(c) Any person seeking relief under this section shall file with the department a statement under penalty of perjury setting forth the facts on which the claim for relief is based and any other information which the department may require.",
    "(d) The department may grant relief only for interest imposed on surcharge liabilities that arise during surcharge periods commencing on or after January 1, 2000."]
  -- CA:46157.5@RTC46157.5.200125133
  | .ca46157x5 =>
    ["(a) The board, in its discretion, may relieve all or any part of the interest imposed on a person by this part where the failure to pay fees is due in whole or in part to an unreasonable error or delay by an employee of the board acting in his or her official capacity.",
    "(b) For purposes of this section, an error or delay shall be deemed to have occurred only if no significant aspect of the error or delay is attributable to an act of, or a failure to act by, the feepayer.",
    "(c) Any person seeking relief under this section shall file with the board a statement under penalty of perjury setting forth the facts on which the claim for relief is based and any other information which the board may require.",
    "(d) The board may grant relief only for interest imposed on fee liabilities that arise during fee periods commencing on or after January 1, 2000."]
  -- CA:7658.1@RTC7658.1.200125111
  | .ca7658x1 =>
    ["(a) The board, in its discretion, may relieve all or any part of the interest imposed on a person by this part where the failure to pay tax is due in whole or in part to an unreasonable error or delay by an employee of the board acting in his or her official capacity.",
    "(b) For purposes of this section, an error or delay shall be deemed to have occurred only if no significant aspect of the error or delay is attributable to an act of, or a failure to act by, the person.",
    "(c) Any person seeking relief under this section shall file with the board a statement under penalty of perjury setting forth the facts on which the claim for relief is based and any other information which the board may require.",
    "(d) The board may grant relief only for interest imposed on tax liabilities that arise during taxable periods commencing on or after January 1, 2000."]
  -- CA:45157@RTC45157.199098710
  | .ca45157 =>
    ["(a) If the board finds that a person’s failure to make a timely report or payment is due to the person’s reasonable reliance on written advice from the board, the person may be relieved of the fees imposed or administered under this part and any penalty or interest added thereto.",
    "(b) For purposes of this section, a person’s failure to make a timely report or payment shall be considered to be due to reasonable reliance on written advice from the board, only if the board finds that all of the following conditions are satisfied:",
    "(1) The person requested in writing that the board advise him or her whether a particular activity or transaction is subject to the fee under this part. The specific facts and circumstances of the activity or transaction shall be fully described in the request.",
    "(2) The board responded in writing to the person regarding the written request for advice, stating whether or not the described activity or transaction is subject to the fee, or stating the conditions under which the activity or transaction is subject to the fee.",
    "(3) The liability for fees applied to a particular activity or transaction which occurred before either of the following:",
    "(A) Before the board rescinded or modified the advice so given, by sending written notice to the person of the rescinded or modified advice.",
    "(B) Before a change in statutory or constitutional law, a change in the board’s regulations, or a final decision of a court, which renders the board’s earlier written advice no longer valid.",
    "(c) Any person seeking relief under this section shall file with the board all of the following:",
    "(1) A copy of the person’s written request to the board and a copy of the board’s written advice.",
    "(2) A statement under penalty of perjury setting forth the facts on which the claim for relief is based.",
    "(3) Any other information which the board may require.",
    "(d) Only the person making the written request shall be entitled to rely on the board’s written advice to that person."]
  -- CA:46158@RTC46158.19913006
  | .ca46158 =>
    ["(a) If the board finds that a person’s failure to make a timely report or payment is due to the person’s reasonable reliance on written advice from the board, the person may be relieved of the fees imposed or administered under this part and any penalty or interest added thereto.",
    "(b) For purposes of this section, a person’s failure to make a timely report or payment shall be considered to be due to reasonable reliance on written advice from the board, only if the board finds that all of the following conditions are satisfied:",
    "(1) The person requested in writing that the board advise him or her whether a particular activity or transaction is subject to the fee under this part. The specific facts and circumstances of the activity or transaction shall be fully described in the request.",
    "(2) The board responded in writing to the person regarding the written request for advice, stating whether or not the described activity or transaction is subject to the fee, or stating the conditions under which the activity or transaction is subject to the fee.",
    "(3) The liability for fees applied to a particular activity or transaction which occurred before either of the following:",
    "(A) Before the board rescinded or modified the advice so given, by sending written notice to the person of the rescinded or modified advice.",
    "(B) Before a change in statutory or constitutional law, a change in the board’s regulations, or a final decision of a court, which renders the board’s earlier written advice no longer valid.",
    "(c) Any person seeking relief under this section shall file with the board all of the following:",
    "(1) A copy of the person’s written request to the board and a copy of the board’s written advice.",
    "(2) A statement under penalty of perjury setting forth the facts on which the claim for relief is based.",
    "(3) Any other information which the board may require.",
    "(d) Only the person making the written request shall be entitled to rely on the board’s written advice to that person."]
  -- CA:50112.5@RTC50112.5.199098711
  | .ca50112x5 =>
    ["(a) If the board finds that a person’s failure to make a timely report or payment is due to the person’s reasonable reliance on written advice from the board, the person may be relieved of the fees imposed or administered under this part and any penalty or interest added thereto.",
    "(b) For purposes of this section, a person’s failure to make a timely report or payment shall be considered to be due to reasonable reliance on written advice from the board, only if the board finds that all of the following conditions are satisfied:",
    "(1) The person requested in writing that the board advise him or her whether a particular activity or transaction is subject to the fee under this part. The specific facts and circumstances of the activity or transaction shall be fully described in the request.",
    "(2) The board responded in writing to the person regarding the written request for advice, stating whether or not the described activity or transaction is subject to the fee, or stating the conditions under which the activity or transaction is subject to the fee.",
    "(3) The liability for fees applied to a particular activity or transaction which occurred before either of the following:",
    "(A) Before the board rescinded or modified the advice so given, by sending written notice to the person of the rescinded or modified advice.",
    "(B) Before a change in statutory or constitutional law, a change in the board’s regulations, or a final decision of a court, which renders the board’s earlier written advice no longer valid.",
    "(c) Any person seeking relief under this section shall file with the board all of the following:",
    "(1) A copy of the person’s written request to the board and a copy of the board’s written advice.",
    "(2) A statement under penalty of perjury setting forth the facts on which the claim for relief is based.",
    "(3) Any other information which the board may require.",
    "(d) Only the person making the written request shall be entitled to rely on the board’s written advice to that person."]
  -- CA:55045@RTC55045.19924071
  | .ca55045 =>
    ["(a) If the board finds that a person’s failure to make a timely report or payment is due to the person’s reasonable reliance on written advice from the board, the person may be relieved of the fees imposed or administered under this part and any penalty or interest added thereto.",
    "(b) For purposes of this section, a person’s failure to make a timely report or payment shall be considered to be due to reasonable reliance on written advice from the board, only if the board finds that all of the following conditions are satisfied:",
    "(1) The person requested in writing that the board advise him or her whether a particular activity or transaction is subject to the fee under this part. The specific facts and circumstances of the activity or transaction shall be fully described in the request.",
    "(2) The board responded in writing to the person regarding the written request for advice, stating whether or not the described activity or transaction is subject to the fee, or stating the conditions under which the activity or transaction is subject to the fee.",
    "(3) The liability for fees applied to a particular activity or transaction which occurred before either of the following:",
    "(A) Before the board rescinded or modified the advice so given, by sending written notice to the person of the rescinded or modified advice.",
    "(B) Before a change in statutory or constitutional law, a change in the board’s regulations, or a final decision of a court, which renders the board’s earlier written advice no longer valid.",
    "(c) Any person seeking relief under this section shall file with the board all of the following:",
    "(1) A copy of the person’s written request to the board and a copy of the board’s written advice.",
    "(2) A statement under penalty of perjury setting forth the facts on which the claim for relief is based.",
    "(3) Any other information which the board may require.",
    "(d) Only the person making the written request shall be entitled to rely on the board’s written advice to that person."]
  -- CA:32257@RTC32257.19909876
  | .ca32257 =>
    ["(a) If the board finds that a person’s failure to make a timely return or payment is due to the person’s reasonable reliance on written advice from the board, the person may be relieved of the taxes imposed by this part and any penalty or interest added thereto.",
    "(b) For purposes of this section, a person’s failure to make a timely return or payment shall be considered to be due to reasonable reliance on written advice from the board, only if the board finds that all of the following conditions are satisfied:",
    "(1) The person requested in writing that the board advise him or her whether a particular activity or transaction is subject to tax under this part. The specific facts and circumstances of the activity or transaction shall be fully described in the request.",
    "(2) The board responded in writing to the person regarding the written request for advice, stating whether or not the described activity or transaction is subject to tax, or stating the conditions under which the activity or transaction is subject to tax.",
    "(3) The liability for taxes applied to a particular activity or transaction which occurred before either of the following:",
    "(A) Before the board rescinded or modified the advice so given, by sending written notice to the person of the rescinded or modified advice.",
    "(B) Before a change in statutory or constitutional law, a change in the board’s regulations, or a final decision of a court, which renders the board’s earlier written advice no longer valid.",
    "(c) Any person seeking relief under this section shall file with the board all of the following:",
    "(1) A copy of the person’s written request to the board and a copy of the board’s written advice.",
    "(2) A statement under penalty of perjury setting forth the facts on which the claim for relief is based.",
    "(3) Any other information which the board may require.",
    "(d) Only the person making the written request shall be entitled to rely on the board’s written advice to that person."]
  -- CA:38454@RTC38454.19909876.5
  | .ca38454 =>
    ["(a) If the board finds that a person’s failure to make a timely return or payment is due to the person’s reasonable reliance on written advice from the board, the person may be relieved of the taxes imposed by this part and any penalty or interest added thereto.",
    "(b) For purposes of this section, a person’s failure to make a timely return or payment shall be considered to be due to reasonable reliance on written advice from the board, only if the board finds that all of the following conditions are satisfied:",
    "(1) The person requested in writing that the board advise him or her whether a particular activity or transaction is subject to tax under this part. The specific facts and circumstances of the activity or transaction shall be fully described in the request.",
    "(2) The board responded in writing to the person regarding the written request for advice, stating whether or not the described activity or transaction is subject to tax, or stating the conditions under which the activity or transaction is subject to tax.",
    "(3) The liability for taxes applied to a particular activity or transaction which occurred before either of the following:",
    "(A) Before the board rescinded or modified the advice so given, by sending written notice to the person of the rescinded or modified advice.",
    "(B) Before a change in statutory or constitutional law, a change in the board’s regulations, or a final decision of a court, which renders the board’s earlier written advice no longer valid.",
    "(c) Any person seeking relief under this section shall file with the board all of the following:",
    "(1) A copy of the person’s written request to the board and a copy of the board’s written advice.",
    "(2) A statement under penalty of perjury setting forth the facts on which the claim for relief is based.",
    "(3) Any other information which the board may require.",
    "(d) Only the person making the written request shall be entitled to rely on the board’s written advice to that person."]
  -- CA:7657.1@RTC7657.1.2000105312
  | .ca7657x1 =>
    ["(a) If the board finds that a person’s failure to make a timely return or payment is due to the person’s reasonable reliance on written advice from the board, the person may be relieved of the taxes imposed by this part and any penalty or interest added thereto.",
    "(b) For purposes of this section, a person’s failure to make a timely return or payment shall be considered to be due to reasonable reliance on written advice from the board, only if the board finds that all of the following conditions are satisfied:",
    "(1) The person requested in writing that the board advise him or her whether a particular activity or transaction is subject to tax under this part. The specific facts and circumstances of the activity or transaction shall be fully described in the request.",
    "(2) The board responded in writing to the person regarding the written request for advice, stating whether or not the described activity or transaction is subject to tax, or stating the conditions under which the activity or transaction is subject to tax.",
    "(3) The liability for taxes applied to a particular activity or transaction which occurred before either of the following:",
    "(A) Before the board rescinded or modified the advice so given, by sending written notice to the person of the rescinded or modified advice.",
    "(B) Before a change in statutory or constitutional law, a change in the board’s regulations, or a final decision of a court, which renders the board’s earlier written advice no longer valid.",
    "(c) Any person seeking relief under this section shall file with the board all of the following:",
    "(1) A copy of the person’s written request to the board and a copy of the board’s written advice.",
    "(2) A statement under penalty of perjury setting forth the facts on which the claim for relief is based.",
    "(3) Any other information which the board may require.",
    "(d) Only the person making the written request shall be entitled to rely on the board’s written advice to that person."]
  -- CA:11408@RTC11408.19909874.5
  | .ca11408 =>
    ["(a) If the board finds that a person’s failure to make a timely report or payment is due to the person’s reasonable reliance on written advice from the board, the person may be relieved of the taxes imposed by this part and any penalty or interest added thereto.",
    "(b) For purposes of this section, a person’s failure to make a timely report or payment shall be considered to be due to reasonable reliance on written advice from the board, only if the board finds that all of the following conditions are satisfied:",
    "(1) The person requested in writing that the board advise him or her whether a particular activity or transaction is subject to tax under this part. The specific facts and circumstances of the activity or transaction shall be fully described in the request.",
    "(2) The board responded in writing to the person regarding the written request for advice, stating whether or not the described activity or transaction is subject to tax, or stating the conditions under which the activity or transaction is subject to tax.",
    "(3) The liability for taxes applied to a particular activity or transaction which occurred before either of the following:",
    "(A) Before the board rescinded or modified the advice so given, by sending written notice to the person of the rescinded or modified advice.",
    "(B) Before a change in statutory or constitutional law, a change in the board’s regulations, or a final decision of a court, which renders the board’s earlier written advice no longer valid.",
    "(c) Any person seeking relief under this section shall file with the board all of the following:",
    "(1) A copy of the person’s written request to the board and a copy of the board’s written advice.",
    "(2) A statement under penalty of perjury setting forth the facts on which the claim for relief is based.",
    "(3) Any other information which the board may require.",
    "(d) Only the person making the written request shall be entitled to rely on the board’s written advice to that person."]
  -- CA:30284@RTC30284.19909875.5
  | .ca30284 =>
    ["(a) If the board finds that a person’s failure to make a timely report, return, or payment is due to the person’s reasonable reliance on written advice from the board, the person may be relieved of the taxes imposed by this part and any penalty or interest thereto.",
    "(b) For purposes of this section, a person’s failure to make a timely report, return, or payment shall be considered to be due to reasonable reliance on written advice from the board, only if the board finds that all of the following conditions are satisfied:",
    "(1) The person requested in writing that the board advise him or her whether a particular activity or transaction is subject to tax under this part. The specific facts and circumstances of the activity or transaction shall be fully described in the request.",
    "(2) The board responded in writing to the person regarding the written request for advice, stating whether or not the described activity or transaction is subject to tax, or stating the conditions under which the activity or transaction is subject to tax.",
    "(3) The liability for taxes applied to a particular activity or transaction which occurred before either of the following:",
    "(A) Before the board rescinded or modified the advice so given, by sending written notice to the person of the rescinded or modified advice.",
    "(B) Before a change in statutory or constitutional law, a change in the board’s regulations, or a final decision of a court, which renders the board’s earlier written advice no longer valid.",
    "(c) Any person seeking relief under this section shall file with the board all of the following:",
    "(1) A copy of the person’s written request to the board and a copy of the board’s written advice.",
    "(2) A statement under penalty of perjury setting forth the facts on which the claim for relief is based.",
    "(3) Any other information which the board may require.",
    "(d) Only the person making the written request shall be entitled to rely on the board’s written advice to that person."]
  -- CA:40104@RTC40104.19909877
  | .ca40104 =>
    ["(a) If the board finds that a person’s failure to make a timely return or payment is due to the person’s reasonable reliance on written advice from the board, the person may be relieved of the surcharge imposed by this part and any penalty or interest added thereto.",
    "(b) For purposes of this section, a person’s failure to make a timely return or payment shall be considered to be due to reasonable reliance on written advice from the board, only if the board finds that all of the following conditions are satisfied:",
    "(1) The person requested in writing that the board advise him or her whether a particular activity or transaction is subject to surcharge under this part. The specific facts and circumstances of the activity or transaction shall be fully described in the request.",
    "(2) The board responded in writing to the person regarding the written request for advice, stating whether or not the described activity or transaction is subject to the surcharge, or stating the conditions under which the activity or transaction is subject to the surcharge.",
    "(3) The liability for surcharges applied to a particular activity or transaction which occurred before either of the following:",
    "(A) Before the board rescinded or modified the advice so given, by sending written notice to the person of the rescinded or modified advice.",
    "(B) Before a change in statutory or constitutional law, a change in the board’s regulations, or a final decision of a court, which renders the board’s earlier written advice no longer valid.",
    "(c) Any person seeking relief under this section shall file with the board all of the following:",
    "(1) A copy of the person’s written request to the board and a copy of the board’s written advice.",
    "(2) A statement under penalty of perjury setting forth the facts on which the claim for relief is based.",
    "(3) Any other information which the board may require.",
    "(d) Only the person making the written request shall be entitled to rely on the board’s written advice to that person."]
  -- CA:41098@RTC41098.202274728
  | .ca41098 =>
    ["(a) If the department finds that a person’s failure to make a timely return or payment is due to the person’s reasonable reliance on written advice from the department, the person may be relieved of the surcharges imposed by this part and any penalty or interest added thereto.",
    "(b) For purposes of this section, a person’s failure to make a timely return or payment shall be considered to be due to reasonable reliance on written advice from the department, only if the department finds that all of the following conditions are satisfied:",
    "(1) The person requested in writing that the department advise the person whether a particular activity or transaction is subject to the surcharge under this part. The specific facts and circumstances of the activity or transaction shall be fully described in the request.",
    "(2) The department responded in writing to the person regarding the written request for advice, stating whether or not the described activity or transaction is subject to the surcharges, or stating the conditions under which the activity or transaction is subject to the surcharges.",
    "(3) The liability for surcharges applied to a particular activity or transaction which occurred before either of the following:",
    "(A) Before the department rescinded or modified the advice so given, by sending written notice to the person of rescinded or modified advice.",
    "(B) Before a change in statutory or constitutional law, a change in the department’s regulations, or a final decision of a court, which renders the department’s earlier written advice no longer valid.",
    "(c) Any person seeking relief under this section shall file with the department all of the following:",
    "(1) A copy of the person’s written request to the department and a copy of the department’s written advice.",
    "(2) A statement under penalty of perjury setting forth the facts on which the claim for relief is based.",
    "(3) Any other information which the department may require.",
    "(d) Only the person making the written request shall be entitled to rely on the department’s written advice to that person."]
  -- CA:43159@RTC43159.19909879
  | .ca43159 =>
    ["(a) If the board finds that a person’s failure to make a timely return or payment is due to the person’s reasonable reliance on written advice from the board, the person may be relieved of the taxes imposed or administered under this part and any penalty or interest added thereto.",
    "(b) For purposes of this section, a person’s failure to make a timely return or payment shall be considered to be due to reasonable reliance on written advice from the board, only if the board finds that all of the following conditions are satisfied:",
    "(1) The person requested in writing that the board advise him or her whether a particular activity or transaction is subject to tax under this part. The specific facts and circumstances of the activity or transaction shall be fully described in the request.",
    "(2) The board responded in writing to the person regarding the written request for advice, stating whether or not the described activity or transaction is subject to tax, or stating the conditions under which the activity or transaction is subject to tax.",
    "(3) The liability for taxes applied to a particular activity or transaction which occurred before either of the following:",
    "(A) Before the board rescinded or modified the advice so given, by sending written notice to the person of rescinded or modified advice.",
    "(B) Before a change in statutory or constitutional law, a change in the board’s regulations, or a final decision of a court, which renders the board’s earlier written advice no longer valid.",
    "(c) Any person seeking relief under this section shall file with the board all of the following:",
    "(1) A copy of the person’s written request to the board and a copy of the board’s written advice.",
    "(2) A statement under penalty of perjury setting forth the facts on which the claim for relief is based.",
    "(3) Any other information which the board may require.",
    "(d) Only the person making the written request shall be entitled to rely on the board’s written advice to that person."]
  -- CA:60210@RTC60210.199491217
  | .ca60210 =>
    ["(a) If the board finds that a person’s failure to make a timely return or payment is due to the person’s reasonable reliance on written advice from the board, the person may be relieved of the taxes imposed by this part and any penalty or interest added thereto.",
    "(b) For purposes of this section, a person’s failure to make a timely return or payment shall be considered to be due to reasonable reliance on written advice from the board, only if the board finds that all of the following conditions are satisfied:",
    "(1) The person requested in writing that the board advise him or her whether a particular activity or transaction is subject to tax under this part. The specific facts and circumstances of the activity or transaction shall be fully described in the request.",
    "(2) The board responded in writing to the person regarding the written request for advice, stating whether or not the described activity or transaction is subject to tax, or stating the conditions under which the activity or transaction is subject to tax.",
    "(3) The liability for taxes applied to a particular activity or transaction that occurred before either of the following:",
    "(A) Before the board rescinded or modified the advice so given, by sending written notice to the person of the rescinded or modified advice.",
    "(B) Before a change in statutory or constitutional law, a change in the board’s regulations, or a final decision of a court, that renders the board’s earlier written advice no longer valid.",
    "(c) Any person seeking relief under this section shall file with the board all of the following:",
    "(1) A copy of the person’s written request to the board and a copy of the board’s written advice.",
    "(2) A statement under penalty of perjury setting forth the facts on which the claim for relief is based.",
    "(3) Any other information that the board may require.",
    "(d) Only the person making the written request shall be entitled to rely on the board’s written advice to that person."]
  -- CA:8879@RTC8879.19909874
  | .ca8879 =>
    ["(a) If the board finds that a person’s failure to make a timely return or payment is due to the person’s reasonable reliance on written advice from the board, the person may be relieved of the taxes imposed by this part and any penalty or interest thereto.",
    "(b) For purposes of this section, a person’s failure to make a timely return or payment shall be considered to be due to reasonable reliance on written advice from the board, only if the board finds that all of the following conditions are satisfied:",
    "(1) The person requested in writing that the board advise him or her whether a particular activity or transaction is subject to tax under this part. The specific facts and circumstances of the activity or transaction shall be fully described in the request.",
    "(2) The board responded in writing to the person regarding the written request for advice, stating whether or not the described activity or transaction is subject to tax, or stating the conditions under which the activity or transaction is subject to tax.",
    "(3) The liability for taxes applied to a particular activity or transaction which occurred before either of the following:",
    "(A) Before the board rescinded or modified the advice so given, by sending written notice to the person of rescinded or modified advice.",
    "(B) Before a change in statutory or constitutional law, a change in the board’s regulations, or a final decision of a court, which renders the board’s earlier written advice no longer valid.",
    "(c) Any person seeking relief under this section shall file with the board all of the following:",
    "(1) A copy of the person’s written request to the board and a copy of the board’s written advice.",
    "(2) A statement under penalty of perjury setting forth the facts on which the claim for relief is based.",
    "(3) Any other information which the board may require.",
    "(d) Only the person making the written request shall be entitled to rely on the board’s written advice to that person."]
  -- CA:30459.6@RTC30459.6.19924386
  | .ca30459x6 =>
    ["For the purposes of this part only, the board shall not revoke or suspend a person’s license pursuant to Section 30144 or 30148 unless the board has mailed a notice preliminary to revocation or suspension that indicates that the taxpayer will be suspended by a date certain pursuant to that section. The notice preliminary to suspension shall be mailed to the taxpayer at least 60 days before the date certain."]
  -- CA:60634@RTC60634.199491217
  | .ca60634 =>
    ["For the purposes of this part only, the board shall not revoke or suspend a person’s license pursuant to Section 60180 or 60181 unless the board has mailed a notice preliminary to revocation or suspension that indicates that the taxpayer will be suspended by a date certain pursuant to that section. The notice preliminary to suspension shall be mailed to the taxpayer at least 60 days before the date certain."]
  -- CA:8276@RTC8276.19924382
  | .ca8276 =>
    ["For the purposes of this part only, the board shall not revoke or suspend a person’s license pursuant to Section 7507 or 7508 unless the board has mailed a notice preliminary to revocation or suspension that indicates that the taxpayer will be suspended by a date certain pursuant to that section. The notice preliminary to suspension shall be mailed to the taxpayer at least 60 days before the date certain."]
  -- CA:9276@RTC9276.1993589145
  | .ca9276 =>
    ["For the purposes of this part only, the board shall not revoke or suspend a person’s permit pursuant to Section 8704 or 8714 unless the board has mailed a notice preliminary to revocation or suspension that indicates that the taxpayer will be suspended by a date certain pursuant to that section. The notice preliminary to suspension shall be mailed to the taxpayer at least 60 days before the date certain."]
  -- CA:19179@RTC19179.20101450
  | .ca19179 =>
    ["(a) A penalty shall be imposed for filing a frivolous return and shall be determined in accordance with Section 6702 of the Internal Revenue Code, except as otherwise provided.",
    "(b) Section 6702 of the Internal Revenue Code shall be applied to returns required to be filed under this part.",
    "(c) Section 6702 of the Internal Revenue Code is modified as follows:",
    "(1) (A) By substituting the phrase “tax imposed under Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part” for the phrase “tax imposed by this title” contained therein.",
    "(B) By substituting the phrase “frivolous or is based on a position that the Franchise Tax Board has identified as frivolous under subdivision (d) of Section 19179” for the term “frivolous” contained therein.",
    "(C) By substituting the phrase “reflects a desire to delay or impede the administration of federal income tax laws as determined by the Secretary of the Treasury or the administration of the tax imposed under Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part as determined by the Franchise Tax Board” for the phrase “reflects a desire to delay or impede the administration of Federal tax laws” contained therein.",
    "(D) By substituting the phrase “is based on a position which the Secretary of the Treasury has identified as frivolous under Section 6702(c) of the Internal Revenue Code or the Franchise Tax Board has identified as frivolous under subdivision (d)” for the phrase “is based on a position which the Secretary has identified as frivolous under subsection (c).”",
    "(E) By substituting the phrase “If the Franchise Tax Board provides a person with notice that a submission is a specified frivolous submission and the person withdraws that submission within 30 days after the notice, the penalty imposed under Section 6702(b)(1) of the Internal Revenue Code does not apply with respect to that submission” for the phrase “If the Secretary provides a person with notice that a submission is a specified frivolous submission and such person withdraws such submission within 30 days after such notice, the penalty imposed under paragraph (1) shall not apply with respect to such submission.”",
    "(2) Section 6702(b)(2)(B) of the Internal Revenue Code shall not apply and, in lieu thereof, the phrase “specified submission” means any of the following:",
    "(A) A protest under Section 19041.",
    "(B) A request for a hearing under Section 19044.",
    "(C) An application under any of the following sections:",
    "(i) Section 19008, relating to agreements for payment of tax liability in installments.",
    "(ii) Section 19443, relating to compromises.",
    "(iii) Section 21004, relating to actions of the Taxpayers’ Rights Advocate.",
    "(iv) Section 21015.5, relating to a request for review prior to levy.",
    "(d) (1) The Franchise Tax Board shall prescribe (and periodically revise) a list of positions which the Secretary of the Treasury for federal income tax purposes or the Franchise Tax Board has identified as being frivolous for purposes of this section.",
    "(2) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code does not apply to any standard, criterion, procedure, determination, rule, notice, or guideline established or prescribed by the Franchise Tax Board pursuant to paragraph (1).",
    "(e) (1) The Chief Counsel of the Franchise Tax Board may rescind all or any portion of any penalty imposed by this section if both of the following apply:",
    "(A) Imposing the penalty would be against equity and good conscience.",
    "(B) Rescinding the penalty would promote compliance with the requirements of this part and Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) and effective tax administration.",
    "(2) The exercise of authority under paragraph (1) shall be at the sole discretion of the Chief Counsel of the Franchise Tax Board and may not be delegated.",
    "(3) Notwithstanding any other law or rule of law, any determination under this subdivision may not be reviewed in any administrative or judicial proceeding.",
    "(f) The penalties imposed by this section shall be in addition to any other penalty provided by law."]
  -- CA:19225@RTC19225.19993481
  | .ca19225 =>
    ["(a) (1) The Franchise Tax Board shall notify in writing the person described in Section 19221 of the filing or recording of a notice of state tax lien as provided under Chapter 14 (commencing with Section 7150) or Chapter 14.5 (commencing with Section 7220) of Division 7 of Title 1 of the Government Code.",
    "(2) The notice required under paragraph (1) shall be mailed in accordance with Section 2885 of the Civil Code no less than five business days after the day of the filing of the notice of lien.",
    "(3) The notice shall specify, in simple and nontechnical terms, all of the following:",
    "(A) The amount of unpaid tax.",
    "(B) The right of the person to request a review during the 15-day period beginning on the day after the five-day period described in paragraph (2).",
    "(C) The independent departmental administrative review available to the taxpayer with respect to the lien and the procedures to obtain that review.",
    "(D) The procedures relating to the release of liens on property.",
    "(b) (1) The Taxpayers’ Rights Advocate shall establish procedures for an independent departmental administrative review requested under subparagraph (C) of paragraph (3) of subdivision (a).",
    "(2) A person shall be entitled to only one review under this section with respect to the taxable period to which the unpaid tax specified in subparagraph (A) of paragraph (3) of subdivision (a) relates.",
    "(3) An independent departmental administrative review under this subdivision shall be conducted by an officer or employee, or officers or employees, who have had no prior involvement with respect to the unpaid tax specified in subparagraph (A) of paragraph (3) of subdivision (a) before the first review under this section or Section 21015.5. A taxpayer may waive the requirement of this paragraph. Administrative review under this paragraph is not subject to Chapter 4.5 (commencing with Section 11400) of Part 1 of Division 3 of the Government Code.",
    "(4) To the extent practicable, a review under this section shall be held in conjunction with a review under Section 21015.5.",
    "(c) For purposes of this section, subdivision (c) of Section 21015.5 shall apply.",
    "(d) This section is operative for any collection action initiated after the date which is 180 days after the effective date of the act adding this section."]
  -- CA:21015.5@RTC21015.5.20101454
  | .ca21015x5 =>
    ["(a) (1) No levy may be made on any property or property right of any person unless the board has notified the person in writing of his or her rights as described in subparagraph (C) of paragraph (3) before the levy is made. Except as provided in subdivision (f), the notice shall be required only once for the taxable period to which the unpaid tax specified in subparagraph (A) of paragraph (3) relates. The notice shall not be required if the unpaid tax for which notice would otherwise be required under this paragraph is consolidated for collection purposes with a preexisting unpaid tax for which notice has been given under this paragraph.",
    "(2) The notice required by paragraph (1) shall be made by first-class mail to the address of record not less than 30 days before the day of the first levy with respect to the amount of the unpaid tax for the taxable period. Notice under paragraph (1) is not required if previous mail to the same address was returned undelivered with no forwarding address.",
    "(3) The notice required under paragraph (1) shall specify, in simple and nontechnical terms, all of the following:",
    "(A) The amount of unpaid tax.",
    "(B) A telephone number to call in the event of any questions.",
    "(C) The right of the person to request a review during the 30-day period described in paragraph (2).",
    "(D) The proposed action or actions that may be taken by the Franchise Tax Board and the rights of the person with respect to the action or actions, including a brief statement that sets forth all of the following:",
    "(i) The provisions of California law relating to levy and sale of property.",
    "(ii) The procedures applicable to the levy and sale of property under California law.",
    "(iii) The independent departmental administrative review available to the taxpayers with respect to the levy and sale and the procedures to obtain that review.",
    "(iv) The alternatives available to taxpayers that could prevent levy on property, including installment agreements under Section 19008.",
    "(v) California legal requirements and procedures with respect to the release of levy.",
    "(b) (1) The Taxpayers’ Rights Advocate shall establish procedures for an independent departmental administrative review for taxpayers who request review under subparagraph (C) of paragraph (3) of subdivision (a).",
    "(2) A person shall be entitled to only one review under this section with respect to the taxable period to which the unpaid tax specified in subparagraph (A) of paragraph (3) of subdivision (a) relates.",
    "(3) An independent departmental administrative review under this subdivision shall be conducted by an officer or employee, or officers or employees, who have had no prior involvement with respect to the unpaid tax specified in subparagraph (A) of paragraph (3) of subdivision (a) before the first review under this section or Section 19225. A taxpayer may waive the requirement of this paragraph. Administrative review under this subdivision is not subject to Chapter 4.5 (commencing with Section 11400) of Part 1 of Division 3 of the Government Code.",
    "(c) (1) The person or persons conducting the independent departmental administrative review shall obtain verification that the requirements of any applicable law or administrative procedures have been met by the board.",
    "(2) The taxpayer may raise during the review any relevant issue relating to the unpaid tax or the lien, including any of the following:",
    "(A) Appropriate spousal defenses.",
    "(B) Challenges to the appropriateness of collection actions.",
    "(C) Offers of collection alternatives, that may include the posting of a bond, the substitution of other assets, an installment agreement, or an offer in compromise.",
    "(3) The determination of the person or persons conducting the review under this subdivision shall take into consideration all of the following:",
    "(A) The verification presented under paragraph (1).",
    "(B) The issues raised under paragraph (2).",
    "(C) Whether any proposed collection action balances the need for the efficient collection of taxes with the legitimate concern of the person that any collection action not be more intrusive than necessary.",
    "(4) An issue may not be raised during the review if:",
    "(A) The issue was raised and considered at a previous review under this section or in any other administrative or judicial proceeding.",
    "(B) The person seeking to raise the issue participated meaningfully in the review or proceeding.",
    "(C) The issue meets the requirements of clause (i) or (ii) of Section 6702(b)(2)(A) of the Internal Revenue Code, as modified by Section 19179.",
    "This paragraph does not apply to any issue with respect to a change in circumstances of that person that affects the determination.",
    "(d) If review is requested under subparagraph (C) of paragraph (3) of subdivision (a), the levy actions that are the subject of the requested review shall be suspended for the period during which the review is pending. In no event shall any period expire before the 15th day after the day upon which there is a final determination in the review.",
    "(e) This section does not apply if the board has made a finding under Section 19081 or Section 19082 that the collection of tax is in jeopardy except that the taxpayer shall be given the opportunity for the review described in this section within a reasonable period of time after the levy.",
    "(f) If the board holds in abeyance the collection of a liability imposed under Part 10 (commencing with Section 17001) or Part 10.2 (commencing with Section 18401), that is final and otherwise due and payable, for a period in excess of six months from the date the hold is first placed on the account, the board shall thereafter mail to the taxpayer a notice prior to issuing a levy or filing or recording a notice of state tax lien.",
    "(g) This section is operative for collection actions initiated after the date which is 180 days after the effective date of the act adding this section.",
    "(h) Notwithstanding any other provision of this section, if the board determines that any portion of a request for review under this section meets the requirements of clause (i) or (ii) of Section 6702(b)(2)(A) of the Internal Revenue Code, as modified by Section 19179, then the Franchise Tax Board may treat that portion as if it were never submitted and that portion shall not be subject to any further administrative or judicial review."]
  -- CA:21015.6@RTC21015.6.2002664207
  | .ca21015x6 =>
    ["(a) No levy may be made on the principal residence of any innocent investor or the proceeds from the sale or other transaction involving the principal residence of an innocent investor upon notification to the Franchise Tax Board that the residence is the principal residence of an innocent investor and substantiation of both of the following:",
    "(1) The basis for that levy is an underpayment of any tax imposed under Part 10 (commencing with Section 17001) for any taxable year ending on or before December 31, 2000, that is attributable to an abusive tax shelter.",
    "(2) The principal residence is owned by an innocent investor.",
    "(b) Any state tax lien recorded under Chapter 14 (commencing with Section 7150) of Division 7 of Title 1 of the Government Code, including a state tax lien described under Section 522(c)(2)(B) of Title 11 of the United States Code, relating to state tax liens after bankruptcy, on the principal residence of an innocent investor shall be released without satisfaction of the lien upon notification to the Franchise Tax Board that the residence is the principal residence of an innocent investor and substantiation of both of the following:",
    "(1) The basis for that lien is an underpayment of any tax imposed under Part 10 (commencing with Section 17001) for any taxable year ending on or before December 31, 2000, that is attributable to an abusive tax shelter.",
    "(2) The owner of that principal residence is an innocent investor.",
    "(c) For purposes of this section:",
    "(1) “Abusive tax shelter” shall satisfy both of the following requirements:",
    "(A) Be a potentially abusive tax shelter within the meaning of Section 6112 of the Internal Revenue Code.",
    "(B) With respect to which either of the following has occurred:",
    "(i) The Internal Revenue Service has imposed a penalty under Section 6700 or 6701 of the Internal Revenue Code.",
    "(ii) The Franchise Tax Board has imposed a penalty under Section 19177 or 19178.",
    "(2) “Innocent investor” means any individual (or the spouse or former spouse of that individual) that satisfies each of the following requirements:",
    "(A) Is liable for underpayment of any tax imposed under Part 10 (commencing with Section 17001) for any taxable year ending on or before December 31, 2000, that is attributable to ownership of an interest in an abusive tax shelter.",
    "(B) Had no responsibility for the creation, promotion, operation, management, or control of the abusive tax shelter.",
    "(C) During the tax years to which the underpayment described in subparagraph (A) relates, reasonably believed that the tax treatment of an item attributable to an abusive tax shelter was, more likely than not, the proper tax treatment.",
    "(3) “Principal residence” includes any property that qualifies as a declared homestead as defined in Section 704.910 of the Code of Civil Procedure.",
    "(d) Notification required by this section shall be made in the manner prescribed in forms and instructions of the Franchise Tax Board.",
    "(e) (1) If, after January 1, 2002, the Franchise Tax Board has received proceeds from the sale of a principal residence by either levy or the satisfaction of a lien, the amounts received shall be returned to the owner upon notification to the Franchise Tax Board that the residence was the principal residence of an innocent investor and substantiation as specified in subdivision (a) or (b). The notification shall be made in writing and shall be considered a request for the return of the proceeds from the sale of the principal residence.",
    "(2) If the Franchise Tax Board fails to mail notice of denial of the request for the return of the proceeds from the sale of the principal residence within six months after the date the request was submitted, the owner may, prior to the mailing of the notice of denial of the request, consider the request denied and may, in accordance with subdivision (f), bring an action against the Franchise Tax Board for the return of the proceeds from the sale of the principal residence.",
    "(3) Amounts returned pursuant to paragraph (1) shall include interest at the adjusted annual rate established under Section 19521 from the date the amounts are received by the Franchise Tax Board until the date the amounts are returned.",
    "(4) Any amounts required to be returned pursuant to this subdivision shall first be credited against any amount due from the owner (other than an underpayment of tax described in subparagraph (A) of paragraph (2) of subdivision (c)) and the balance, if any, shall be returned to the owner.",
    "(5) No amount may be credited or returned pursuant to this subdivision unless the notification and substantiation described in paragraph (1) occur before the expiration of the one-year period beginning on the date the proceeds are received by the Franchise Tax Board.",
    "(f) (1) If the Franchise Tax Board denies a request for the return of the proceeds from the sale of a principal residence, the owner of the residence may bring an action against the Franchise Tax Board for the return, in whole or in part, of the proceeds the Franchise Tax Board received by levy or in satisfaction of a lien.",
    "(2) The action described in paragraph (1) must be filed within one year from the date the proceeds are received by the Franchise Tax Board or within 90 days after the Franchise Tax Board notifies the owner of the denial of his or her request for the return of the proceeds from the sale of the principal residence, whichever period expires later.",
    "(3) Except as otherwise provided in this subdivision, an action brought pursuant to this subdivision shall be governed by the provisions of law applicable to an action authorized under Section 19382."]
  -- CA:21012@RTC21012.198815732
  | .ca21012 =>
    ["(a) If a person’s failure to make a timely return or payment is due to the person’s reasonable reliance on written advice from the board, the person may be relieved of the taxes assessed or any interest, additions to tax, and penalties added thereto, as follows:",
    "(1) Taxes shall only be relieved, and any interest, additions to tax, and penalties added thereto, if the person’s failure to make a timely return or payment was due to a person’s reasonable reliance on the written advice of a legal ruling by the chief counsel, and only if the board itself finds all the conditions satisfied.",
    "(2) In the event that the person relied on written advice of other than a chief counsel ruling, taxes shall not be relieved. Interest, additions to tax, and penalties may be waived if the board staff finds all the conditions satisfied.",
    "(b) For purposes of subdivision (a), all of the following conditions shall be satisfied:",
    "(1) The person or the person’s representative requested in writing that the board advise him or her whether a particular activity or transaction is subject to tax under the tax laws administered by that agency, and the specific facts and circumstances of the activity or transaction were fully described in the request. If the request is for a legal ruling, the request shall specifically so state.",
    "(2) The board responded in writing to the person regarding the written request for advice, stating whether or not the described activity or transaction is subject to tax, or stating the conditions under which the activity or transaction is subject to tax. In the case where a chief counsel ruling is issued, the ruling shall be signed by the chief counsel or his or her designee.",
    "(3) In reasonable reliance on the board’s written advice, the person did not remit the tax due.",
    "(4) The liability for taxes applied to a particular activity or transaction which occurred before the board rescinded or modified the advice so given, by sending written notice to the person of the rescinded or modified advice.",
    "(5) The tax consequences expressed in the board’s written advice were not subsequently changed by any of the following:",
    "(A) A change in statutory law or case law.",
    "(B) A change in federal interpretation in cases where the board’s written advice was predicated upon federal interpretation.",
    "(C) A change in material facts or circumstances relating to the taxpayer.",
    "(c) Any person seeking relief under this section shall file with the board all of the following:",
    "(1) A copy of the person’s written request to the board and a copy of the board’s written advice.",
    "(2) A statement signed under penalty of perjury, setting forth the facts on which the claim is based.",
    "(3) Any other information which the board may require.",
    "(d) Only the person making the written request shall be entitled to rely on the board’s written advice to that person.",
    "(e) If written advice is issued pursuant to this section, it shall include a declaration that the tax consequences expressed in the advice may be subject to change for any of the reasons specified in paragraph (5) of subdivision (b) and that it is the duty of the taxpayer to be aware of any of these possible changes.",
    "(f) This section does not apply if the taxpayer’s request for written advice pursuant to paragraph (1) of subdivision (b) contained a misrepresentation or omission of one or more material facts.",
    "(g) For purposes of subdivision (a), the board shall waive only that portion of tax, penalties, interest, and additions to tax attributable to the actions taken by the taxpayer after receipt of the written advice of the board which were in reasonable reliance on the written advice.",
    "(h) Chief counsel rulings shall be issued as provided in published guidelines."]
  -- CA:21013@RTC21013.199993134
  | .ca21013 =>
    ["(a) (1) Every taxpayer is entitled to be reimbursed for any reasonable fees and expenses related to an appeal before the State Board of Equalization if all of the following conditions are met:",
    "(A) The taxpayer files a claim for the fee and expenses with the State Board of Equalization.",
    "(B) The State Board of Equalization, in its sole discretion, finds that the action taken by the Franchise Tax Board staff was unreasonable.",
    "(2) For purposes of this section:",
    "(A) Fees and expenses related to an appeal before the State Board of Equalization do not include fees and expenses incurred in cases where an appeal has been filed, but resolved before the Franchise Tax Board’s written statement of its position has been submitted to the State Board of Equalization.",
    "(B) Fees may be awarded in excess of the fees paid or incurred if the fees are less than the reasonable fees because an individual representing the taxpayer is entitled to be reimbursed for no fee or for a fee which, taking into account all the facts and circumstances, is no more than a nominal fee. This subparagraph shall apply only if the award is paid to the individual or the individual’s employer.",
    "(b) (1) To determine whether the Franchise Tax Board staff has been unreasonable, the State Board of Equalization shall consider whether the Franchise Tax Board has established that its position in the appeal was substantially justified.",
    "(2) For purposes of paragraph (1), the position of the Franchise Tax Board shall be presumed not to be substantially justified if its staff did not follow its applicable published guidance in the appeal. This presumption may be rebutted.",
    "(3) For purposes of paragraph (2), the term “applicable published guidance” means either of the following:",
    "(A) A regulation, legal ruling, notice, information release, or announcement.",
    "(B) Any chief counsel ruling or determination letter issued to a taxpayer.",
    "(c) The amount of reimbursed fees and expenses shall be determined by the State Board of Equalization and shall be limited to the following:",
    "(1) Fees and expenses incurred after the date of a notice of proposed deficiency assessment or jeopardy assessment, or a denial of a claim for refund.",
    "(2) If the State Board of Equalization finds that the Franchise Tax Board staff was unreasonable with respect to certain issues but reasonable with respect to other issues, the amount of reimbursed fees and expenses shall be limited to those which relate to the issues where the Franchise Tax Board staff was unreasonable.",
    "(d) Any proposed determination by the State Board of Equalization pursuant to this section shall be available as a public record for at least 10 days prior to the effective date of that determination.",
    "(e) The amendments made by the act amending this subdivision are effective for fees and expenses incurred more than 180 days after the effective date of the act amending this subdivision."]
  -- CA:21016@RTC21016.199993135
  | .ca21016 =>
    ["(a) The board shall release any levy issued pursuant to Part 10.2 (commencing with Section 18401) on any property in the event of any circumstances deemed appropriate by the board, including, but not limited to, the following:",
    "(1) The expense of the sale process to the state exceeds the liability for which the levy is made.",
    "(2) The Taxpayers’ Rights Advocate orders the release of the levy upon his or her finding that the levy threatens the health or welfare of the taxpayer or his or her spouse and dependents or family.",
    "(3) The proceeds from the sale would not result in a reasonable reduction of the debt.",
    "(4) The levy was issued not in accordance with administrative procedures.",
    "(5) The taxpayer has entered into an installment payment agreement under Section 19008 to satisfy the tax liability for which the levy was made, unless that or another agreement allows for the levy.",
    "(6) The release of the levy will facilitate the collection of the tax liability or will be in the best interest of the taxpayer and the state.",
    "(b) The board shall not sell any seized property until it has first notified the taxpayer in writing of the exemptions from levy under Chapter 4 (commencing with Section 703.010) of Title 9 of the Code of Civil Procedure.",
    "(c) This section shall not apply to the seizure of any property as a result of a jeopardy assessment authorized by Article 5 (commencing with Section 19081) of Chapter 4 of Part 10.2.",
    "(d) In the case of a levy on salary or wages payable to or received by the taxpayer, in accordance with Chapter 5 (commencing with Section 706.010) of Division 2 of Title 9 of the Code of Civil Procedure, upon agreement with the taxpayer that the tax is not collectible, the board shall release the levy as soon as practicable. This subdivision shall not apply if the debt for which the levy is issued has been discharged from collectibility pursuant to Section 16301.6 of the Government Code, except if the debt is satisfied.",
    "(e) The amendments made by the act adding this subdivision are operative for salary or wages subject to levy on or after the effective date of the act adding this subdivision."]
  -- CA:21017@RTC21017.198815732
  | .ca21017 =>
    ["Exemptions from levy under Chapter 4 (commencing with Section 703.010) of Title 9 of the Code of Civil Procedure shall be adjusted for purposes of enforcing the collection of debts under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) of Division 2 to reflect changes in the California Consumer Price Index whenever the change is more than 5 percent higher than any previous adjustment."]
  -- CA:21018@RTC21018.20053495
  | .ca21018 =>
    ["(a) A person may file a claim with the board for reimbursement of charges or fees imposed on the person by an unrelated business entity as the direct result of an erroneous levy, erroneous processing action, or erroneous collection action by the board. Charges that may be reimbursed include an unrelated business entity’s usual and customary charge for complying with the levy instructions and reasonable charges for overdrafts that are a direct consequence of the erroneous levy, erroneous processing action, or erroneous collection action and are paid by the person and not waived by the unrelated business entity or otherwise reimbursed. Each claimant applying for reimbursement shall file a claim with the board which shall be in such form as may be prescribed by the board. In order for the board to grant a claim, the board shall determine that all of the following conditions have been satisfied:",
    "(1) The erroneous levy, erroneous processing action, or erroneous collection action was caused by an error made by the board.",
    "(2) Prior to the erroneous levy, erroneous processing action, or erroneous collection action, the person responded to all contacts by the board and provided the board with any requested information or documentation sufficient to establish the person’s position. This provision may be waived by the board for reasonable cause.",
    "(3) The charge or fee has not been waived by the unrelated business entity or otherwise reimbursed.",
    "(b) Claims pursuant to this section shall be filed within 90 days from the date of the erroneous levy, erroneous processing action, or erroneous collection action. Within 30 days from the date the claim is received, the board shall respond to the claim. If the board denies a claim, the claimant shall be notified in writing of the reason or reasons for the denial of the claim. The board may extend the period for filing a claim under this section.",
    "(c) Charges and fees that may be reimbursed under the authority of this section are limited to the usual and customary charges and fees imposed by a business entity in the ordinary course of business."]
  -- CA:21019@RTC21019.199760016
  | .ca21019 =>
    ["(a) At least 30 days prior to the filing or recording of liens under Chapter 14 (commencing with Section 7150) or Chapter 14.5 (commencing with Section 7220) of Division 7 of Title 1 of the Government Code, the board shall mail to the taxpayer a preliminary notice. The notice shall specify the statutory authority of the board for filing or recording the lien, indicate the earliest date on which the lien may be filed or recorded, and state the remedies available to the taxpayer to prevent the filing or recording of the lien. In the event tax liens are filed for the same liability in multiple counties, only one preliminary notice shall be sent.",
    "(b) The lien shall not be filed or recorded if the taxpayer demonstrates to the board by substantial evidence, within 30 days after receiving the notice, that a filing or recording of a lien would be in error. The preliminary notice required by this section shall not apply to jeopardy assessments authorized by Article 5 (commencing with Section 19081) of Chapter 4 of Part 10.2.",
    "(c) If after filing or recording the lien, the board determines that its action was in error, it shall mail a release to the taxpayer and the entity recording the lien as soon as possible, but not later than seven working days, after this determination or the receipt of the lien recording information, whichever is later. The release shall contain a statement that the lien was filed in error. If the erroneous lien is obstructing a lawful transaction, the board shall immediately issue a release of lien to the appropriate party. Upon the request of the taxpayer, a copy of the release shall be mailed to the major credit reporting companies in the county where the lien was filed.",
    "(d) The procedures described in subdivision (c) shall apply to liens that are filed or recorded in either of the following ways:",
    "(1) Not in accordance with administrative procedures.",
    "(2) After the taxpayer has entered into an installment payment agreement under Section 19008 to satisfy the tax liability for which the lien was filed or recorded, unless the agreement provides for the filing or recording of the lien.",
    "(e) If after filing or recording the lien, the board determines that a release of the lien will facilitate the collection of the tax liability or will be in the best interest of the taxpayer and the state, it shall mail a release of that lien to the taxpayer and the entity recording the lien. If the lien is obstructing a lawful transaction and its release will facilitate the collection of the tax liability, or will be in the best interest of the taxpayer and the state, the board shall immediately do both of the following:",
    "(1) Issue a release of lien to the appropriate party.",
    "(2) Upon the request of the taxpayer, mail a copy of the release to the credit reporting companies, financial institutions, or any creditor whose name and address is provided by the taxpayer.",
    "(f) This section shall not limit the circumstances in which the Franchise Tax Board may release a lien. The Franchise Tax Board may release a lien under any circumstances to facilitate the collection of the tax liability or, if that release is in the best interest of the taxpayer and state, and take any action associated with the release of that lien it deems appropriate.",
    "(g) The amendments made by the act adding this subdivision are operative on or after January 1, 1998."]
  -- CA:21020@RTC21020.198815732
  | .ca21020 =>
    ["For the purposes of Part 11 (commencing with Section 23001) of Division 2 only, a taxpayer shall not be suspended pursuant to Section 23301, 23301.5, or 23775 unless the board has mailed a notice preliminary to suspension which indicates that the taxpayer will be suspended by a date certain pursuant to Section 23301, 23301.5, or 23775, as the case may be. The notice preliminary to suspension shall be mailed to the taxpayer at least 60 days before the date certain."]
  -- CA:21021@RTC21021.201686290
  | .ca21021 =>
    ["(a) If any officer or employee of the board recklessly disregards board published procedures, a taxpayer aggrieved by that action or omission may bring an action for damages against the State of California in superior court.",
    "(b) In any action brought under subdivision (a), upon a finding of liability on the part of the State of California, the state shall be liable to the plaintiff in an amount equal to the sum of all of the following:",
    "(1) Actual and direct monetary damages sustained by the plaintiff as a result of the actions or omissions.",
    "(2) Reasonable litigation costs, as defined for purposes of Section 19717.",
    "(c) In the awarding of damages under subdivision (b), the court shall take into consideration the negligence or omissions, if any, on the part of the plaintiff which contributed to the damages.",
    "(d) Whenever it appears to the court that the taxpayer’s position in the proceedings brought under subdivision (a) is frivolous, the court may impose a penalty against the plaintiff in an amount not to exceed ten thousand dollars ($10,000). A penalty so imposed shall be paid upon notice and demand from the board and shall be collected as a tax imposed under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001)."]
  -- CA:21022@RTC21022.199760017
  | .ca21022 =>
    ["(a) Except as provided in subdivision (f), if any officer or employee of the board intentionally settles the determination or compromises the collection of any tax due from an attorney, certified public accountant, or tax preparer (as defined in subdivision (b) of Section 19169) representing a taxpayer, in exchange for information conveyed by the taxpayer to the attorney, certified public accountant, or tax preparer for purposes of obtaining advice concerning the taxpayer’s tax liability, the taxpayer may bring a civil action for damages against the State of California in superior court. The civil action shall be the exclusive remedy for recovering damages resulting from the acts described in this subdivision.",
    "(b) In any action brought under subdivision (a), upon the finding of liability on the part of the defendant, the defendant shall be liable to the plaintiff in an amount equal to the lesser of five hundred thousand dollars ($500,000) or the sum of all the following:",
    "(1) Actual, direct economic damages sustained by the plaintiff as a proximate result of the information disclosure.",
    "(2) The costs of the action.",
    "(c) Damages shall not include the taxpayer’s liability for any civil or criminal penalties or other losses attributable to incarceration or the imposition of other criminal sanctions.",
    "(d) Notwithstanding any other provision of law, an action to enforce liability created under this section may be brought without regard to the amount in controversy, and may be brought only within two years after the date the actions creating the liability would have been discovered by the exercise of reasonable care.",
    "(e) Upon certification of the executive officer of the board, or the executive officer’s delegate, that criminal charges have been filed against the taxpayer, the court before which an action under this section is pending shall stay all proceedings with respect to the action, pending the resolution of those criminal charges. Certification authorized by this subdivision shall comply with the requirements of Section 19542.",
    "(f) Subdivision (a) shall not apply to information conveyed to an attorney, certified public accountant, or tax preparer for the purpose of perpetrating a fraud or crime.",
    "(g) This section is operative for actions filed on or after January 1, 1998."]
  -- CA:21028@RTC21028.20094112
  | .ca21028 =>
    ["(a) (1) With respect to tax advice, the protections of confidentiality that apply to a communication between a client and an attorney, as set forth in Article 3 (commencing with Section 950) of Chapter 4 of Division 8 of the Evidence Code, also shall apply to a communication between a taxpayer and any federally authorized tax practitioner to the extent the communication would be considered a privileged communication if it were between a client and an attorney. A federally authorized tax practitioner has the legal obligation and duty to maintain confidentiality with respect to such communication.",
    "(2) Paragraph (1) may only be asserted in any noncriminal tax matter before the Franchise Tax Board.",
    "(3) For purposes of this section:",
    "(A) “Federally authorized tax practitioner” means any individual who is authorized under federal law to practice before the Internal Revenue Service if the practice is subject to federal regulation under Section 330 of Title 31 of the United States Code, as provided by federal law as of January 1, 2000.",
    "(B) “Tax advice” means advice given by an individual with respect to a state tax matter, which may include federal tax advice if it relates to the state tax matter. For purposes of this subparagraph, “federal tax advice” means advice given by an individual within the scope of his or her authority to practice before the federal Internal Revenue Service on noncriminal tax matters.",
    "(C) “Tax shelter” means a partnership or other entity, any investment plan or arrangement, or any other plan or arrangement if a significant purpose of that partnership, entity, plan, or arrangement is the avoidance or evasion of federal income tax or the avoidance or evasion of the tax imposed under Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001).",
    "(b) The privilege under subdivision (a) does not apply to any written communication between a federally authorized tax practitioner and any person, or any director, officer, employee, agent, or representative of the person, or any other person holding a capital or profits interest in the person in connection with the promotion of the direct or indirect participation of the person in any tax shelter (as defined in Section 6662(d)(2)(C)(ii) of the Internal Revenue Code as modified by substituting the phrase “income or franchise tax” for “Federal income tax”), or in any proceeding to revoke or otherwise discipline any license or right to practice by any governmental agency.",
    "(c) This section shall be operative for communications made on or after the effective date of the act adding this section."]
  -- CA:19521@RTC19521.20193839
  | .ca19521 =>
    ["(a) The rate established under this section (referred to in other code sections as “the adjusted annual rate”) shall be determined in accordance with Section 6621 of the Internal Revenue Code, except that:",
    "(1) (A) For taxpayers other than corporations, the overpayment rate specified in Section 6621(a)(1) of the Internal Revenue Code shall be modified to be equal to the underpayment rate determined under Section 6621(a)(2) of the Internal Revenue Code.",
    "(B) In the case of any corporation, for purposes of determining interest on overpayments for periods beginning before July 1, 2002, the overpayment rate specified in Section 6621(a)(1) of the Internal Revenue Code shall be modified to be equal to the underpayment rate determined under Section 6621(a)(2) of the Internal Revenue Code.",
    "(C) In the case of any corporation, for purposes of determining interest on overpayments for periods beginning on or after July 1, 2002, the overpayment rate specified in Section 6621(a)(1) of the Internal Revenue Code shall be modified to be the lesser of 5 percent or the bond equivalent rate of 13-week United States Treasury bills, determined as follows:",
    "(i) The bond equivalent rate of 13-week United States Treasury bills established at the first auction held during the month of January shall be utilized in determining the appropriate rate for the following July 1 to December 31, inclusive. Any such rate shall be rounded to the nearest full percent (or, if a multiple of one-half of 1 percent, that rate shall be increased to the next highest full percent).",
    "(ii) The bond equivalent rate of 13-week United States Treasury bills established at the first auction held during the month of July shall be utilized in determining the appropriate rate for the following January 1 to June 30, inclusive. Any such rate shall be rounded to the nearest full percent (or, if a multiple of one-half of 1 percent, that rate shall be increased to the next highest full percent).",
    "(2) The determination specified in Section 6621(b) of the Internal Revenue Code shall be modified to be determined semiannually as follows:",
    "(A) The rate for January shall apply during the following July through December, and",
    "(B) The rate for July shall apply during the following January through June.",
    "(b) (1) For purposes of this part, Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), Part 32 (commencing with Section 61000), Title 25 (commencing with Section 100800) of the Government Code, and any other provision of law referencing this method of computation, in computing the amount of any interest required to be paid by the state or by the taxpayer, or any other amount determined by reference to that amount of interest, that interest and that amount shall be compounded daily.",
    "(2) Paragraph (1) shall not apply for purposes of computing the amount of any addition to tax under Section 19136 or 19142.",
    "(c) Section 6621(c) of the Internal Revenue Code, relating to increase in underpayment rate for large corporate underpayments, is modified as follows:",
    "(1) The applicable date shall be the 30th day after the earlier of either of the following:",
    "(A) The date on which the proposed deficiency assessment is issued.",
    "(B) The date on which the notice and demand is sent.",
    "(2) This subdivision shall apply for purposes of determining interest for periods after December 31, 1991.",
    "(3) Section 6621(c)(2)(B)(iii) of the Internal Revenue Code shall apply for purposes of determining interest for periods after December 31, 1998.",
    "(d) Section 6621(d) of the Internal Revenue Code, relating to the elimination of interest on overlapping periods of tax overpayments and underpayments, shall not apply."]
  -- CA:19011@RTC19011.20008629
  | .ca19011 =>
    ["(a) All payments required under this part, regardless of the taxable year to which the payments apply shall be remitted to the Franchise Tax Board by electronic funds transfer pursuant to Division 11 (commencing with Section 11101) of the Commercial Code, once any of the following conditions are met:",
    "(1) With respect to any corporation, any installment payment of estimated tax made pursuant to Section 19025 or the payment made pursuant to Section 18604 with regard to an extension of time to file exceeds fifty thousand dollars ($50,000) in any taxable year beginning on or after January 1, 1991, or exceeds twenty thousand dollars ($20,000) in any taxable year beginning on or after January 1, 1995.",
    "(2) With respect to any corporation, the total tax liability exceeds two hundred thousand dollars ($200,000) in any taxable year beginning on or after January 1, 1991, or exceeds eighty thousand dollars ($80,000) in any taxable year beginning on or after January 1, 1995. For purposes of this section, total tax liability shall be the total tax liability as shown on the original return, after any adjustment made pursuant to Section 19051.",
    "(3) A taxpayer submits a request to the Franchise Tax Board and is granted permission to make electronic funds transfers.",
    "(b) A taxpayer required to remit payments to the Franchise Tax Board by electronic funds transfer may elect to discontinue making payments where the threshold requirements set forth in paragraphs (1) and (2) of subdivision (a) were not met for the preceding taxable year. The election shall be made in a form and manner prescribed by the Franchise Tax Board.",
    "(c) Any taxpayer required to remit payment by electronic funds transfer pursuant to this section who makes payment by other means shall pay a penalty of 10 percent of the amount paid, unless it is shown that the failure to make payment as required was for reasonable cause and was not the result of willful neglect.",
    "(d) Any taxpayer required to remit payments by electronic funds transfer pursuant to this section may request a waiver of those requirements from the Franchise Tax Board. The Franchise Tax Board may grant a waiver only if it determines that the particular amounts paid in excess of the threshold amounts established in this section were not representative of the taxpayer’s tax liability. If a taxpayer is granted a waiver, subsequent remittances by electronic funds transfer shall be required only on those terms set forth in the waiver.",
    "(e) The Franchise Tax Board shall accept remittances by electronic funds transfer pursuant to this section no later than January 1, 1993. Electronic funds transfer procedures, in addition to those described in subdivision (f), shall be as prescribed by the Franchise Tax Board. Payment is deemed complete on the date the electronic funds transfer is initiated, if settlement to the state’s demand account occurs on or before the banking day following the date the transfer is initiated. If settlement to the state’s demand account does not occur on or before the banking day following the date the transfer is initiated, payment is deemed to occur on the date settlement occurs.",
    "(f) For purposes of this section:",
    "(1) “Electronic funds transfer” means any transfer of funds, other than a transaction originated by check, draft, or similar paper instrument, that is initiated through an electronic terminal, telephonic instrument, or computer or magnetic tape, so as to order, instruct, or authorize a financial institution to debit or credit an account. Electronic funds transfer shall be accomplished by an automated clearinghouse debit, automated clearinghouse credit, a Federal Reserve Wire Transfer (Fedwire), or by an international funds transfer.",
    "(2) “Automated clearinghouse” means any federal reserve bank, or an organization established by agreement with the National Automated Clearing House Association, that operates as a clearinghouse for transmitting or receiving entries between banks or bank accounts and that authorizes an electronic transfer of funds between those banks or bank accounts.",
    "(3) “Automated clearinghouse debit” means a transaction in which any department of the state, through its designated depository bank, originates an automated clearinghouse transaction debiting the taxpayer’s bank account and crediting the state’s bank account for the amount of tax. Banking costs incurred for the automated clearinghouse debit transaction by the taxpayer shall be paid by the state.",
    "(4) “Automated clearinghouse credit” means an automated clearinghouse transaction in which the taxpayer, through its own bank, originates an entry crediting the state’s bank account and debiting its own bank account. Banking costs incurred by the state for the automated clearinghouse credit transaction may be charged to the taxpayer.",
    "(5) “Fedwire” means any transaction originated by the taxpayer and utilizing the national electronic payment system to transfer funds through federal reserve banks, pursuant to which the taxpayer debits its own bank account and credits the state’s bank account. Electronic funds transfers may be made by Fedwire only if prior approval is obtained from the Franchise Tax Board and the taxpayer is unable, for reasonable cause, to make payments pursuant to paragraph (3) or (4). Banking costs charged to the taxpayer and to the state may be charged to the taxpayer.",
    "(6) “International funds transfer” means any transaction originated by the taxpayer and utilizing the international electronic payment system to transfer funds, pursuant to which the taxpayer debits its own bank account and credits the state’s bank account.",
    "(7) In determining whether a payment or total tax liability exceeds the amounts established in subdivision (a), the income of all taxpayers whose income derived from, or attributable to, sources within this state is required to be determined by a combined report shall be aggregated and the total aggregate amount shall be considered to be the income of a single taxpayer for purposes of determining the payment or total tax liability of a single taxpayer."]
  -- CA:19011.5@RTC19011.5.200875167
  | .ca19011x5 =>
    ["(a) All payments required by an individual under this part, regardless of the taxable year to which the payments apply, made on or after January 1, 2009, shall be electronically remitted to the Franchise Tax Board in the form and manner prescribed by the Franchise Tax Board, once any of the following conditions are met by an individual:",
    "(1) Any installment payment of estimated tax made pursuant to this part in excess of twenty thousand dollars ($20,000), or any payment made pursuant to Section 18567 with regard to an extension of time to file that exceeds twenty thousand dollars ($20,000), for any taxable year beginning on or after January 1, 2009.",
    "(2) The total tax liability exceeds eighty thousand dollars ($80,000) in any taxable year beginning on or after January 1, 2009. For purposes of this section, total tax liability shall be the total tax liability as shown on the original return, after any adjustment made pursuant to Section 19051.",
    "(b) A taxpayer required to electronically remit payment to the Franchise Tax Board pursuant to this section may elect to discontinue making payments electronically where the threshold requirements set forth in paragraphs (1) and (2) of subdivision (a) were not met for the preceding taxable year. The election shall be made in a form and manner prescribed by the Franchise Tax Board.",
    "(c) Any taxpayer required to electronically remit payment pursuant to this section who makes payment by other means shall pay a penalty of 1 percent of the amount paid, unless it is shown that the failure to make payment as required was for reasonable cause and was not the result of willful neglect.",
    "(d) Any taxpayer required to electronically remit payments pursuant to this section may request a waiver of those requirements from the Franchise Tax Board. The Franchise Tax Board may grant a waiver only if it determines that the particular amounts paid in excess of the threshold amounts established in this section were not representative of the taxpayer’s tax liability. If the Franchise Tax Board grants a waiver to a taxpayer, the waiver shall be in writing, and subsequent electronic remittances shall be required only on those terms set forth in the written waiver.",
    "(e) For purposes of this section, Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any standard, criterion, procedure, determination, rule, notice, or guideline established or issued by the Franchise Tax Board pursuant to subdivision (a).",
    "(f) For purposes of this section, both of the following shall apply:",
    "(1) “Electronically remit” means to send payment through use of any of the electronic payment applications provided by the Franchise Tax Board, including, but not limited to, a pay by phone option, when made available by the Franchise Tax Board.",
    "(2) “Pay by phone” means a method that allows a taxpayer to authorize a transfer of funds from a financial institution using telephonic technology."]
  -- CA:30192@RTC30192.200092316
  | .ca30192 =>
    ["(a) “Electronic funds transfer” means any transfer of funds, other than a transaction originated by check, draft, or similar paper instrument, that is initiated through an electronic terminal, telephonic instrument, or computer or magnetic tape, so as to order, instruct, or authorize a financial institution to debit or credit an account. Electronic funds transfers shall be accomplished by an automated clearinghouse debit, an automated clearinghouse credit, or by Federal Reserve Wire Transfer (Fedwire).",
    "(b) “Automated clearinghouse” means any federal reserve bank, or an organization established in agreement with the National Automated Clearing House Association, that operates as a clearinghouse for transmitting or receiving entries between banks or bank accounts and which authorizes an electronic transfer of funds between these banks or bank accounts.",
    "(c) “Automated clearinghouse debit” means a transaction in which the state, through its designated depository bank, originates an automated clearinghouse transaction debiting the person’s bank account and crediting the state’s bank account for the amount of tax. Banking costs incurred for the automated clearinghouse debit transaction shall be paid by the state.",
    "(d) “Automated clearinghouse credit” means an automated clearinghouse transaction in which the person through his or her own bank, originates an entry crediting the state’s bank account and debiting his or her own bank account. Banking costs incurred for the automated clearinghouse credit transaction charged to the state shall be paid by the person originating the credit.",
    "(e) “Fedwire transfer” means any transaction originated by a person and utilizing the national electronic payment system to transfer funds through the federal reserve banks, when that person debits his or her own bank account and credits the state’s bank account. Electronic funds transfers pursuant to Section 30190 may be made by Fedwire only if payment cannot, for good cause, be made according to subdivision (a), and the use of Fedwire is preapproved by the board. Banking costs incurred for the Fedwire transaction charged to the person and to the state shall be paid by the person originating the transaction."]
  -- CA:40069@RTC40069.200092329
  | .ca40069 =>
    ["(a) “Electronic funds transfer” means any transfer of funds, other than a transaction originated by check, draft, or similar paper instrument, that is initiated through an electronic terminal, telephonic instrument, or computer or magnetic tape, so as to order, instruct, or authorize a financial institution to debit or credit an account. Electronic funds transfers shall be accomplished by an automated clearinghouse debit, an automated clearinghouse credit, or by Federal Reserve Wire Transfer (Fedwire).",
    "(b) “Automated clearinghouse” means any federal reserve bank, or an organization established in agreement with the National Automated Clearing House Association, that operates as a clearinghouse for transmitting or receiving entries between banks or bank accounts and which authorizes an electronic transfer of funds between these banks or bank accounts.",
    "(c) “Automated clearinghouse debit” means a transaction in which the state, through its designated depository bank, originates an automated clearinghouse transaction debiting the person’s bank account and crediting the state’s bank account for the amount of surcharge. Banking costs incurred for the automated clearinghouse debit transaction shall be paid by the state.",
    "(d) “Automated clearinghouse credit” means an automated clearinghouse transaction in which the person through his or her own bank, originates an entry crediting the state’s bank account and debiting his or her own bank account. Banking costs incurred for the automated clearinghouse credit transaction charged to the state shall be paid by the person originating the credit.",
    "(e) “Fedwire transfer” means any transaction originated by a person and utilizing the national electronic payment system to transfer funds through the federal reserve banks, when that person debits his or her own bank account and credits the state’s bank account. Electronic funds transfers pursuant to Section 40067 may be made by Fedwire only if payment cannot, for good cause, be made according to subdivision (a), and the use of Fedwire is preapproved by the board. Banking costs incurred for the Fedwire transaction charged to the person and to the state shall be paid by the person originating the transaction."]
  -- CA:43172@RTC43172.200092345
  | .ca43172 =>
    ["(a) “Electronic funds transfer” means any transfer of funds, other than a transaction originated by check, draft, or similar paper instrument, that is initiated through an electronic terminal, telephonic instrument, or computer or magnetic tape, so as to order, instruct, or authorize a financial institution to debit or credit an account. Electronic funds transfers shall be accomplished by an automated clearinghouse debit, an automated clearinghouse credit, or by Federal Reserve Wire Transfer (Fedwire).",
    "(b) “Automated clearinghouse” means any federal reserve bank, or an organization established in agreement with the National Automated Clearing House Association, that operates as a clearinghouse for transmitting or receiving entries between banks or bank accounts and which authorizes an electronic transfer of funds between these banks or bank accounts.",
    "(c) “Automated clearinghouse debit” means a transaction in which the state, through its designated depository bank, originates an automated clearinghouse transaction debiting the person’s bank account and crediting the state’s bank account for the amount of tax. Banking costs incurred for the automated clearinghouse debit transaction shall be paid by the state.",
    "(d) “Automated clearinghouse credit” means an automated clearinghouse transaction in which the person through his or her own bank, originates an entry crediting the state’s bank account and debiting his or her own bank account. Banking costs incurred for the automated clearinghouse credit transaction charged to the state shall be paid by the person originating the credit.",
    "(e) “Fedwire transfer” means any transaction originated by a person and utilizing the national electronic payment system to transfer funds through the federal reserve banks, when that person debits his or her own bank account and credits the state’s bank account. Electronic funds transfers pursuant to Section 43170 may be made by Fedwire only if payment cannot, for good cause, be made according to subdivision (a), and the use of Fedwire is preapproved by the board. Banking costs incurred for the Fedwire transaction charged to the person and to the state shall be paid by the person originating the transaction."]
  -- CA:60252@RTC60252.200092376
  | .ca60252 =>
    ["(a) “Electronic funds transfer” means any transfer of funds, other than a transaction originated by check, draft, or similar paper instrument, that is initiated through an electronic terminal, telephonic instrument, or computer or magnetic tape, so as to order, instruct, or authorize a financial institution to debit or credit an account. Electronic funds transfers shall be accomplished by an automated clearinghouse debit, an automated clearinghouse credit, or by Federal Reserve Wire Transfer (Fedwire).",
    "(b) “Automated clearinghouse” means any federal reserve bank, or an organization established in agreement with the National Automated Clearing House Association, that operates as a clearinghouse for transmitting or receiving entries between banks or bank accounts and which authorizes an electronic transfer of funds between these banks or bank accounts.",
    "(c) “Automated clearinghouse debit” means a transaction in which the state, through its designated depository bank, originates an automated clearinghouse transaction debiting the person’s bank account and crediting the state’s bank account for the amount of tax. Banking costs incurred for the automated clearinghouse debit transaction shall be paid by the state.",
    "(d) “Automated clearinghouse credit” means an automated clearinghouse transaction in which the person through his or her own bank, originates an entry crediting the state’s bank account and debiting his or her own bank account. Banking costs incurred for the automated clearinghouse credit transaction charged to the state shall be paid by the person originating the credit.",
    "(e) “Fedwire transfer” means any transaction originated by a person and utilizing the national electronic payment system to transfer funds through the federal reserve banks, when that person debits his or her own bank account and credits the state’s bank account. Electronic funds transfers pursuant to Section 60250 may be made by Fedwire only if payment cannot, for good cause, be made according to subdivision (a), and the use of Fedwire is preapproved by the board. Banking costs incurred for the Fedwire transaction charged to the person and to the state shall be paid by the person originating the transaction."]
  -- CA:8762@RTC8762.200092311
  | .ca8762 =>
    ["(a) “Electronic funds transfer” means any transfer of funds, other than a transaction originated by check, draft, or similar paper instrument, that is initiated through an electronic terminal, telephonic instrument, or computer or magnetic tape, so as to order, instruct, or authorize a financial institution to debit or credit an account. Electronic funds transfers shall be accomplished by an automated clearinghouse debit, an automated clearinghouse credit, or by Federal Reserve Wire Transfer (Fedwire).",
    "(b) “Automated clearinghouse” means any federal reserve bank, or an organization established in agreement with the National Automated Clearing House Association, that operates as a clearinghouse for transmitting or receiving entries between banks or bank accounts and which authorizes an electronic transfer of funds between these banks or bank accounts.",
    "(c) “Automated clearinghouse debit” means a transaction in which the state, through its designated depository bank, originates an automated clearinghouse transaction debiting the person’s bank account and crediting the state’s bank account for the amount of tax. Banking costs incurred for the automated clearinghouse debit transaction shall be paid by the state.",
    "(d) “Automated clearinghouse credit” means an automated clearinghouse transaction in which the person through his or her own bank, originates an entry crediting the state’s bank account and debiting his or her own bank account. Banking costs incurred for the automated clearinghouse credit transaction charged to the state shall be paid by the person originating the credit.",
    "(e) “Fedwire transfer” means any transaction originated by a person and utilizing the national electronic payment system to transfer funds through the federal reserve banks, when that person debits his or her own bank account and credits the state’s bank account. Electronic funds transfers pursuant to Section 8760 may be made by Fedwire only if payment cannot, for good cause, be made according to subdivision (a), and the use of Fedwire is preapproved by the board. Banking costs incurred for the Fedwire transaction charged to the person and to the state shall be paid by the person originating the transaction."]
  -- CA:45162@RTC45162.200092352
  | .ca45162 =>
    ["(a) “Electronic funds transfer” means any transfer of funds, other than a transaction originated by check, draft, or similar paper instrument, that is initiated through an electronic terminal, telephonic instrument, or computer or magnetic tape, so as to order, instruct, or authorize a financial institution to debit or credit an account. Electronic funds transfers shall be accomplished by an automated clearinghouse debit, an automated clearinghouse credit, or by Federal Reserve Wire Transfer (Fedwire).",
    "(b) “Automated clearinghouse” means any federal reserve bank, or an organization established in agreement with the National Automated Clearing House Association, that operates as a clearinghouse for transmitting or receiving entries between banks or bank accounts and which authorizes an electronic transfer of funds between these banks or bank accounts.",
    "(c) “Automated clearinghouse debit” means a transaction in which the state, through its designated depository bank, originates an automated clearinghouse transaction debiting the person’s bank account and crediting the state’s bank account for the amount of the fee. Banking costs incurred for the automated clearinghouse debit transaction shall be paid by the state.",
    "(d) “Automated clearinghouse credit” means an automated clearinghouse transaction in which the person through his or her own bank, originates an entry crediting the state’s bank account and debiting his or her own bank account. Banking costs incurred for the automated clearinghouse credit transaction charged to the state shall be paid by the person originating the credit.",
    "(e) “Fedwire transfer” means any transaction originated by a person and utilizing the national electronic payment system to transfer funds through the federal reserve banks, when that person debits his or her own bank account and credits the state’s bank account. Electronic funds transfers pursuant to Section 45160 may be made by Fedwire only if payment cannot, for good cause, be made according to subdivision (a), and the use of Fedwire is preapproved by the board. Banking costs incurred for the Fedwire transaction charged to the person and to the state shall be paid by the person originating the transaction."]
  -- CA:46162@RTC46162.200092358
  | .ca46162 =>
    ["(a) “Electronic funds transfer” means any transfer of funds, other than a transaction originated by check, draft, or similar paper instrument, that is initiated through an electronic terminal, telephonic instrument, or computer or magnetic tape, so as to order, instruct, or authorize a financial institution to debit or credit an account. Electronic funds transfers shall be accomplished by an automated clearinghouse debit, an automated clearinghouse credit, or by Federal Reserve Wire Transfer (Fedwire).",
    "(b) “Automated clearinghouse” means any federal reserve bank, or an organization established in agreement with the National Automated Clearing House Association, that operates as a clearinghouse for transmitting or receiving entries between banks or bank accounts and which authorizes an electronic transfer of funds between these banks or bank accounts.",
    "(c) “Automated clearinghouse debit” means a transaction in which the state, through its designated depository bank, originates an automated clearinghouse transaction debiting the person’s bank account and crediting the state’s bank account for the amount of the fee. Banking costs incurred for the automated clearinghouse debit transaction shall be paid by the state.",
    "(d) “Automated clearinghouse credit” means an automated clearinghouse transaction in which the person through his or her own bank, originates an entry crediting the state’s bank account and debiting his or her own bank account. Banking costs incurred for the automated clearinghouse credit transaction charged to the state shall be paid by the person originating the credit.",
    "(e) “Fedwire transfer” means any transaction originated by a person and utilizing the national electronic payment system to transfer funds through the federal reserve banks, when that person debits his or her own bank account and credits the state’s bank account. Electronic funds transfers pursuant to Section 46160 may be made by Fedwire only if payment cannot, for good cause, be made according to subdivision (a), and the use of Fedwire is preapproved by the board. Banking costs incurred for the Fedwire transaction charged to the person and to the state shall be paid by the person originating the transaction."]
  -- CA:50112.9@RTC50112.9.200092365
  | .ca50112x9 =>
    ["(a) “Electronic funds transfer” means any transfer of funds, other than a transaction originated by check, draft, or similar paper instrument, that is initiated through an electronic terminal, telephonic instrument, or computer or magnetic tape, so as to order, instruct, or authorize a financial institution to debit or credit an account. Electronic funds transfers shall be accomplished by an automated clearinghouse debit, an automated clearinghouse credit, or by Federal Reserve Wire Transfer (Fedwire).",
    "(b) “Automated clearinghouse” means any federal reserve bank, or an organization established in agreement with the National Automated Clearing House Association, that operates as a clearinghouse for transmitting or receiving entries between banks or bank accounts and which authorizes an electronic transfer of funds between these banks or bank accounts.",
    "(c) “Automated clearinghouse debit” means a transaction in which the state, through its designated depository bank, originates an automated clearinghouse transaction debiting the person’s bank account and crediting the state’s bank account for the amount of the fee. Banking costs incurred for the automated clearinghouse debit transaction shall be paid by the state.",
    "(d) “Automated clearinghouse credit” means an automated clearinghouse transaction in which the person through his or her own bank, originates an entry crediting the state’s bank account and debiting his or her own bank account. Banking costs incurred for the automated clearinghouse credit transaction charged to the state shall be paid by the person originating the credit.",
    "(e) “Fedwire transfer” means any transaction originated by a person and utilizing the national electronic payment system to transfer funds through the federal reserve banks, when that person debits his or her own bank account and credits the state’s bank account. Electronic funds transfers pursuant to Section 50112.7 may be made by Fedwire only if payment cannot, for good cause, be made according to subdivision (a), and the use of Fedwire is preapproved by the board. Banking costs incurred for the Fedwire transaction charged to the person and to the state shall be paid by the person originating the transaction."]
  -- CA:55052@RTC55052.200092371
  | .ca55052 =>
    ["(a) “Electronic funds transfer” means any transfer of funds, other than a transaction originated by check, draft, or similar paper instrument, that is initiated through an electronic terminal, telephonic instrument, or computer or magnetic tape, so as to order, instruct, or authorize a financial institution to debit or credit an account. Electronic funds transfers shall be accomplished by an automated clearinghouse debit, an automated clearinghouse credit, or by Federal Reserve Wire Transfer (Fedwire).",
    "(b) “Automated clearinghouse” means any federal reserve bank, or an organization established in agreement with the National Automated Clearing House Association, that operates as a clearinghouse for transmitting or receiving entries between banks or bank accounts and which authorizes an electronic transfer of funds between these banks or bank accounts.",
    "(c) “Automated clearinghouse debit” means a transaction in which the state, through its designated depository bank, originates an automated clearinghouse transaction debiting the person’s bank account and crediting the state’s bank account for the amount of the fee. Banking costs incurred for the automated clearinghouse debit transaction shall be paid by the state.",
    "(d) “Automated clearinghouse credit” means an automated clearinghouse transaction in which the person through his or her own bank, originates an entry crediting the state’s bank account and debiting his or her own bank account. Banking costs incurred for the automated clearinghouse credit transaction charged to the state shall be paid by the person originating the credit.",
    "(e) “Fedwire transfer” means any transaction originated by a person and utilizing the national electronic payment system to transfer funds through the federal reserve banks, when that person debits his or her own bank account and credits the state’s bank account. Electronic funds transfers pursuant to Section 55050 may be made by Fedwire only if payment cannot, for good cause, be made according to subdivision (a), and the use of Fedwire is preapproved by the board. Banking costs incurred for the Fedwire transaction charged to the person and to the state shall be paid by the person originating the transaction."]
  -- CA:32262@RTC32262.200092325
  | .ca32262 =>
    ["(a) “Electronic funds transfer” means any transfer of funds, other than a transaction originated by check, draft, or similar paper instrument, that is initiated through an electronic terminal, telephonic instrument, or computer or magnetic tape, so as to order, instruct, or authorize a financial institution to debit or credit an account. Electronic funds transfers shall be accomplished by an automated clearinghouse debit, an automated clearinghouse credit, or by Federal Reserve Wire Transfer (Fedwire).",
    "(b) “Automated clearinghouse” means any federal reserve bank, or an organization established in agreement with the National Automated Clearing House Association, that operates as a clearinghouse for transmitting or receiving entries between banks or bank accounts and which authorizes an electronic transfer of funds between these banks or bank accounts.",
    "(c) “Automated clearinghouse debit” means a transaction in which the state, through its designated depository bank, originates an automated clearinghouse transaction debiting the person’s bank account and crediting the state’s bank account for the amount of tax. Banking costs incurred for the automated clearinghouse debit transaction shall be paid by the state.",
    "(d) “Automated clearinghouse credit” means an automated clearinghouse transaction in which the person through his or her own bank originates an entry crediting the state’s bank account and debiting his or her own bank account. Banking costs incurred for the automated clearinghouse credit transaction charged to the state shall be paid by the person originating the credit.",
    "(e) “Fedwire transfer” means any transaction originated by a person and utilizing the national electronic payment system to transfer funds through the federal reserve banks, when that person debits his or her own bank account and credits the state’s bank account. Electronic funds transfers pursuant to Section 32260 may be made by Fedwire only if payment cannot, for good cause, be made according to subdivision (a), and the use of Fedwire is preapproved by the board. Banking costs incurred for the Fedwire transaction charged to the person and to the state shall be paid by the person originating the transaction."]
  -- CA:41062@RTC41062.202143276
  | .ca41062 =>
    ["(a) “Electronic funds transfer” means any transfer of funds, other than a transaction originated by check, draft, or similar paper instrument, that is initiated through an electronic terminal, telephonic instrument, or computer or magnetic tape, so as to order, instruct, or authorize a financial institution to debit or credit an account. Electronic funds transfers shall be accomplished by an automated clearinghouse debit, an automated clearinghouse credit, or by Federal Reserve Wire Transfer (Fedwire).",
    "(b) “Automated clearinghouse” means any federal reserve bank, or an organization established in agreement with the National Automated Clearing House Association, that operates as a clearinghouse for transmitting or receiving entries between banks or bank accounts and which authorizes an electronic transfer of funds between these banks or bank accounts.",
    "(c) “Automated clearinghouse debit” means a transaction in which the state, through its designated depository bank, originates an automated clearinghouse transaction debiting the person’s bank account and crediting the state’s bank account for the amount of the surcharge. Banking costs incurred for the automated clearinghouse debit transaction shall be paid by the state.",
    "(d) “Automated clearinghouse credit” means an automated clearinghouse transaction in which the person through their own bank, originates an entry crediting the state’s bank account and debiting the person’s own bank account. Banking costs incurred for the automated clearinghouse credit transaction charged to the state shall be paid by the person originating the credit.",
    "(e) “Fedwire transfer” means any transaction originated by a person and utilizing the national electronic payment system to transfer funds through the federal reserve banks, when that person debits their own bank account and credits the state’s bank account. Electronic funds transfers pursuant to Section 41060 may be made by Fedwire only if payment cannot, for good cause, be made according to subdivision (a), and the use of Fedwire is preapproved by the department. Banking costs incurred for the Fedwire transaction charged to the person and to the state shall be paid by the person originating the transaction."]
  -- CA:7659.92@RTC7659.92.200125113
  | .ca7659x92 =>
    ["(a) “Electronic funds transfer” means any transfer of funds, other than a transaction originated by check, draft, or similar paper instrument, that is initiated through an electronic terminal, telephonic instrument, or computer or magnetic tape, so as to order, instruct, or authorize a financial institution to debit or credit an account. Electronic funds transfers shall be accomplished by an automated clearinghouse debit, an automated clearinghouse credit, or by Federal Reserve Wire Transfer (Fedwire).",
    "(b) “Automated clearinghouse” means any federal reserve bank, or an organization established in agreement with the National Automated Clearing House Association, that operates as a clearinghouse for transmitting or receiving entries between banks or bank accounts and which authorizes an electronic transfer of funds between these banks or bank accounts.",
    "(c) “Automated clearinghouse debit” means a transaction in which the state, through its designated depository bank, originates an automated clearinghouse transaction debiting the person’s bank account and crediting the state’s bank account for the amount of tax. Banking costs incurred for the automated clearinghouse debit transaction shall be paid by the state.",
    "(d) “Automated clearinghouse credit” means an automated clearinghouse transaction in which the person, through his or her own bank, originates an entry crediting the state’s bank account and debiting his or her own bank account. Banking costs incurred for the automated clearinghouse credit transaction charged to the state shall be paid by the person originating the credit.",
    "(e) “Fedwire transfer” means any transaction originated by a person and utilizing the national electronic payment system to transfer funds through the federal reserve banks, when that person debits his or her own bank account and credits the state’s bank account. Electronic funds transfers pursuant to Section 7659.9 may be made by Fedwire only if payment cannot, for good cause, be made according to subdivision (a), and the use of Fedwire is preapproved by the board. Banking costs incurred for the Fedwire transaction charged to the person and to the state shall be paid by the person originating the transaction."]
end TaxLaw.StateProcedureExciseErrorExpenseLaw
