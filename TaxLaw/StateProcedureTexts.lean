import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.StateProcedureLaw
open Lean

inductive Code where
  | ca30178x3
  | ca32402x2
  | ca40112x2
  | ca41101x2
  | ca43452x2
  | ca45652x2
  | ca46502x2
  | ca50140x2
  | ca55222x2
  | ca60522x2
  | ca9152x2
  | ca30367
  | ca32406
  | ca38607
  | ca40117
  | ca41106
  | ca43456
  | ca45656
  | ca50142x2
  | ca55226
  | ca60525
  | ca8131
  | ca9156
  | ca46507
  | ca11553x5
  | ca30362x1
  | ca38602x5
  | ca40112x1
  | ca43452x1
  | ca45652x1
  | ca60522x1
  | ca8128x1
  | ca9152x1
  | ca32402x1
  | ca41101x1
  | ca46502x1
  | ca50140x1
  | ca55222x1
  | ca30207x1
  | ca32272x1
  | ca38418
  | ca40078
  | ca41077
  | ca46204
  | ca55063
  | ca60316
  | ca7675x1
  | ca8782x1
  | ca43203
  | ca32431
  | ca43481
  | ca45751
  | ca46541
  | ca50150
  | ca55261
  | ca8171
  | ca40135
  | ca41114x1
  | ca60561
  | ca9181
  | ca30381
  | ca38621
  | ca30382
  | ca32432
  | ca40136
  | ca41114x2
  | ca43482
  | ca45754
  | ca46542
  | ca50150x1
  | ca55262
  | ca60562
  | ca8172
  | ca9182
  | ca32433
  | ca40137
  | ca41114x3
  | ca43483
  | ca45753
  | ca46543
  | ca50150x2
  | ca60563
  | ca30383
  | ca8173
  | ca9183
  | ca30384
  | ca32432x5
  | ca38624
  | ca45752
  | ca46544
  | ca50150x5
  | ca55262x5
  | ca60564
  | ca8174
  | ca9184
  | ca43484
  | ca30457
  | ca32458
  | ca43507
  | ca45855x6
  | ca46607
  | ca50155x6
  | ca55306
  | ca60611
  | ca8258
  | ca9259
  | ca41133
  | ca30457x1
  | ca32458x1
  | ca60611x1
  | ca8258x1
  | ca9259x1
  | ca41133x1
  | ca43507x1
  | ca45855x6x1
  | ca46607x1
  | ca50155x6x1
  | ca55306x1
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .ca30178x3 => "30178.3"
  | .ca32402x2 => "32402.2"
  | .ca40112x2 => "40112.2"
  | .ca41101x2 => "41101.2"
  | .ca43452x2 => "43452.2"
  | .ca45652x2 => "45652.2"
  | .ca46502x2 => "46502.2"
  | .ca50140x2 => "50140.2"
  | .ca55222x2 => "55222.2"
  | .ca60522x2 => "60522.2"
  | .ca9152x2 => "9152.2"
  | .ca30367 => "30367"
  | .ca32406 => "32406"
  | .ca38607 => "38607"
  | .ca40117 => "40117"
  | .ca41106 => "41106"
  | .ca43456 => "43456"
  | .ca45656 => "45656"
  | .ca50142x2 => "50142.2"
  | .ca55226 => "55226"
  | .ca60525 => "60525"
  | .ca8131 => "8131"
  | .ca9156 => "9156"
  | .ca46507 => "46507"
  | .ca11553x5 => "11553.5"
  | .ca30362x1 => "30362.1"
  | .ca38602x5 => "38602.5"
  | .ca40112x1 => "40112.1"
  | .ca43452x1 => "43452.1"
  | .ca45652x1 => "45652.1"
  | .ca60522x1 => "60522.1"
  | .ca8128x1 => "8128.1"
  | .ca9152x1 => "9152.1"
  | .ca32402x1 => "32402.1"
  | .ca41101x1 => "41101.1"
  | .ca46502x1 => "46502.1"
  | .ca50140x1 => "50140.1"
  | .ca55222x1 => "55222.1"
  | .ca30207x1 => "30207.1"
  | .ca32272x1 => "32272.1"
  | .ca38418 => "38418"
  | .ca40078 => "40078"
  | .ca41077 => "41077"
  | .ca46204 => "46204"
  | .ca55063 => "55063"
  | .ca60316 => "60316"
  | .ca7675x1 => "7675.1"
  | .ca8782x1 => "8782.1"
  | .ca43203 => "43203"
  | .ca32431 => "32431"
  | .ca43481 => "43481"
  | .ca45751 => "45751"
  | .ca46541 => "46541"
  | .ca50150 => "50150"
  | .ca55261 => "55261"
  | .ca8171 => "8171"
  | .ca40135 => "40135"
  | .ca41114x1 => "41114.1"
  | .ca60561 => "60561"
  | .ca9181 => "9181"
  | .ca30381 => "30381"
  | .ca38621 => "38621"
  | .ca30382 => "30382"
  | .ca32432 => "32432"
  | .ca40136 => "40136"
  | .ca41114x2 => "41114.2"
  | .ca43482 => "43482"
  | .ca45754 => "45754"
  | .ca46542 => "46542"
  | .ca50150x1 => "50150.1"
  | .ca55262 => "55262"
  | .ca60562 => "60562"
  | .ca8172 => "8172"
  | .ca9182 => "9182"
  | .ca32433 => "32433"
  | .ca40137 => "40137"
  | .ca41114x3 => "41114.3"
  | .ca43483 => "43483"
  | .ca45753 => "45753"
  | .ca46543 => "46543"
  | .ca50150x2 => "50150.2"
  | .ca60563 => "60563"
  | .ca30383 => "30383"
  | .ca8173 => "8173"
  | .ca9183 => "9183"
  | .ca30384 => "30384"
  | .ca32432x5 => "32432.5"
  | .ca38624 => "38624"
  | .ca45752 => "45752"
  | .ca46544 => "46544"
  | .ca50150x5 => "50150.5"
  | .ca55262x5 => "55262.5"
  | .ca60564 => "60564"
  | .ca8174 => "8174"
  | .ca9184 => "9184"
  | .ca43484 => "43484"
  | .ca30457 => "30457"
  | .ca32458 => "32458"
  | .ca43507 => "43507"
  | .ca45855x6 => "45855.6"
  | .ca46607 => "46607"
  | .ca50155x6 => "50155.6"
  | .ca55306 => "55306"
  | .ca60611 => "60611"
  | .ca8258 => "8258"
  | .ca9259 => "9259"
  | .ca41133 => "41133"
  | .ca30457x1 => "30457.1"
  | .ca32458x1 => "32458.1"
  | .ca60611x1 => "60611.1"
  | .ca8258x1 => "8258.1"
  | .ca9259x1 => "9259.1"
  | .ca41133x1 => "41133.1"
  | .ca43507x1 => "43507.1"
  | .ca45855x6x1 => "45855.6.1"
  | .ca46607x1 => "46607.1"
  | .ca50155x6x1 => "50155.6.1"
  | .ca55306x1 => "55306.1"

def Code.words : Code → List String
  -- CA:30178.3@RTC30178.3.20063648
  | .ca30178x3 =>
    ["Notwithstanding Section 30178, a refund of an overpayment of any tax, penalty, or interest collected by the board by means of levy, through the use of liens, or by other enforcement procedures, shall be approved if a claim for a refund is filed within three years of the date of an overpayment."]
  -- CA:32402.2@RTC32402.2.200636411
  | .ca32402x2 =>
    ["Notwithstanding Section 32402, a refund of an overpayment of any tax, penalty, or interest collected by the board by means of levy, through the use of liens, or by other enforcement procedures, shall be approved if a claim for a refund is filed within three years of the date of an overpayment."]
  -- CA:40112.2@RTC40112.2.200636415
  | .ca40112x2 =>
    ["Notwithstanding Section 40112, a refund of an overpayment of any surcharge, penalty, or interest collected by the board by means of levy, through the use of liens, or by other enforcement procedures, shall be approved if a claim for a refund is filed within three years of the date of an overpayment."]
  -- CA:41101.2@RTC41101.2.2021432103
  | .ca41101x2 =>
    ["Notwithstanding Section 41101, a refund of an overpayment of any surcharge, penalty, or interest collected by the department by means of levy, through the use of liens, or by other enforcement procedures, shall be approved if a claim for a refund is filed within three years of the date of an overpayment."]
  -- CA:43452.2@RTC43452.2.200636422
  | .ca43452x2 =>
    ["Notwithstanding Section 43452, a refund of an overpayment of any tax, penalty, or interest collected by the board by means of levy, through the use of liens, or by other enforcement procedures, shall be approved if a claim for a refund is filed within three years of the date of an overpayment."]
  -- CA:45652.2@RTC45652.2.200636425
  | .ca45652x2 =>
    ["Notwithstanding Section 45652, a refund of an overpayment of any fee, penalty, or interest collected by the board by means of levy, through the use of liens, or by other enforcement procedures, shall be approved if a claim for a refund is filed within three years of the date of an overpayment."]
  -- CA:46502.2@RTC46502.2.200636428
  | .ca46502x2 =>
    ["Notwithstanding Section 46502, a refund of an overpayment of any fee, penalty, or interest collected by the board by means of levy, through the use of liens, or by other enforcement procedures, shall be approved if a claim for a refund is filed within three years of the date of an overpayment."]
  -- CA:50140.2@RTC50140.2.200636431
  | .ca50140x2 =>
    ["Notwithstanding Section 50140, a refund of an overpayment of any fee, penalty, or interest collected by the board by means of levy, through the use of liens, or by other enforcement procedures, shall be approved if a claim for a refund is filed within three years of the date of an overpayment."]
  -- CA:55222.2@RTC55222.2.200636433
  | .ca55222x2 =>
    ["Notwithstanding Section 55222, a refund of an overpayment of any fee, penalty, or interest collected by the board by means of levy, through the use of liens, or by other enforcement procedures, shall be approved if a claim for a refund is filed within three years of the date of an overpayment."]
  -- CA:60522.2@RTC60522.2.200636441
  | .ca60522x2 =>
    ["Notwithstanding Section 60522, a refund of an overpayment of any tax, penalty, or interest collected by the board by means of levy, through the use of liens, or by other enforcement procedures, shall be approved if a claim for a refund is filed within three years of the date of an overpayment."]
  -- CA:9152.2@RTC9152.2.20063646
  | .ca9152x2 =>
    ["Notwithstanding Section 9152, a refund of an overpayment of any tax, penalty, or interest collected by the board by means of levy, through the use of liens, or by other enforcement procedures, shall be approved if a claim for a refund is filed within three years of the date of an overpayment."]
  -- CA:30367@RTC30367.19984206
  | .ca30367 =>
    ["(a) If the board determines that any overpayment has been made intentionally or by reason of carelessness, it shall not allow any interest thereon.",
    "(b) If any person who has filed a claim for refund requests the board to defer action on the claim, the board, as a condition to deferring action, may require the claimant to waive interest for the period during which the person requests the board to defer action on the claim."]
  -- CA:32406@RTC32406.19984207
  | .ca32406 =>
    ["(a) If the board determines that any overpayment has been made intentionally or by reason of carelessness, it shall not allow any interest thereon.",
    "(b) If any person who has filed a claim for refund requests the board to defer action on the claim, the board, as a condition to deferring action, may require the claimant to waive interest for the period during which the person requests the board to defer action on the claim."]
  -- CA:38607@RTC38607.1976176
  | .ca38607 =>
    ["(a) If the board determines that any overpayment has been made intentionally or by reason of carelessness, it shall not allow any interest thereon.",
    "(b) If any person who has filed a claim for refund requests the board to defer action on the claim, the board, as a condition to deferring action, may require the claimant to waive interest for the period during which the person requests the board to defer action on the claim."]
  -- CA:40117@RTC40117.19984208
  | .ca40117 =>
    ["(a) If the board determines that any overpayment has been made intentionally or by reason of carelessness, it shall not allow any interest thereon.",
    "(b) If any person who has filed a claim for refund requests the board to defer action on the claim, the board, as a condition to deferring action, may require the claimant to waive interest for the period during which the person requests the board to defer action on the claim."]
  -- CA:41106@RTC41106.2021432106
  | .ca41106 =>
    ["(a) If the department determines that any overpayment has been made intentionally or by reason of carelessness, it shall not allow any interest thereon.",
    "(b) If any person who has filed a claim for refund requests the department to defer action on the claim, the department, as a condition to deferring action, may require the claimant to waive interest for the period during which the person requests the department to defer action on the claim."]
  -- CA:43456@RTC43456.199842010
  | .ca43456 =>
    ["(a) If the board determines that any overpayment has been made intentionally or by reason of carelessness, it shall not allow any interest thereon.",
    "(b) If any person who has filed a claim for refund requests the board to defer action on the claim, the board, as a condition to deferring action, may require the claimant to waive interest for the period during which the person requests the board to defer action on the claim."]
  -- CA:45656@RTC45656.199842011
  | .ca45656 =>
    ["(a) If the board determines that any overpayment has been made intentionally or by reason of carelessness, it shall not allow any interest thereon.",
    "(b) If any person who has filed a claim for refund requests the board to defer action on the claim, the board, as a condition to deferring action, may require the claimant to waive interest for the period during which the person requests the board to defer action on the claim."]
  -- CA:50142.2@RTC50142.2.199842013
  | .ca50142x2 =>
    ["(a) If the board determines that any overpayment has been made intentionally or by reason of carelessness, it shall not allow any interest thereon.",
    "(b) If any person who has filed a claim for refund requests the board to defer action on the claim, the board, as a condition to deferring action, may require the claimant to waive interest for the period during which the person requests the board to defer action on the claim."]
  -- CA:55226@RTC55226.199842014
  | .ca55226 =>
    ["(a) If the board determines that any overpayment has been made intentionally or by reason of carelessness, it shall not allow any interest thereon.",
    "(b) If any person who has filed a claim for refund requests the board to defer action on the claim, the board, as a condition to deferring action, may require the claimant to waive interest for the period during which the person requests the board to defer action on the claim."]
  -- CA:60525@RTC60525.199842015
  | .ca60525 =>
    ["(a) If the board determines that any overpayment has been made intentionally or by reason of carelessness, it shall not allow any interest thereon.",
    "(b) If any person who has filed a claim for refund requests the board to defer action on the claim, the board, as a condition to deferring action, may require the claimant to waive interest for the period during which the person requests the board to defer action on the claim."]
  -- CA:8131@RTC8131.19984202
  | .ca8131 =>
    ["(a) If the board determines that any overpayment has been made intentionally or by reason of carelessness, it shall not allow any interest thereon.",
    "(b) If any person who has filed a claim for refund requests the board to defer action on the claim, the board, as a condition to deferring action, may require the claimant to waive interest for the period during which the person requests the board to defer action on the claim."]
  -- CA:9156@RTC9156.19984203
  | .ca9156 =>
    ["(a) If the board determines that any overpayment has been made intentionally or by reason of carelessness, it shall not allow any interest thereon.",
    "(b) If any person who has filed a claim for refund requests the board to defer action on the claim, the board, as a condition to deferring action, may require the claimant to waive interest for the period during which the person requests the board to defer action on the claim."]
  -- CA:46507@RTC46507.199842012
  | .ca46507 =>
    ["(a) If the board determines that any overpayment has been made intentionally or by reasons of carelessness, it shall not allow any interest thereon.",
    "(b) If any person who has filed a claim for refund requests the board to defer action on the claim, the board, as a condition to deferring action, may require the claimant to waive interest for the period during which the person requests the board to defer action on the claim."]
  -- CA:11553.5@RTC11553.5.2000105221
  | .ca11553x5 =>
    ["(a) The limitation period specified in Section 11553 shall be suspended during any period of a person’s life that the person is financially disabled.",
    "(b) (1) For purposes of subdivision (a), a person is financially disabled if the person is unable to manage his or her financial affairs by reason of medically determinable physical or mental impairment of the person which can be expected to result in death or which has lasted or can be expected to last for a continuous period of not less than 12 months. A person shall not be considered to have an impairment unless proof of the existence thereof is furnished in the form and manner as the board may require.",
    "(2) A person shall not be treated as financially disabled during any period that the person’s spouse or any other person is authorized to act on behalf of the person in financial matters.",
    "(c) This section applies to periods of disability commencing before, on, or after the effective date of the act adding this section, but does not apply to any claim for refund that (without regard to this section) is barred by the operation or rule of law, including res judicata, as of the effective date of the act adding this section."]
  -- CA:30362.1@RTC30362.1.2000105227
  | .ca30362x1 =>
    ["(a) The limitation period specified in Section 30362 shall be suspended during any period of a person’s life that the person is financially disabled.",
    "(b) (1) For purposes of subdivision (a), a person is financially disabled if the person is unable to manage his or her financial affairs by reason of medically determinable physical or mental impairment of the person which can be expected to result in death or which has lasted or can be expected to last for a continuous period of not less than 12 months. A person shall not be considered to have an impairment unless proof of the existence thereof is furnished in the form and manner as the board may require.",
    "(2) A person shall not be treated as financially disabled during any period that the person’s spouse or any other person is authorized to act on behalf of the person in financial matters.",
    "(c) This section applies to periods of disability commencing before, on, or after the effective date of the act adding this section, but does not apply to any claim for refund that (without regard to this section) is barred by the operation or rule of law, including res judicata, as of the effective date of the act adding this section."]
  -- CA:38602.5@RTC38602.5.2000105239
  | .ca38602x5 =>
    ["(a) The limitation period specified in Section 38602 shall be suspended during any period of a person’s life that the person is financially disabled.",
    "(b) (1) For purposes of subdivision (a), a person is financially disabled if the person is unable to manage his or her financial affairs by reason of medically determinable physical or mental impairment of the person which can be expected to result in death or which has lasted or can be expected to last for a continuous period of not less than 12 months. A person shall not be considered to have an impairment unless proof of the existence thereof is furnished in the form and manner as the board may require.",
    "(2) A person shall not be treated as financially disabled during any period that the person’s spouse or any other person is authorized to act on behalf of the person in financial matters.",
    "(c) This section applies to periods of disability commencing before, on, or after the effective date of the act adding this section, but does not apply to any claim for refund that (without regard to this section) is barred by the operation or rule of law, including res judicata, as of the effective date of the act adding this section."]
  -- CA:40112.1@RTC40112.1.2000105242
  | .ca40112x1 =>
    ["(a) The limitation period specified in Section 40112 shall be suspended during any period of a person’s life that the person is financially disabled.",
    "(b) (1) For purposes of subdivision (a), a person is financially disabled if the person is unable to manage his or her financial affairs by reason of medically determinable physical or mental impairment of the person which can be expected to result in death or which has lasted or can be expected to last for a continuous period of not less than 12 months. A person shall not be considered to have an impairment unless proof of the existence thereof is furnished in the form and manner as the board may require.",
    "(2) A person shall not be treated as financially disabled during any period that the person’s spouse or any other person is authorized to act on behalf of the person in financial matters.",
    "(c) This section applies to periods of disability commencing before, on, or after the effective date of the act adding this section, but does not apply to any claim for refund that (without regard to this section) is barred by the operation or rule of law, including res judicata, as of the effective date of the act adding this section."]
  -- CA:43452.1@RTC43452.1.2000105261
  | .ca43452x1 =>
    ["(a) The limitation period specified in Section 43452 shall be suspended during any period of a person’s life that the person is financially disabled.",
    "(b) (1) For purposes of subdivision (a), a person is financially disabled if the person is unable to manage his or her financial affairs by reason of medically determinable physical or mental impairment of the person which can be expected to result in death or which has lasted or can be expected to last for a continuous period of not less than 12 months. A person shall not be considered to have an impairment unless proof of the existence thereof is furnished in the form and manner as the board may require.",
    "(2) A person shall not be treated as financially disabled during any period that the person’s spouse or any other person is authorized to act on behalf of the person in financial matters.",
    "(c) This section applies to periods of disability commencing before, on, or after the effective date of the act adding this section, but does not apply to any claim for refund that (without regard to this section) is barred by the operation or rule of law, including res judicata, as of the effective date of the act adding this section."]
  -- CA:45652.1@RTC45652.1.2000105269
  | .ca45652x1 =>
    ["(a) The limitation period specified in Section 45652 shall be suspended during any period of a person’s life that the person is financially disabled.",
    "(b) (1) For purposes of subdivision (a), a person is financially disabled if the person is unable to manage his or her financial affairs by reason of medically determinable physical or mental impairment of the person which can be expected to result in death or which has lasted or can be expected to last for a continuous period of not less than 12 months. A person shall not be considered to have an impairment unless proof of the existence thereof is furnished in the form and manner as the board may require.",
    "(2) A person shall not be treated as financially disabled during any period that the person’s spouse or any other person is authorized to act on behalf of the person in financial matters.",
    "(c) This section applies to periods of disability commencing before, on, or after the effective date of the act adding this section, but does not apply to any claim for refund that (without regard to this section) is barred by the operation or rule of law, including res judicata, as of the effective date of the act adding this section."]
  -- CA:60522.1@RTC60522.1.20001052101
  | .ca60522x1 =>
    ["(a) The limitation period specified in Section 60522 shall be suspended during any period of a person’s life that the person is financially disabled.",
    "(b) (1) For purposes of subdivision (a), a person is financially disabled if the person is unable to manage his or her financial affairs by reason of medically determinable physical or mental impairment of the person which can be expected to result in death or which has lasted or can be expected to last for a continuous period of not less than 12 months. A person shall not be considered to have an impairment unless proof of the existence thereof is furnished in the form and manner as the board may require.",
    "(2) A person shall not be treated as financially disabled during any period that the person’s spouse or any other person is authorized to act on behalf of the person in financial matters.",
    "(c) This section applies to periods of disability commencing before, on, or after the effective date of the act adding this section, but does not apply to any claim for refund that (without regard to this section) is barred by the operation or rule of law, including res judicata, as of the effective date of the act adding this section."]
  -- CA:8128.1@RTC8128.1.200010529
  | .ca8128x1 =>
    ["(a) The limitation period specified in Section 8128 shall be suspended during any period of a person’s life that the person is financially disabled.",
    "(b) (1) For purposes of subdivision (a), a person is financially disabled if the person is unable to manage his or her financial affairs by reason of medically determinable physical or mental impairment of the person which can be expected to result in death or which has lasted or can be expected to last for a continuous period of not less than 12 months. A person shall not be considered to have an impairment unless proof of the existence thereof is furnished in the form and manner as the board may require.",
    "(2) A person shall not be treated as financially disabled during any period that the person’s spouse or any other person is authorized to act on behalf of the person in financial matters.",
    "(c) This section applies to periods of disability commencing before, on, or after the effective date of the act adding this section, but does not apply to any claim for refund that (without regard to this section) is barred by the operation or rule of law, including res judicata, as of the effective date of the act adding this section."]
  -- CA:9152.1@RTC9152.1.2000105217
  | .ca9152x1 =>
    ["(a) The limitation period specified in Section 9152 shall be suspended during any period of a person’s life that the person is financially disabled.",
    "(b) (1) For purposes of subdivision (a), a person is financially disabled if the person is unable to manage his or her financial affairs by reason of medically determinable physical or mental impairment of the person which can be expected to result in death or which has lasted or can be expected to last for a continuous period of not less than 12 months. A person shall not be considered to have an impairment unless proof of the existence thereof is furnished in the form and manner as the board may require.",
    "(2) A person shall not be treated as financially disabled during any period that the person’s spouse or any other person is authorized to act on behalf of the person in financial matters.",
    "(c) This section applies to periods of disability commencing before, on, or after the effective date of the act adding this section, but does not apply to any claim for refund that (without regard to this section) is barred by the operation or rule of law, including res judicata, as of the effective date of the act adding this section."]
  -- CA:32402.1@RTC32402.1.2000105235
  | .ca32402x1 =>
    ["(a) The limitation period specified in Section 32402 shall be suspended during any period of a person’s life that the person is financially disabled.",
    "(b) (1) For purposes of subdivision (a), a person is financially disabled if the person is unable to manage his or her financial affairs by reason of medically determinable physical or mental impairment of the person which can be expected to result in death or which has lasted or can be expected to last for a continuous period of not less than 12 months. A person shall not be considered to have an impairment unless proof of the existences thereof is furnished in the form and manner as the board may require.",
    "(2) A person shall not be treated as financially disabled during any period that the person’s spouse or any other person is authorized to act on behalf of the person in financial matters.",
    "(c) This section applies to periods of disability commencing before, on, or after the effective date of the act adding this section, but does not apply to any claim for refund that (without regard to this section) is barred by the operation or rule of law, including res judicata, as of the effective date of the act adding this section."]
  -- CA:41101.1@RTC41101.1.2021432102
  | .ca41101x1 =>
    ["(a) The limitation period specified in Section 41101 shall be suspended during any period of a person’s life that the person is financially disabled.",
    "(b) (1) For purposes of subdivision (a), a person is financially disabled if the person is unable to manage the person’s financial affairs by reason of medically determinable physical or mental impairment of the person that can be expected to result in death or that has lasted or can be expected to last for a continuous period of not less than 12 months. A person shall not be considered to have an impairment unless proof of the existence thereof is furnished in the form and manner as the department may require.",
    "(2) A person shall not be treated as financially disabled during any period that the person’s spouse or any other person is authorized to act on behalf of the person in financial matters.",
    "(c) This section applies to periods of disability commencing before, on, or after the effective date of the act adding this section, but does not apply to any claim for refund that (without regard to this section) is barred by the operation of rule of law, including res judicata, as of the effective date of the act adding this section."]
  -- CA:46502.1@RTC46502.1.2000105277
  | .ca46502x1 =>
    ["(a) The limitation period specified in Section 46502 shall be suspended during any period of the person’s life that the person is financially disabled.",
    "(b) (1) For purposes of subdivision (a), a person is financially disabled if the person is unable to manage his or her financial affairs by reason of medically determinable physical or mental impairment of the person which can be expected to result in death or which has lasted or can be expected to last for a continuous period of not less than 12 months. A person shall not be considered to have an impairment unless proof of the existence thereof is furnished in the form and manner as the board may require.",
    "(2) A person shall not be treated as financially disabled during any period that the person’s spouse of any other person is authorized to act on behalf of the person in financial matters.",
    "(c) This section applies to periods of disability commencing before, on, or after the effective date of the act adding this section, but does not apply to any claim for refund that (without regard to this section) is barred by the operation or rule of law, including res judicata, as of the effective date of the act adding this section."]
  -- CA:50140.1@RTC50140.1.2000105285
  | .ca50140x1 =>
    ["(a) The limitation period specified in Section 50140 shall be suspended during any period of a person’s life that the person is financially disabled.",
    "(b) (1) For purposes of subdivision (a), a person is financially disabled if the person is unable to manage his or her financial affairs by reason of medically determinable physical or mental impairment of the person which can be expected to result in death or which has lasted or can be expected to last for a continuous period of not less than 12 months. A person shall not be considered to have an impairment unless proof of the existence thereof is furnished in the form and manner as the board may require.",
    "(2) A person shall not be treated as financially disabled during any period that the person’s spouse or any other person is authorized to act on behalf of the person in financial matters.",
    "(c) This section applies to a period of disability commencing before, on, or after the effective date of the act adding this section, but does not apply to any claim for refund that (without regard to this section) is barred by the operation or rule of law, including res judicata, as of the effective date of the act adding this section."]
  -- CA:55222.1@RTC55222.1.2000105293
  | .ca55222x1 =>
    ["(a) The limitation period specified in Section 55222 shall be suspended during any period of a person’s life that the person is financially disabled.",
    "(b) (1) For purposes of subdivision (a), a person is financially disabled if the person is unable to manage his or her financial affairs by reason of medically determinable physical or mental impairment of the person which can be expected to result in death or which has lasted or ran be expected to last for a continuous period of not less than 12 months. A person shall not be considered to have an impairment unless proof of the existence thereof is furnished in the form and manner as the board may require.",
    "(2) A person shall not be treated as financially disabled during any period that the person’s spouse or any other person is authorized to act on behalf of the person in financial matters.",
    "(c) This section applies to periods of disability commencing before, on, or after the effective date of the act adding this section, but does not apply to any claim for refund that (without regard to this section) is barred by the operation or rule of law, including res judicata, as of the effective date of the act adding this section."]
  -- CA:30207.1@RTC30207.1.202449936
  | .ca30207x1 =>
    ["In the case of a deficiency arising under this part during the lifetime of a decedent, a notice of deficiency determination shall be served within four months after written request therefor, in the form required by the department, by the fiduciary of the estate or trust or by any other person liable for the tax or any portion thereof."]
  -- CA:32272.1@RTC32272.1.202449947
  | .ca32272x1 =>
    ["In the case of a deficiency arising under this part during the lifetime of a decedent, a notice of deficiency determination shall be served within four months after written request therefor, in the form required by the board, by the fiduciary of the estate or trust or by any other person liable for the tax or any portion thereof."]
  -- CA:38418@RTC38418.202449957
  | .ca38418 =>
    ["In the case of a deficiency arising under this part during the lifetime of a decedent, a notice of deficiency determination shall be served within four months after written request therefor, in the form required by the department, by the fiduciary of the estate or trust or by any other person liable for the tax or any portion thereof."]
  -- CA:40078@RTC40078.202449967
  | .ca40078 =>
    ["In the case of a deficiency arising under this part during the lifetime of a decedent, a notice of deficiency determination shall be served within four months after written request therefor, in the form required by the department, by the fiduciary of the estate or trust or by any other person liable for the surcharge or any portion thereof."]
  -- CA:41077@RTC41077.202449973
  | .ca41077 =>
    ["In the case of a deficiency arising under this part during the lifetime of a decedent, a notice of deficiency determination shall be served within four months after written request therefor, in the form required by the department, by the fiduciary of the estate or trust or by any other person liable for the surcharge or any portion thereof."]
  -- CA:46204@RTC46204.202449998
  | .ca46204 =>
    ["In the case of a deficiency arising under this part during the lifetime of a decedent, a notice of deficiency determination shall be served within four months after written request therefor, in the form required by the department, by the fiduciary of the estate or trust or by any other person liable for the fee or any portion thereof."]
  -- CA:55063@RTC55063.2024499113
  | .ca55063 =>
    ["In the case of a deficiency arising under this part during the lifetime of a decedent, a notice of deficiency determination shall be served within four months after written request therefor, in the form required by the department, by the fiduciary of the estate or trust or by any other person liable for the fee or any portion thereof."]
  -- CA:60316@RTC60316.2024499121
  | .ca60316 =>
    ["In the case of a deficiency arising under this part during the lifetime of a decedent, a notice of deficiency determination shall be served within four months after written request therefor, in the form required by the department, by the fiduciary of the estate or trust or by any other person liable for the tax or any portion thereof."]
  -- CA:7675.1@RTC7675.1.202449919
  | .ca7675x1 =>
    ["In the case of a deficiency arising under this part during the lifetime of a decedent, a notice of deficiency determination shall be served within four months after written request therefor, in the form required by the department, by the fiduciary of the estate or trust or by any other person liable for the tax or any portion thereof."]
  -- CA:8782.1@RTC8782.1.202449924
  | .ca8782x1 =>
    ["In the case of a deficiency arising under this part during the lifetime of a decedent, a notice of deficiency determination shall be served within four months after written request therefor, in the form required by the department, by the fiduciary of the estate or trust or by any other person liable for the tax or any portion thereof."]
  -- CA:43203@RTC43203.202449982
  | .ca43203 =>
    ["In the case of a deficiency arising under this part during the lifetime of a decedent, a notice of deficiency determination shall be served within four months after written request therefor, in the form required by the California Department of Tax and Fee Administration, by the fiduciary of the estate or trust or by any other person liable for the tax or any portion thereof."]
  -- CA:32431@RTC32431.199860928
  | .ca32431 =>
    ["(a) The Controller may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed, in an action brought in a court of competent jurisdiction in the County of Sacramento in the name of the people of the State of California.",
    "(b) As an alternative to subdivision (a), the board may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed. In recovering any erroneous refund or credit, the board may, in its discretion, issue a deficiency determination in accordance with Article 2 (commencing with Section 32271) or Article 5 (commencing with Section 32311) of Chapter 6. Except in the case of fraud, the deficiency determination shall be made by the board within three years from the date of the Controller’s warrant or date of credit."]
  -- CA:43481@RTC43481.199860936
  | .ca43481 =>
    ["(a) The Controller may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed, in an action brought in a court of competent jurisdiction in the County of Sacramento in the name of the people of the State of California.",
    "(b) As an alternative to subdivision (a), the board may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed. In recovering any erroneous refund or credit, the board may, in its discretion, issue a deficiency determination in accordance with Article 2 (commencing with Section 43201) or Article 5 (commencing with Section 43350) of Chapter 3. Except in the case of fraud, the deficiency determination shall be made by the board within three years from the date of the Controller’s warrant or date of credit."]
  -- CA:45751@RTC45751.199860940
  | .ca45751 =>
    ["(a) The Controller may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed, in an action brought in a court of competent jurisdiction in the County of Sacramento in the name of the people of the State of California.",
    "(b) As an alternative to subdivision (a), the board may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed. In recovering any erroneous refund or credit, the board may, in its discretion, issue a deficiency determination in accordance with Article 2 (commencing with Section 45201) or Article 4 (commencing with Section 45351) of Chapter 3. Except in the case of fraud, the deficiency determination shall be made by the board within three years from the date of the Controller’s warrant or date of credit."]
  -- CA:46541@RTC46541.199860944
  | .ca46541 =>
    ["(a) The Controller may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed, in an action brought in a court of competent jurisdiction in the County of Sacramento in the name of the people of the State of California.",
    "(b) As an alternative to subdivision (a), the board may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed. In recovering any erroneous refund or credit, the board may, in its discretion, issue a deficiency determination in accordance with Article 2 (commencing with Section 46201) or Article 4 (commencing with Section 46301) of Chapter 3. Except in the case of fraud, the deficiency determination shall be made by the board within three years from the date of the Controller’s warrant or date of credit."]
  -- CA:50150@RTC50150.199860948
  | .ca50150 =>
    ["(a) The Controller may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed, in an action brought in a court of competent jurisdiction in the County of Sacramento in the name of the people of the State of California.",
    "(b) As an alternative to subdivision (a), the board may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed. In recovering any erroneous refund or credit, the board may, in its discretion, issue a deficiency determination in accordance with Article 2 (commencing with Section 50113) or Article 4 (commencing with Section 50120.1) of Chapter 3. Except in the case of fraud, the deficiency determination shall be made by the board within three years from the date of the Controller’s warrant or date of credit."]
  -- CA:55261@RTC55261.199860952
  | .ca55261 =>
    ["(a) The Controller may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed, in an action brought in a court of competent jurisdiction in the County of Sacramento in the name of the people of the State of California.",
    "(b) As an alternative to subdivision (a), the board may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed. In recovering any erroneous refund or credit, the board may, in its discretion, issue a deficiency determination in accordance with Article 2 (commencing with Section 55061) or Article 4 (commencing with Section 55101) of Chapter 3. Except in the case of fraud, the deficiency determination shall be made by the board within three years from the date of the Controller’s warrant or date of credit."]
  -- CA:8171@RTC8171.199860914
  | .ca8171 =>
    ["(a) The Controller may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed, in an action brought in a court of competent jurisdiction in the County of Sacramento in the name of the people of the State of California.",
    "(b) As an alternative to subdivision (a), the board may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed. In recovering any erroneous refund or credit, the board may, in its discretion, issue a deficiency determination in accordance with Article 2.5 (commencing with Section 7670) or Article 3 (commencing with Section 7698) of Chapter 5. Except in the case of fraud, the deficiency determination shall be made by the board within three years from the date of the Controller’s warrant or date of credit."]
  -- CA:40135@RTC40135.199860931
  | .ca40135 =>
    ["(a) The board may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed, in an action brought in a court of competent jurisdiction in the County of Sacramento in the name of the people of the State of California.",
    "(b) As an alternative to subdivision (a), the board may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed. In recovering any erroneous refund or credit, the board may, in its discretion, issue a deficiency determination in accordance with Article 3 (commencing with Section 40071) of Chapter 4. Except in the case of fraud, the deficiency determination shall be made by the board within three years from the date of the Controller’s warrant or date of credit."]
  -- CA:41114.1@RTC41114.1.2021432112
  | .ca41114x1 =>
    ["(a) The department may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed, in an action brought in a court of competent jurisdiction in the County of Sacramento in the name of the people of the State of California.",
    "(b) As an alternative to subdivision (a), the department may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed. In recovering any erroneous refund or credit, the department may, in its discretion, issue a deficiency determination in accordance with Article 3 (commencing with Section 41070) of Chapter 4. Except in the case of fraud, the deficiency determination shall be made by the department within three years from the date of the Controller’s warrant or date of credit."]
  -- CA:60561@RTC60561.199860957
  | .ca60561 =>
    ["(a) The board may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed, in an action brought in a court of competent jurisdiction in the County of Sacramento in the name of the people of the State of California.",
    "(b) As an alternative to subdivision (a), the board may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed. In recovering any erroneous refund or credit, the board may, in its discretion, issue a deficiency determination in accordance with Article 3 (commencing with Section 60310) or Article 4 (commencing with Section 60330) of Chapter 6. Except in the case of fraud, the deficiency determination shall be made by the board within three years from the date of the Controller’s warrant or date of credit."]
  -- CA:9181@RTC9181.199860919
  | .ca9181 =>
    ["(a) The board may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed, in an action brought in a court of competent jurisdiction in the County of Sacramento in the name of the people of the State of California.",
    "(b) As an alternative to subdivision (a), the board may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed. In recovering any erroneous refund or credit, the board may, in its discretion, issue a deficiency determination in accordance with Article 2 (commencing with Section 8776) or Article 4 (commencing with Section 8826) of Chapter 4. Except in the case of fraud, the deficiency determination shall be made by the board within three years from the date of the Controller’s warrant or date of credit."]
  -- CA:30381@RTC30381.199860924
  | .ca30381 =>
    ["(a) The board may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed, in an action brought in a court of competent jurisdiction in the county of Sacramento in the name of the people of the State of California.",
    "(b) As an alternative to subdivision (a), the board may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed. In recovering any erroneous refund or credit, the board may, in its discretion, issue a deficiency determination in accordance with Article 3 (commencing with Section 30173) of Chapter 3.5, or Article 2 (commencing with Section 30201) or Article 4 (commencing with Section 30241) of Chapter 4. Except in the case of fraud, the deficiency determination shall be made by the board within three years from the date of the Controller’s warrant or date of credit."]
  -- CA:38621@RTC38621.199992932
  | .ca38621 =>
    ["(a) The Controller may recover any refund or part thereof that is erroneously made and any credit or part thereof that is erroneously allowed in an action brought in a court of competent jurisdiction in the County of Sacramento in the name of the people of the State of California.",
    "(b) As an alternative to subdivision (a), the board may recover any refund or part thereof that is erroneously made and any credit or part thereof that is erroneously allowed pursuant to this part. In recovering any erroneous refunds or credits, the board, in its discretion, may issue a deficiency determination in accordance with Article 2 (commencing with Section 38411) or Article 4 (commencing with Section 38431) of Chapter 5. Except in the case of fraud, the determination shall be made within three years from the date of the Controller’s warrant or date of credit."]
  -- CA:30382@RTC30382.199860925
  | .ca30382 =>
    ["In any action brought pursuant to subdivision (a) of Section 30381, the court may, with the consent of the Attorney General, order a change in the place of trial."]
  -- CA:32432@RTC32432.199860929
  | .ca32432 =>
    ["In any action brought pursuant to subdivision (a) of Section 32431, the court may, with the consent of the Attorney General, order a change in the place of trial."]
  -- CA:40136@RTC40136.199860931
  | .ca40136 =>
    ["In any action brought pursuant to subdivision (a) of Section 40135, the court may, with the consent of the Attorney General, order a change in the place of trial."]
  -- CA:41114.2@RTC41114.2.199860933
  | .ca41114x2 =>
    ["In any action brought pursuant to subdivision (a) of Section 41114.1, the court may, with the consent of the Attorney General, order a change in the place of trial."]
  -- CA:43482@RTC43482.199860937
  | .ca43482 =>
    ["In any action brought pursuant to subdivision (a) of Section 43481, the court may, with the consent of the Attorney General, order a change in the place of trial."]
  -- CA:45754@RTC45754.2015303501
  | .ca45754 =>
    ["In any action brought pursuant to subdivision (a) of Section 45751, the court may, with the consent of the Attorney General, order a change in the place of trial."]
  -- CA:46542@RTC46542.199860945
  | .ca46542 =>
    ["In any action brought pursuant to subdivision (a) of Section 46541, the court may, with the consent of the Attorney General, order a change in the place of trial."]
  -- CA:50150.1@RTC50150.1.199860949
  | .ca50150x1 =>
    ["In any action brought pursuant to subdivision (a) of Section 50150, the court may, with the consent of the Attorney General, order a change in the place of trial."]
  -- CA:55262@RTC55262.199860953
  | .ca55262 =>
    ["In any action brought pursuant to subdivision (a) of Section 55261, the court may, with the consent of the Attorney General, order a change in the place of trial."]
  -- CA:60562@RTC60562.199860958
  | .ca60562 =>
    ["In any action brought pursuant to subdivision (a) of Section 60561, the court may, with the consent of the Attorney General, order a change in the place of trial."]
  -- CA:8172@RTC8172.199860915
  | .ca8172 =>
    ["In any action brought pursuant to subdivision (a) of Section 8171, the court may, with the consent of the Attorney General, order a change in the place of trial."]
  -- CA:9182@RTC9182.199860920
  | .ca9182 =>
    ["In any action brought pursuant to subdivision (a) of Section 9181, the court may, with the consent of the Attorney General, order a change in the place of trial."]
  -- CA:32433@RTC32433.199860930
  | .ca32433 =>
    ["The Attorney General shall prosecute any action brought pursuant to subdivision (a) of Section 32431, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proof, trials, and appeals shall apply to the proceedings."]
  -- CA:40137@RTC40137.199860931
  | .ca40137 =>
    ["The Attorney General shall prosecute any action brought pursuant to subdivision (a) of Section 40135, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proof, trials, and appeals shall apply to the proceedings."]
  -- CA:41114.3@RTC41114.3.199860933
  | .ca41114x3 =>
    ["The Attorney General shall prosecute any action brought pursuant to subdivision (a) of Section 41114.1, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proof, trials, and appeals shall apply to the proceedings."]
  -- CA:43483@RTC43483.199860938
  | .ca43483 =>
    ["The Attorney General shall prosecute any action brought pursuant to subdivision (a) of Section 43481, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proof, trials, and appeals shall apply to the proceedings."]
  -- CA:45753@RTC45753.199860942
  | .ca45753 =>
    ["The Attorney General shall prosecute any action brought pursuant to subdivision (a) of Section 45751, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proof, trials, and appeals shall apply to the proceedings."]
  -- CA:46543@RTC46543.199860946
  | .ca46543 =>
    ["The Attorney General shall prosecute any action brought pursuant to subdivision (a) of Section 46541, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proof, trials, and appeals shall apply to the proceedings."]
  -- CA:50150.2@RTC50150.2.199860950
  | .ca50150x2 =>
    ["The Attorney General shall prosecute any action brought pursuant to subdivision (a) of Section 50150, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proof, trials, and appeals shall apply to the proceedings."]
  -- CA:60563@RTC60563.199860959
  | .ca60563 =>
    ["The Attorney General shall prosecute any action brought pursuant to subdivision (a) of Section 60561, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proof, trials, and appeals shall apply to the proceedings."]
  -- CA:30383@RTC30383.199860926
  | .ca30383 =>
    ["The Attorney General shall prosecute any action brought pursuant to subdivision (a) of Section 30381, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proofs, trials, and appeals shall apply to the proceedings."]
  -- CA:8173@RTC8173.199860916
  | .ca8173 =>
    ["The Attorney General shall prosecute any action brought pursuant to subdivision (a) of Section 8171, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proofs, trials, and appeals shall apply to the proceedings."]
  -- CA:9183@RTC9183.199860921
  | .ca9183 =>
    ["The Attorney General shall prosecute any action brought pursuant to subdivision (a) of Section 9181, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proofs, trials and appeals shall apply to the proceedings."]
  -- CA:30384@RTC30384.202449943
  | .ca30384 =>
    ["(a) Notwithstanding any other provision of this part, if the department finds that neither the person liable for payment of tax nor any party related to that person has in any way caused an erroneous refund for which an action for recovery is provided under Section 30381, no interest shall be imposed on the amount of that erroneous refund until 30 days after the date on which the department serves a notice of determination for repayment of the erroneous refund to the person. The act of filing a claim for refund shall not be considered as causing the erroneous refund.",
    "(b) This section shall be operative for any action for recovery under Section 30381 on or after January 1, 2000."]
  -- CA:32432.5@RTC32432.5.202449953
  | .ca32432x5 =>
    ["(a) Notwithstanding any other provision of this part, if the board finds that neither the person liable for payment of tax nor any party related to that person has in any way caused an erroneous refund for which an action for recovery is provided under Section 32431, no interest shall be imposed on the amount of that erroneous refund until 30 days after the date on which the board serves a notice of determination for repayment of the erroneous refund to the person. The act of filing a claim for refund shall not be considered as causing the erroneous refund.",
    "(b) This section shall be operative for any action for recovery under Section 32431 on or after January 1, 2000."]
  -- CA:38624@RTC38624.202449963
  | .ca38624 =>
    ["(a) Notwithstanding any other provision of this part, if the department finds that neither the person liable for payment of tax nor any party related to that person has in any way caused an erroneous refund for which an action for recovery is provided under Section 38621, no interest shall be imposed on the amount of that erroneous refund until 30 days after the date on which the department serves a notice of determination for repayment of the erroneous refund to the person. The act of filing a claim for refund shall not be considered as causing the erroneous refund.",
    "(b) This section shall be operative for any action for recovery under Section 38621 on or after January 1, 2000."]
  -- CA:45752@RTC45752.202449994
  | .ca45752 =>
    ["(a) Notwithstanding any other provision of this part, if the department finds that neither the person liable for payment of fee nor any party related to that person has in any way caused an erroneous refund for which an action for recovery is provided under Section 45751, no interest shall be imposed on the amount of that erroneous refund until 30 days after the date on which the department serves a notice of determination for repayment of the erroneous refund to the person. The act of filing a claim for refund shall not be considered as causing the erroneous refund.",
    "(b) This section shall be operative for any action for recovery under Section 45751 on or after January 1, 2000."]
  -- CA:46544@RTC46544.2024499103
  | .ca46544 =>
    ["(a) Notwithstanding any other provision of this part, if the department finds that neither the person liable for payment of fees nor any party related to that person has in any way caused an erroneous refund for which an action for recovery is provided under Section 46541, no interest shall be imposed on the amount of that erroneous refund until 30 days after the date on which the department serves a notice of determination for repayment of the erroneous refund to the person. The act of filing a claim for refund shall not be considered as causing the erroneous refund.",
    "(b) This section shall be operative for any action for recovery under Section 46541 on or after January 1, 2000."]
  -- CA:50150.5@RTC50150.5.2024499110
  | .ca50150x5 =>
    ["(a) Notwithstanding any other provision of this part, if the department finds that neither the person liable for payment of fees nor any party related to that person has in any way caused an erroneous refund for which an action for recovery is provided under Section 50150, no interest shall be imposed on the amount of that erroneous refund until 30 days after the date on which the department serves a notice of determination for repayment of the erroneous refund to the person. The act of filing a claim for refund shall not be considered as causing the erroneous refund.",
    "(b) This section shall be operative for any action for recovery under Section 50150 on or after January 1, 2000."]
  -- CA:55262.5@RTC55262.5.2024499117
  | .ca55262x5 =>
    ["(a) Notwithstanding any other provision of this part, if the department finds that neither the person liable for payment of fees nor any party related to that person has in any way caused an erroneous refund for which an action for recovery is provided under Section 55261, no interest shall be imposed on the amount of that erroneous refund until 30 days after the date on which the department serves a notice of determination for repayment of the erroneous refund to the person. The act of filing a claim for refund shall not be considered as causing the erroneous refund.",
    "(b) This section shall be operative for any action for recovery under Section 55261 on or after January 1, 2000."]
  -- CA:60564@RTC60564.2024499124
  | .ca60564 =>
    ["(a) Notwithstanding any other provision of this part, if the department finds that neither the person liable for payment of tax nor any party related to that person has in any way caused an erroneous refund for which an action for recovery is provided under Section 60561, no interest shall be imposed on the amount of that erroneous refund until 30 days after the date on which the department serves a notice of determination for repayment of the erroneous refund to the person. The act of filing a claim for refund shall not be considered as causing the erroneous refund.",
    "(b) This section shall be operative for any action for recovery under Section 60561 on or after January 1, 2000."]
  -- CA:8174@RTC8174.202449921
  | .ca8174 =>
    ["(a) Notwithstanding any other provision of this part, if the department finds that neither the person liable for payment of tax nor any party related to that person has in any way caused an erroneous refund for which an action for recovery is provided under Section 8171, no interest shall be imposed on the amount of that erroneous refund until 30 days after the date on which the department serves a notice of determination for repayment of the erroneous refund to the person. The act of filing a claim for refund shall not be considered as causing the erroneous refund.",
    "(b) This section shall be operative for any action for recovery under Section 8171 on or after January 1, 2000."]
  -- CA:9184@RTC9184.202449931
  | .ca9184 =>
    ["(a) Notwithstanding any other provision of this part, if the department finds that neither the person liable for payment of tax nor any party related to that person has in any way caused an erroneous refund for which an action for recovery is provided under Section 9181, no interest shall be imposed on the amount of that erroneous refund until 30 days after the date on which the department serves a notice of determination for repayment of the erroneous refund to the person. The act of filing a claim for refund shall not be considered as causing the erroneous refund.",
    "(b) This section shall be operative for any action for recovery under Section 9181 on or after January 1, 2000."]
  -- CA:43484@RTC43484.202449986
  | .ca43484 =>
    ["(a) Notwithstanding any other provision of this part, if the California Department of Tax and Fee Administration finds that neither the person liable for payment of tax nor any party related to that person has in any way caused an erroneous refund for which an action for recovery is provided under Section 43481, no interest shall be imposed on the amount of that erroneous refund until 30 days after the date on which the California Department of Tax and Fee Administration serves a notice of determination for repayment of the erroneous refund to the person. The act of filing a claim for refund shall not be considered as causing the erroneous refund.",
    "(b) This section shall be operative for any action for recovery under Section 43481 on or after January 1, 2000."]
  -- CA:30457@RTC30457.201410511
  | .ca30457 =>
    ["(a) The board shall determine which taxpayer’s accounts are eligible for the managed audit program in a manner that is consistent with the efficient use of its auditing resources and the maximum effectiveness of the program.",
    "(b) A taxpayer is not required to participate in the managed audit program."]
  -- CA:32458@RTC32458.201410516
  | .ca32458 =>
    ["(a) The board shall determine which taxpayer’s accounts are eligible for the managed audit program in a manner that is consistent with the efficient use of its auditing resources and the maximum effectiveness of the program.",
    "(b) A taxpayer is not required to participate in the managed audit program."]
  -- CA:43507@RTC43507.201410531
  | .ca43507 =>
    ["(a) The board shall determine which taxpayer’s accounts are eligible for the managed audit program in a manner that is consistent with the efficient use of its auditing resources and the maximum effectiveness of the program.",
    "(b) A taxpayer is not required to participate in the managed audit program."]
  -- CA:45855.6@RTC45855.6.201410536
  | .ca45855x6 =>
    ["(a) The board shall determine which feepayer’s accounts are eligible for the managed audit program in a manner that is consistent with the efficient use of its auditing resources and the maximum effectiveness of the program.",
    "(b) A feepayer is not required to participate in the managed audit program."]
  -- CA:46607@RTC46607.201410541
  | .ca46607 =>
    ["(a) The board shall determine which feepayer’s accounts are eligible for the managed audit program in a manner that is consistent with the efficient use of its auditing resources and the maximum effectiveness of the program.",
    "(b) A feepayer is not required to participate in the managed audit program."]
  -- CA:50155.6@RTC50155.6.201410546
  | .ca50155x6 =>
    ["(a) The board shall determine which feepayer’s accounts are eligible for the managed audit program in a manner that is consistent with the efficient use of its auditing resources and the maximum effectiveness of the program.",
    "(b) A feepayer is not required to participate in the managed audit program."]
  -- CA:55306@RTC55306.201410551
  | .ca55306 =>
    ["(a) The board shall determine which feepayer’s accounts are eligible for the managed audit program in a manner that is consistent with the efficient use of its auditing resources and the maximum effectiveness of the program.",
    "(b) A feepayer is not required to participate in the managed audit program."]
  -- CA:60611@RTC60611.201410556
  | .ca60611 =>
    ["(a) The board shall determine which taxpayer’s accounts are eligible for the managed audit program in a manner that is consistent with the efficient use of its auditing resources and the maximum effectiveness of the program.",
    "(b) A taxpayer is not required to participate in the managed audit program."]
  -- CA:8258@RTC8258.20141051
  | .ca8258 =>
    ["(a) The board shall determine which taxpayer’s accounts are eligible for the managed audit program in a manner that is consistent with the efficient use of its auditing resources and the maximum effectiveness of the program.",
    "(b) A taxpayer is not required to participate in the managed audit program."]
  -- CA:9259@RTC9259.20141056
  | .ca9259 =>
    ["(a) The board shall determine which taxpayer’s accounts are eligible for the managed audit program in a manner that is consistent with the efficient use of its auditing resources and the maximum effectiveness of the program.",
    "(b) A taxpayer is not required to participate in the managed audit program."]
  -- CA:41133@RTC41133.2021432130
  | .ca41133 =>
    ["(a) The department shall determine which service supplier’s or seller’s accounts are eligible for the managed audit program in a manner that is consistent with the efficient use of its auditing resources and the maximum effectiveness of the program.",
    "(b) A service supplier or seller is not required to participate in the managed audit program."]
  -- CA:30457.1@RTC30457.1.201410512
  | .ca30457x1 =>
    ["A taxpayer’s account is eligible for the managed audit program only if the taxpayer meets all of the following criteria:",
    "(a) The taxpayer’s business involves few or no statutory exemptions.",
    "(b) The taxpayer’s business involves a single or a small number of clearly defined taxability issues.",
    "(c) The taxpayer is taxed pursuant to this part and agrees to participate in the managed audit program.",
    "(d) The taxpayer has the resources to comply with the managed audit instructions provided by the board."]
  -- CA:32458.1@RTC32458.1.201410517
  | .ca32458x1 =>
    ["A taxpayer’s account is eligible for the managed audit program only if the taxpayer meets all of the following criteria:",
    "(a) The taxpayer’s business involves few or no statutory exemptions.",
    "(b) The taxpayer’s business involves a single or a small number of clearly defined taxability issues.",
    "(c) The taxpayer is taxed pursuant to this part and agrees to participate in the managed audit program.",
    "(d) The taxpayer has the resources to comply with the managed audit instructions provided by the board."]
  -- CA:60611.1@RTC60611.1.201410557
  | .ca60611x1 =>
    ["A taxpayer’s account is eligible for the managed audit program only if the taxpayer meets all of the following criteria:",
    "(a) The taxpayer’s business involves few or no statutory exemptions.",
    "(b) The taxpayer’s business involves a single or a small number of clearly defined taxability issues.",
    "(c) The taxpayer is taxed pursuant to this part and agrees to participate in the managed audit program.",
    "(d) The taxpayer has the resources to comply with the managed audit instructions provided by the board."]
  -- CA:8258.1@RTC8258.1.20141052
  | .ca8258x1 =>
    ["A taxpayer’s account is eligible for the managed audit program only if the taxpayer meets all of the following criteria:",
    "(a) The taxpayer’s business involves few or no statutory exemptions.",
    "(b) The taxpayer’s business involves a single or a small number of clearly defined taxability issues.",
    "(c) The taxpayer is taxed pursuant to this part and agrees to participate in the managed audit program.",
    "(d) The taxpayer has the resources to comply with the managed audit instructions provided by the board."]
  -- CA:9259.1@RTC9259.1.20141057
  | .ca9259x1 =>
    ["A taxpayer’s account is eligible for the managed audit program only if the taxpayer meets all of the following criteria:",
    "(a) The taxpayer’s business involves few or no statutory exemptions.",
    "(b) The taxpayer’s business involves a single or a small number of clearly defined taxability issues.",
    "(c) The taxpayer is taxed pursuant to this part and agrees to participate in the managed audit program.",
    "(d) The taxpayer has the resources to comply with the managed audit instructions provided by the board."]
  -- CA:41133.1@RTC41133.1.2021432131
  | .ca41133x1 =>
    ["A service supplier’s or seller’s account is eligible for the managed audit program only if the service supplier or seller meets all of the following criteria:",
    "(a) The service supplier’s or seller’s business involves few or no statutory exemptions.",
    "(b) The service supplier’s or seller’s business involves a single or small number of clearly defined taxability issues.",
    "(c) The service supplier or seller pays a surcharge pursuant to this part and agrees to participate in the managed audit program.",
    "(d) The service supplier or seller has the resources to comply with the managed audit instructions provided by the department."]
  -- CA:43507.1@RTC43507.1.201410532
  | .ca43507x1 =>
    ["A taxpayer’s account is eligible for the managed audit program only if the taxpayer meets all of the following criteria:",
    "(a) The taxpayer’s business or activities involve few or no statutory exemptions.",
    "(b) The taxpayer’s business or activities involve a single or a small number of clearly defined taxability or liability issues.",
    "(c) The taxpayer is taxed pursuant to this part and agrees to participate in the managed audit program.",
    "(d) The taxpayer has the resources to comply with the managed audit instructions provided by the board."]
  -- CA:45855.6.1@RTC45855.6.1.201410537
  | .ca45855x6x1 =>
    ["A feepayer’s account is eligible for the managed audit program only if the feepayer meets all of the following criteria:",
    "(a) The feepayer’s business or activities involve few or no statutory exemptions.",
    "(b) The feepayer’s business or activities involve a single or a small number of clearly defined taxability or liability issues.",
    "(c) The feepayer is subject to the fee imposed pursuant to Section 48000 of the Public Resources Code and agrees to participate in the managed audit program.",
    "(d) The feepayer has the resources to comply with the managed audit instructions provided by the board."]
  -- CA:46607.1@RTC46607.1.201410542
  | .ca46607x1 =>
    ["A feepayer’s account is eligible for the managed audit program only if the feepayer meets all of the following criteria:",
    "(a) The feepayer’s business or activities involve few or no statutory exemptions.",
    "(b) The feepayer’s business or activities involve a single or a small number of clearly defined taxability or liability issues.",
    "(c) The feepayer is subject to the fee imposed pursuant to Section 8670.40 or Section 8670.48 of the Government Code and agrees to participate in the managed audit program.",
    "(d) The feepayer has the resources to comply with the managed audit instructions provided by the board."]
  -- CA:50155.6.1@RTC50155.6.1.201410547
  | .ca50155x6x1 =>
    ["A feepayer’s account is eligible for the managed audit program only if the feepayer meets all of the following criteria:",
    "(a) The feepayer’s business or activities involve few or no statutory exemptions.",
    "(b) The feepayer’s business or activities involve a single or small number of clearly defined taxability or liability issues.",
    "(c) The feepayer is subject to the fee imposed pursuant to Section 25299.41 of the Health and Safety Code and agrees to participate in the managed audit program.",
    "(d) The feepayer has the resources to comply with the managed audit instructions provided by the board."]
  -- CA:55306.1@RTC55306.1.201410552
  | .ca55306x1 =>
    ["A feepayer’s account is eligible for the managed audit program only if the feepayer meets all of the following criteria:",
    "(a) The feepayer’s business or activities involve few or no statutory exemptions.",
    "(b) The feepayer’s business or activities involve a single or a small number of clearly defined taxability or liability issues.",
    "(c) The feepayer is liable for payment of a fee collected pursuant to this part and agrees to participate in the managed audit program.",
    "(d) The feepayer has the resources to comply with the managed audit instructions provided by the board."]
end TaxLaw.StateProcedureLaw
