import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.StateProcedureCalamityReliefLaw
open Lean

inductive Code where
  | ca30282
  | ca32255
  | ca38452
  | ca40102
  | ca41096
  | ca43157
  | ca45155
  | ca46156
  | ca50112x2
  | ca55044
  | ca60209
  | ca7657
  | ca8877
  | ca30283
  | ca32256
  | ca38453
  | ca40103
  | ca41097
  | ca43158
  | ca45156
  | ca46157
  | ca50112x3
  | ca55046x5
  | ca60211
  | ca7658
  | ca8878
  | ca6593
  | ca6592
  | ca6591x5
  | ca30281x5
  | ca32252x5
  | ca38451x5
  | ca40101x5
  | ca41095x5
  | ca43155x5
  | ca45153x5
  | ca46154x5
  | ca50112x1
  | ca55042x5
  | ca60207x5
  | ca7655x5
  | ca8876x5
  | ca6591x6
  | ca30185
  | ca32253
  | ca38405
  | ca40065
  | ca41054
  | ca43154
  | ca45152
  | ca46153
  | ca55041
  | ca60208
  | ca7656
  | ca8754
  | ca50111
  | ca30172
  | ca6459
  | ca6459x5
  | ca11501
  | ca19231
  | ca19232
  | ca30341
  | ca32365
  | ca38541
  | ca40161
  | ca41125
  | ca43421
  | ca45501
  | ca46431
  | ca50125
  | ca55161
  | ca60451
  | ca6776
  | ca7881
  | ca7882
  | ca9001
  | ca11502
  | ca19233
  | ca30342
  | ca32366
  | ca38542
  | ca40162
  | ca41126
  | ca43422
  | ca45502
  | ca46432
  | ca50126
  | ca55162
  | ca60452
  | ca6777
  | ca7883
  | ca9002
  | ca11503
  | ca19234
  | ca30343
  | ca32367
  | ca38543
  | ca40163
  | ca41127
  | ca43423
  | ca45503
  | ca46433
  | ca50127
  | ca55163
  | ca60453
  | ca6778
  | ca7884
  | ca9003
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .ca30282 => "30282"
  | .ca32255 => "32255"
  | .ca38452 => "38452"
  | .ca40102 => "40102"
  | .ca41096 => "41096"
  | .ca43157 => "43157"
  | .ca45155 => "45155"
  | .ca46156 => "46156"
  | .ca50112x2 => "50112.2"
  | .ca55044 => "55044"
  | .ca60209 => "60209"
  | .ca7657 => "7657"
  | .ca8877 => "8877"
  | .ca30283 => "30283"
  | .ca32256 => "32256"
  | .ca38453 => "38453"
  | .ca40103 => "40103"
  | .ca41097 => "41097"
  | .ca43158 => "43158"
  | .ca45156 => "45156"
  | .ca46157 => "46157"
  | .ca50112x3 => "50112.3"
  | .ca55046x5 => "55046.5"
  | .ca60211 => "60211"
  | .ca7658 => "7658"
  | .ca8878 => "8878"
  | .ca6593 => "6593"
  | .ca6592 => "6592"
  | .ca6591x5 => "6591.5"
  | .ca30281x5 => "30281.5"
  | .ca32252x5 => "32252.5"
  | .ca38451x5 => "38451.5"
  | .ca40101x5 => "40101.5"
  | .ca41095x5 => "41095.5"
  | .ca43155x5 => "43155.5"
  | .ca45153x5 => "45153.5"
  | .ca46154x5 => "46154.5"
  | .ca50112x1 => "50112.1"
  | .ca55042x5 => "55042.5"
  | .ca60207x5 => "60207.5"
  | .ca7655x5 => "7655.5"
  | .ca8876x5 => "8876.5"
  | .ca6591x6 => "6591.6"
  | .ca30185 => "30185"
  | .ca32253 => "32253"
  | .ca38405 => "38405"
  | .ca40065 => "40065"
  | .ca41054 => "41054"
  | .ca43154 => "43154"
  | .ca45152 => "45152"
  | .ca46153 => "46153"
  | .ca55041 => "55041"
  | .ca60208 => "60208"
  | .ca7656 => "7656"
  | .ca8754 => "8754"
  | .ca50111 => "50111"
  | .ca30172 => "30172"
  | .ca6459 => "6459"
  | .ca6459x5 => "6459.5"
  | .ca11501 => "11501"
  | .ca19231 => "19231"
  | .ca19232 => "19232"
  | .ca30341 => "30341"
  | .ca32365 => "32365"
  | .ca38541 => "38541"
  | .ca40161 => "40161"
  | .ca41125 => "41125"
  | .ca43421 => "43421"
  | .ca45501 => "45501"
  | .ca46431 => "46431"
  | .ca50125 => "50125"
  | .ca55161 => "55161"
  | .ca60451 => "60451"
  | .ca6776 => "6776"
  | .ca7881 => "7881"
  | .ca7882 => "7882"
  | .ca9001 => "9001"
  | .ca11502 => "11502"
  | .ca19233 => "19233"
  | .ca30342 => "30342"
  | .ca32366 => "32366"
  | .ca38542 => "38542"
  | .ca40162 => "40162"
  | .ca41126 => "41126"
  | .ca43422 => "43422"
  | .ca45502 => "45502"
  | .ca46432 => "46432"
  | .ca50126 => "50126"
  | .ca55162 => "55162"
  | .ca60452 => "60452"
  | .ca6777 => "6777"
  | .ca7883 => "7883"
  | .ca9002 => "9002"
  | .ca11503 => "11503"
  | .ca19234 => "19234"
  | .ca30343 => "30343"
  | .ca32367 => "32367"
  | .ca38543 => "38543"
  | .ca40163 => "40163"
  | .ca41127 => "41127"
  | .ca43423 => "43423"
  | .ca45503 => "45503"
  | .ca46433 => "46433"
  | .ca50127 => "50127"
  | .ca55163 => "55163"
  | .ca60453 => "60453"
  | .ca6778 => "6778"
  | .ca7884 => "7884"
  | .ca9003 => "9003"

def Code.words : Code → List String
  -- CA:30282@RTC30282.202247430
  | .ca30282 =>
    ["(a) If the department finds that a person’s failure to make a timely report or payment is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and in the absence of willful neglect, the person may be relieved of the penalty provided by Sections 30171, 30190, 30221, 30264, and 30281.",
    "(b) Except as provided in subdivisions (c) and (d), any person seeking to be relieved of the penalty shall file with the department a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(c) (1) Subject to paragraph (2), the department may grant relief of the penalty for any person in an area identified in a state of emergency proclamation made by the Governor for the period the state of emergency proclamation is effective, regardless of whether the person has filed a statement with the department pursuant to subdivision (b).",
    "(2) The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.",
    "(d) The department shall establish criteria that provide for efficient resolution of requests for relief pursuant to this section."]
  -- CA:32255@RTC32255.20222992
  | .ca32255 =>
    ["(a) If the board finds that a person’s failure to make a timely return or payment is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of the penalty provided by Sections 32252, 32260, 32291, and 32305.",
    "(b) Except as provided in subdivisions (c) and (d), a person seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(c) (1) Subject to paragraph (2), the board may grant relief of the penalty for any person in an area identified in a state of emergency proclamation made by the Governor for the period the state of emergency proclamation is effective, regardless of whether the person has filed a statement with the board pursuant to subdivision (b).",
    "(2) The board may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or during the duration of the state of emergency, whichever is less.",
    "(d) The board shall establish criteria that provide for efficient resolution of requests for relief pursuant to this section."]
  -- CA:38452@RTC38452.202247445
  | .ca38452 =>
    ["(a) If the department finds that a person’s failure to make a timely return or payment is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of the penalty provided by Sections 38421 and 38451.",
    "(b) Except as provided in subdivisions (c) and (d), any person seeking to be relieved of the penalty shall file with the department a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(c) (1) Subject to paragraph (2), the department may grant relief of the penalty for any person in an area identified in a state of emergency proclamation made by the Governor for the period the state of emergency proclamation is effective, regardless of whether the person has filed a statement with the department pursuant to subdivision (b).",
    "(2) The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.",
    "(d) The department shall establish criteria that provides for efficient resolution of requests for relief pursuant to this section."]
  -- CA:40102@RTC40102.202247451
  | .ca40102 =>
    ["(a) If the department finds that a person’s failure to make a timely return or payment is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of the penalty provided by Sections 40067, 40081, 40096, and 40101.",
    "(b) Except as provided in subdivisions (c) and (d), any person seeking to be relieved of the penalty shall file with the department a statement under penalty of perjury setting forth the facts upon which that person bases the claim for relief.",
    "(c) (1) Subject to paragraph (2), the department may grant relief of the penalty for any person in an area identified in a state of emergency proclamation made by the Governor for the period the state of emergency proclamation is effective, regardless of whether the person has filed a statement with the department pursuant to subdivision (b).",
    "(2) The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.",
    "(d) The department shall establish criteria that provide for efficient resolution of requests for relief pursuant to this section."]
  -- CA:41096@RTC41096.202247459
  | .ca41096 =>
    ["(a) If the department finds that a person’s failure to make a timely return or payment is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of the penalty provided by Sections 41060, 41080, 41090, and 41095.",
    "(b) Except as provided in subdivisions (c) and (d), any person seeking to be relieved of the penalty shall file with the department a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(c) (1) Subject to paragraph (2), the department may grant relief of the penalty for any person in an area identified in a state of emergency proclamation made by the Governor for the period the state of emergency proclamation is effective, regardless of whether the person has filed a statement with the department pursuant to subdivision (b).",
    "(2) The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.",
    "(d) The department shall establish criteria that provide for efficient resolution of requests for relief pursuant to this section."]
  -- CA:43157@RTC43157.20247254
  | .ca43157 =>
    ["(a) If the California Department of Tax and Fee Administration finds that a person’s failure to make a timely return, installment, prepayment, or payment is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of the penalty provided by Sections 43155, 43155.01, 43170, and 43306.",
    "(b) Except as provided in subdivisions (c) and (d), any person seeking to be relieved of the penalty shall file with the California Department of Tax and Fee Administration a statement, under penalty of perjury, setting forth the facts upon which the person bases the claim for relief.",
    "(c) (1) Subject to paragraph (2), the California Department of Tax and Fee Administration may grant relief of the penalty for any person in an area identified in a state of emergency proclamation made by the Governor for the period the state of emergency proclamation is effective, regardless of whether the person has filed a statement with the department pursuant to subdivision (b).",
    "(2) The California Department of Tax and Fee Administration may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.",
    "(d) The California Department of Tax and Fee Administration shall establish criteria that provide for efficient resolution of requests for relief pursuant to this section."]
  -- CA:45155@RTC45155.202247475
  | .ca45155 =>
    ["(a) If the department finds that a person’s failure to make a timely report or return or payment is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of the penalty provided by Sections 45153, 45160, and 45306.",
    "(b) Except as provided in subdivision (c) and (d), any person seeking to be relieved of the penalty shall file with the department a statement, under penalty of perjury, setting forth the facts upon which the person bases the claim for relief.",
    "(c) (1) Subject to paragraph (2), the department may grant relief of the penalty for any person in an area identified in a state of emergency proclamation made by the Governor for the period the state of emergency proclamation is effective, regardless of whether the person has filed a statement with the department pursuant to subdivision (b).",
    "(2) The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.",
    "(d) The department shall establish criteria that provide for efficient resolution of requests for relief pursuant to this section."]
  -- CA:46156@RTC46156.202247482
  | .ca46156 =>
    ["(a) If the department finds that a person’s failure to make a timely return or payment is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of the penalty provided by Sections 46154, 46154.1, 46160, 46251, and 46356.",
    "(b) Except as provided in subdivisions (c) and (d), any person seeking to be relieved of the penalty shall file with the department a statement, under penalty of perjury, setting forth the facts upon which the person bases the claim for relief.",
    "(c) (1) Subject to paragraph (2), the department may grant relief of the penalty for any person in an area identified in a state of emergency proclamation made by the Governor for the period the state of emergency proclamation is effective, regardless of whether the person has filed a statement with the department pursuant to subdivision (b).",
    "(2) The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.",
    "(d) The department shall establish criteria that provide for efficient resolution of requests for relief pursuant to this section."]
  -- CA:50112.2@RTC50112.2.202247491
  | .ca50112x2 =>
    ["(a) If the department finds that a person’s failure to make a timely report or payment is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of the penalties provided by Sections 50112, 50112.7, and 50119.",
    "(b) Except as provided in subdivisions (c) and (d), any person seeking to be relieved of the penalty shall file with the department a statement, under penalty of perjury, setting forth the facts upon which the person bases the claim for relief.",
    "(c) (1) Subject to paragraph (2), the department may grant relief of the penalty for any person in an area identified in a state of emergency proclamation made by the Governor for the period the state of emergency proclamation is effective, regardless of whether the person has filed a statement with the department pursuant to subdivision (b).",
    "(2) The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.",
    "(d) The department shall establish criteria that provide for efficient resolution of requests for relief pursuant to this section."]
  -- CA:55044@RTC55044.2022474100
  | .ca55044 =>
    ["(a) If the department finds that a person’s failure to make a timely return or payment is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of the penalty provided by Sections 34013, 55042, 55050, and 55086.",
    "(b) Except as provided in subdivisions (c) and (d), any person seeking to be relieved of the penalty shall file with the department a statement, under penalty of perjury, setting forth the facts upon which the person bases the claim for relief.",
    "(c) (1) Subject to paragraph (2), the department may grant relief of the penalty for any person in an area identified in a state of emergency proclamation made by the Governor for the period the state of emergency proclamation is effective, regardless of whether the person has filed a statement with the department pursuant to subdivision (b).",
    "(2) The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.",
    "(d) The department shall establish criteria that provide for efficient resolution of requests for relief pursuant to this section."]
  -- CA:60209@RTC60209.2022474111
  | .ca60209 =>
    ["(a) If the department finds that a person’s failure to make a timely report, return, or payment is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of the penalty provided by Sections 60207, 60250, 60301, 60338, and 60355.",
    "(b) Except as provided in subdivisions (c) and (d), any person seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(c) (1) Subject to paragraph (2), the department may grant relief of the penalty for any person in an area identified in a state of emergency proclamation made by the Governor for the period the state of emergency proclamation is effective, regardless of whether the person has filed a statement with the department pursuant to subdivision (b).",
    "(2) The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.",
    "(d) The department shall establish criteria that provide for efficient resolution of requests for relief pursuant to this section."]
  -- CA:7657@RTC7657.202247414
  | .ca7657 =>
    ["(a) If the department finds that a person’s failure to make a timely report, return, or payment is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of the penalty provided by Sections 7655, 7659.5, 7659.6, 7659.9 7660, 7705, and 7713.",
    "(b) Except as provided in subdivisions (c) and (d), any person seeking to be relieved of the penalty shall file with the department a statement under penalty of perjury setting forth the facts upon which that person bases the claim for relief.",
    "(c) (1) Subject to paragraph (2), the department may grant relief of the penalty for any person in an area identified in a state of emergency proclamation made by the Governor for the period the state of emergency proclamation is effective, regardless of whether the person has filed a statement with the department pursuant to subdivision (b).",
    "(2) The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.",
    "(d) The department shall establish criteria that provide for efficient resolution of requests for relief pursuant to this section."]
  -- CA:8877@RTC8877.202247419
  | .ca8877 =>
    ["(a) If the department finds that a person’s failure to make a timely return or payment is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of the penalty provided by Sections 8760, 8801, 8854, and 8876.",
    "(b) Except as provided in subdivisions (c) or (d), any person seeking to be relieved of the penalty shall file with the department a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(c) (1) Subject to paragraph (2), the department may grant relief of the penalty for any person in an area identified in a state of emergency proclamation made by the Governor for the period the state of emergency proclamation is effective, regardless of whether the person has filed a statement with the department pursuant to subdivision (b).",
    "(2) The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.",
    "(d) The department shall establish criteria that provide for efficient resolution of requests for relief pursuant to this section."]
  -- CA:30283@RTC30283.202247431
  | .ca30283 =>
    ["(a) If the department finds that a person’s failure to make a timely return or payment was due to a disaster, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of the interest provided by Sections 30171, 30185, 30190, 30223, and 30281.",
    "(b) Except as provided in subdivision (c), a person seeking to be relieved of the interest shall file with the department a statement under penalty of perjury setting forth the facts upon which the person bases their claim for relief.",
    "(c) (1) Subject to paragraph (2), the department may grant relief of the interest for any person in an area identified in a state of emergency proclamation made by the Governor for the period the state of emergency proclamation is effective, regardless of whether the person has filed a statement with the department pursuant to subdivision (b).",
    "(2) The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less."]
  -- CA:32256@RTC32256.20222993
  | .ca32256 =>
    ["(a) If the board finds that a person’s failure to make a timely report or payment was due to a disaster, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of the interest provided by Sections 32252, 32253, 32260, and 32291.",
    "(b) Except as provided in subdivision (c), a person seeking to be relieved of the interest shall file with the board a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(c) (1) Subject to paragraph (2), the board may grant relief of the interest for any person in an area identified in a state of emergency proclamation made by the Governor for the period the state of emergency proclamation is effective, regardless of whether the person has filed a statement with the board pursuant to subdivision (b).",
    "(2) The board may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or during the duration of the state of emergency, whichever is less."]
  -- CA:38453@RTC38453.202247446
  | .ca38453 =>
    ["(a) If the department finds that a person’s failure to make a timely return or payment was due to a disaster, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of the interest provided by Sections 38405, 38423, and 38451.",
    "(b) Except as provided in subdivision (c), a person seeking to be relieved of the interest shall file with the department a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(c) (1) Subject to paragraph (2), the department may grant relief of the interest for any person in an area identified in a state of emergency proclamation made by the Governor for the period the state of emergency proclamation is effective, regardless of whether the person has filed a statement with the department pursuant to subdivision (b).",
    "(2) The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less."]
  -- CA:40103@RTC40103.202247452
  | .ca40103 =>
    ["(a) If the department finds that a person’s failure to make a timely report or payment was due to a disaster, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of the interest provided by Sections 40065, 40067, 40083, and 40101.",
    "(b) Except as provided in subdivision (c), a person seeking to be relieved of the interest shall file with the department a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(c) (1) Subject to paragraph (2), the department may grant relief of the interest for any person in an area identified in a state of emergency proclamation made by the Governor for the period the state of emergency proclamation is effective, regardless of whether the person has filed a statement with the department pursuant to subdivision (b).",
    "(2) The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less."]
  -- CA:41097@RTC41097.202247460
  | .ca41097 =>
    ["(a) If the department finds that a person’s failure to make a timely return or payment was due to a disaster, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of the interest provided by Sections 41054, 41060, 41082, and 41095.",
    "(b) Except as provided in subdivision (c), a person seeking to be relieved of the interest shall file with the department a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(c) (1) Subject to paragraph (2), the department may grant relief of the interest for any person in an area identified in a state of emergency proclamation made by the Governor for the period the state of emergency proclamation is effective, regardless of whether the person has filed a statement with the department pursuant to subdivision (b).",
    "(2) The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less."]
  -- CA:43158@RTC43158.20247255
  | .ca43158 =>
    ["(a) If the California Department of Tax and Fee Administration finds that a person’s failure to make a timely return or payment was due to disaster, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of interest provided for by Sections 43154, 43155, 43155.01, 43170, 43201, and 43201.01.",
    "(b) Except as provided in subdivision (c), a person seeking to be relieved of interest shall file with the California Department of Tax and Fee Administration a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(c) (1) Subject to paragraph (2), the California Department of Tax and Fee Administration may grant relief of the interest for any person in an area identified in a state of emergency proclamation made by the Governor for the period the state of emergency proclamation is effective, regardless of whether the person has filed a statement with the department pursuant to subdivision (b).",
    "(2) The California Department of Tax and Fee Administration may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less."]
  -- CA:45156@RTC45156.202247476
  | .ca45156 =>
    ["(a) If the department finds that a person’s failure to make a timely return or payment was due to disaster, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of interest provided for by Sections 45152, 45153, 45160, and 45201.",
    "(b) Except as provided in subdivision (c), a person seeking to be relieved of interest shall file with the department a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(c) (1) Subject to paragraph (2), the department may grant relief of the interest for any person in an area identified in a state of emergency proclamation made by the Governor for the period the state of emergency proclamation is effective, regardless of whether the person has filed a statement with the department pursuant to subdivision (b).",
    "(2) The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less."]
  -- CA:46157@RTC46157.202247483
  | .ca46157 =>
    ["(a) If the department finds that a person’s failure to make a timely return or payment was due to a disaster, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of the interest provided by Sections 46153, 46154, 46160, and 46253.",
    "(b) Except as provided in subdivision (c), any person seeking to be relieved of the interest shall file with the department a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(c) (1) Subject to paragraph (2), the department may grant relief of the interest for any person in an area identified in a state of emergency proclamation made by the Governor for the period the state of emergency proclamation is effective, regardless of whether the person has filed a statement with the department pursuant to subdivision (b).",
    "(2) The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less."]
  -- CA:50112.3@RTC50112.3.202247492
  | .ca50112x3 =>
    ["(a) If the department finds that a person’s failure to make a timely report or payment was due to a disaster, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of the interest provided by Sections 50111, 50112, and 50112.7.",
    "(b) Except as provided in subdivision (c), any person seeking to be relieved of the interest provided by Sections 50111, 50112, and 50112.7 shall file with the department a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(c) (1) Subject to paragraph (2), the department may grant relief of the interest for any person in an area identified in a state of emergency proclamation made by the Governor for the period the state of emergency proclamation is effective, regardless of whether the person has filed a statement with the department pursuant to subdivision (b).",
    "(2) The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less."]
  -- CA:55046.5@RTC55046.5.2022474101
  | .ca55046x5 =>
    ["(a) If the department finds that a person’s failure to make a timely return or payment was due to a disaster, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of interest provided by Sections 55041, 55042, 55050, and 55061.",
    "(b) Except as provided in subdivision (c), any person seeking to be relieved of the interest shall file with the department a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(c) (1) Subject to paragraph (2), the department may grant relief of the interest for any person in an area identified in a state of emergency proclamation made by the Governor for the period the state of emergency proclamation is effective, regardless of whether the person has filed a statement with the department pursuant to subdivision (b).",
    "(2) The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less."]
  -- CA:60211@RTC60211.2022474112
  | .ca60211 =>
    ["(a) If the department finds that a person’s failure to make a timely return or payment was due to a disaster, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of the interest provided by Sections 60207, 60208, 60250, 60302, and 60339.",
    "(b) Except as provided in subdivision (c), person seeking to be relieved of the interest shall file with the department a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(c) (1) Subject to paragraph (2), the department may grant relief of the interest for any person in an area identified in a state of emergency proclamation made by the Governor for the period the state of emergency proclamation is effective, regardless of whether the person has filed a statement with the department pursuant to subdivision (b).",
    "(2) The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less."]
  -- CA:7658@RTC7658.202247415
  | .ca7658 =>
    ["(a) If the department finds that a person’s failure to make a timely return or payment was due to a disaster, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of the interest provided by Sections 7655, 7656, 7659.9, 7661, and 7706.",
    "(b) Except as provided in subdivision (c), a person seeking to be relieved of the interest shall file with the department a statement under penalty of perjury setting forth the facts upon which that person bases the claim for relief.",
    "(c) (1) Subject to paragraph (2), the department may grant relief of the interest for any person in an area identified in a state of emergency proclamation made by the Governor for the period the state of emergency proclamation is effective, regardless of whether the person has filed a statement with the department pursuant to subdivision (b).",
    "(2) The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less."]
  -- CA:8878@RTC8878.202247420
  | .ca8878 =>
    ["(a) If the department finds that a person’s failure to make a timely return or payment was due to a disaster, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of the interest provided by Sections 8754, 8760, 8803, and 8876.",
    "(b) Except as provided in subdivision (c), any person seeking to be relieved of the interest shall file with the department a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(c) (1) Subject to paragraph (2), the department may grant relief of the interest for any person in an area identified in a state of emergency proclamation made by the Governor for the period the state of emergency proclamation is effective, regardless of whether the person has filed a statement with the department pursuant to subdivision (b).",
    "(2) The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less."]
  -- CA:6593@RTC6593.20224745
  | .ca6593 =>
    ["(a) If the department finds that a person’s failure to make a timely return or payment was due to a disaster, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person may be relieved of the interest provided by Sections 6459, 6480.4, 6480.8, 6513, 6591, and 6592.5.",
    "(b) Except as provided in subdivision (c), a person seeking to be relieved of the interest shall file with the department a statement under penalty of perjury setting forth the facts upon which that person bases the claim for relief.",
    "(c) (1) Subject to paragraph (2), the department may grant relief of the interest for any person in an area identified in a state of emergency proclamation made by the Governor for the period the state of emergency proclamation is effective, regardless of whether the person has filed a statement with the department pursuant to subdivision (b).",
    "(2) The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less."]
  -- CA:6592@RTC6592.20224744
  | .ca6592 =>
    ["(a) (1) If the department finds that a person’s failure to make a timely return or payment is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person shall be relieved of the penalties provided by Sections 6452.05, 6476, 6477, 6479.3, 6480.4, 6511, 6565, 6591, 7051.2, 7073, and 7074.",
    "(2) If the department finds, with respect to the information return required by Section 6452.05, that a person’s failure to accurately disclose information is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person shall be relieved of the relevant penalty provided by Section 6591.3.",
    "(b) Except as provided in subdivisions (c) and (d), a person seeking to be relieved of the penalty shall file with the department a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief.",
    "(c) (1) Subject to paragraph (2), the department may grant relief of the penalty for any person in an area identified in a state of emergency proclamation made by the Governor for the period the state of emergency proclamation is effective, regardless of whether the person has filed a statement with the department pursuant to subdivision (b).",
    "(2) The department may grant the relief in paragraph (1) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.",
    "(d) The department shall establish criteria that provides for efficient resolution of requests for relief pursuant to this section."]
  -- CA:6591.5@RTC6591.5.19912365.2
  | .ca6591x5 =>
    ["(a) (1) For interest required to be paid to the state upon underpayments of tax to the state, “ modified adjusted rate per annum” means the adjusted annual rate established pursuant to subdivision (c), plus three percentage points.",
    "(2) For interest required to be paid by the state upon overpayments of tax, “modified adjusted rate per annum” means the adjusted annual rate established pursuant to subdivision (d).",
    "(b) “Modified adjusted rate per month, or fraction thereof” means the modified adjusted rate per annum divided by 12.",
    "(c) The rate established for interest to be paid upon underpayments of tax shall be determined in accordance with the provisions of Section 6621 of the Internal Revenue Code which establish the underpayment rate, except that the determination specified in Section 6621(b) of the Internal Revenue Code shall be modified to be determined semiannually as follows:",
    "(1) The rate for January shall apply for the following July 1 to December 31, inclusive.",
    "(2) The rate for July shall apply for the following January 1 to June 30, inclusive.",
    "(d) (1) Except as provided in paragraph (2), the rate established for interest to be paid by the state upon overpayments of tax shall be equal to the bond equivalent rate of 13-week treasury bills auctioned, rounded to the nearest full percent (or if a multiple of one-half of 1 percent, the rate shall be increased to the next highest full percent), as follows:",
    "(A) The bond equivalent rate of 13-week treasury bills established at the first auction held during the month of January shall apply for the following July 1 to December 31, inclusive.",
    "(B) The bond equivalent rate of 13-week treasury bills established at the first auction held during the month of July shall apply for the following January 1 to June 30, inclusive.",
    "(2) For the period July 1, 1991, through June 30, 1992, the rate to be paid by the state upon overpayments of tax shall be equal to the bond equivalent rate of 13-week treasury bills established at the auction held on July 1, 1991, rounded to the nearest full percent (or if a multiple of one-half of 1 percent, the rate shall be increased to the next highest full percent).",
    "(e) For purposes of this part, and any other provision of law referencing this method of computation, in computing the amount of any interest required to be paid by the state or by the taxpayer, or any other amount determined by reference to that amount of interest, that interest and that amount shall be computed as simple interest, not compound interest."]
  -- CA:30281.5@RTC30281.5.202143226
  | .ca30281x5 =>
    ["(a) If the department finds, taking into account all facts and circumstances, that it is inequitable to compute interest at the modified adjusted rate per month or fraction thereof, as defined in subdivision (b) of Section 6591.5, interest shall be computed at the modified adjusted daily rate from the date on which the tax was due until the date of payment, if all of the following occur:",
    "(1) The payment of tax was made one business day after the date the tax was due.",
    "(2) The person was granted relief from all penalties that applied to that payment of tax.",
    "(3) The person files a request for an adjustment.",
    "(b) For purposes of this section, “modified adjusted daily rate” means the modified adjusted rate per annum as defined in subdivision (a) of Section 6591.5 determined on a daily basis by dividing the modified adjusted rate per annum by 365.",
    "(c) For purposes of this section, “business day” means any day other than a Saturday, Sunday, or any day designated as a state holiday.",
    "(d) This section shall not apply to any payment made pursuant to a deficiency determination, a determination where no report or return has been filed, or a jeopardy determination issued by the department.",
    "(e) This section shall only apply to electronic payments of taxes."]
  -- CA:32252.5@RTC32252.5.202143229
  | .ca32252x5 =>
    ["(a) If the department finds, taking into account all facts and circumstances, that it is inequitable to compute interest at the modified adjusted rate per month or fraction thereof, as defined in subdivision (b) of Section 6591.5, interest shall be computed at the modified adjusted daily rate from the date on which the tax was due until the date of payment, if all of the following occur:",
    "(1) The payment of tax was made one business day after the date the tax was due.",
    "(2) The person was granted relief from all penalties that applied to that payment of tax.",
    "(3) The person files a request for an adjustment.",
    "(b) For purposes of this section, “modified adjusted daily rate” means the modified adjusted rate per annum as defined in subdivision (a) of Section 6591.5 determined on a daily basis by dividing the modified adjusted rate per annum by 365.",
    "(c) For purposes of this section, “business day” means any day other than a Saturday, Sunday, or any day designated as a state holiday.",
    "(d) This section shall not apply to any payment made pursuant to a deficiency determination, a determination where no return has been filed, or a jeopardy determination issued by the department.",
    "(e) This section shall only apply to electronic payments of taxes."]
  -- CA:38451.5@RTC38451.5.202143236
  | .ca38451x5 =>
    ["(a) If the department finds, taking into account all facts and circumstances, that it is inequitable to compute interest at the modified adjusted rate per month or fraction thereof, as defined in Section 6591.5, interest shall be computed at the modified adjusted daily rate from the date on which the tax was due until the date of payment, if all of the following occur:",
    "(1) The payment of the tax was made one business day after the date the tax was due.",
    "(2) The person was granted relief from all penalties that applied to that tax payment.",
    "(3) The person files a request for an adjustment.",
    "(b) For purposes of this section:",
    "(1) “Business day” means any day other than a Saturday, Sunday, or any day designated as a state holiday.",
    "(2) “Department” means the California Department of Tax and Fee Administration.",
    "(3) “Modified adjusted daily rate” means the modified adjusted rate per annum as defined in subdivision (a) of Section 6591.5 determined on a daily basis by dividing the modified adjusted rate per annum by 365.",
    "(c) This section shall not apply to any payment made pursuant to a deficiency determination, a determination if no return has been filed, or a jeopardy determination issued by the department.",
    "(d) This section shall apply only to electronic payments of taxes."]
  -- CA:40101.5@RTC40101.5.202143240
  | .ca40101x5 =>
    ["(a) If the department finds, taking into account all facts and circumstances, that it is inequitable to compute interest at the modified adjusted rate per month or fraction thereof, as defined in subdivision (b) of Section 6591.5, interest shall be computed at the modified adjusted daily rate from the date on which the surcharge was due until the date of payment, if all of the following occur:",
    "(1) The payment of the surcharge was made one business day after the date the surcharge was due.",
    "(2) The person was granted relief from all penalties that applied to that payment of the surcharge.",
    "(3) The person files a request for an adjustment.",
    "(b) For purposes of this section, “modified adjusted daily rate” means the modified adjusted rate per annum as defined in subdivision (a) of Section 6591.5 determined on a daily basis by dividing the modified adjusted rate per annum by 365.",
    "(c) For purposes of this section, “business day” means any day other than a Saturday, Sunday, or any day designated as a state holiday.",
    "(d) This section shall not apply to any payment made pursuant to a deficiency determination, or a determination where no return has been filed.",
    "(e) This section shall only apply to electronic payments of surcharges."]
  -- CA:41095.5@RTC41095.5.202274727
  | .ca41095x5 =>
    ["(a) If the department finds, taking into account all facts and circumstances, that it is inequitable to compute interest at the modified adjusted rate per month or fraction thereof, as defined in subdivision (b) of Section 6591.5, interest shall be computed at the modified adjusted daily rate from the date on which the surcharges were due until the date of payment, if all of the following occur:",
    "(1) The payment of the surcharges was made one business day after the date the surcharges were due.",
    "(2) The person was granted relief from all penalties that applied to that payment of the surcharges.",
    "(3) The person files a request for a one-day adjustment.",
    "(b) For purposes of this section, “modified adjusted daily rate” means the modified adjusted rate per annum as defined in subdivision (a) of Section 6591.5 determined on a daily basis by dividing the modified adjusted rate per annum by 365.",
    "(c) For the purposes of this section, “department” means the California Department of Tax and Fee Administration.",
    "(d) For purposes of this section, “business day” means any day other than a Saturday, Sunday, or any day designated as a state holiday.",
    "(e) This section shall not apply to any payment made pursuant to a deficiency determination, or a determination where no return has been filed.",
    "(f) This section shall only apply to electronic payments of surcharges."]
  -- CA:43155.5@RTC43155.5.2021432153
  | .ca43155x5 =>
    ["(a) If the department finds, taking into account all facts and circumstances, that it is inequitable to compute interest at the modified adjusted rate per month or fraction thereof, as defined in subdivision (b) of Section 6591.5, interest shall be computed at the modified adjusted daily rate from the date on which the tax or prepayment was due until the date of payment, if all of the following occur:",
    "(1) The payment of tax or the prepayment was made one business day after the date the tax or prepayment was due.",
    "(2) The person was granted relief from all penalties that applied to that payment of tax or prepayment.",
    "(3) The person files a request for an adjustment.",
    "(b) For purposes of this section, “modified adjusted daily rate” means the modified adjusted rate per annum as defined in subdivision (a) of Section 6591.5 determined on a daily basis by dividing the modified adjusted rate per annum by 365.",
    "(c) For purposes of this section, “department” means the California Department of Tax and Fee Administration.",
    "(d) For purposes of this section, “business day” means any day other than a Saturday, Sunday, or any day designated as a state holiday.",
    "(e) This section shall not apply to any payment made pursuant to a deficiency determination, a determination where no report or return has been filed, or a jeopardy determination issued by the department.",
    "(f) This section shall only apply to electronic payments or prepayments of taxes."]
  -- CA:45153.5@RTC45153.5.2021432162
  | .ca45153x5 =>
    ["(a) If the department finds, taking into account all facts and circumstances, that it is inequitable to compute interest at the modified adjusted rate per month or fraction thereof, as defined in subdivision (b) of Section 6591.5, interest shall be computed at the modified adjusted daily rate from the date on which the fee was due until the date of payment, if all of the following occur:",
    "(1) The payment of the fee was made one business day after the date the fee was due.",
    "(2) The person was granted relief from all penalties that applied to that fee payment.",
    "(3) The person files a request for an adjustment.",
    "(b) For purposes of this section, “modified adjusted daily rate” means the modified adjusted rate per annum, as defined in subdivision (a) of Section 6591.5, determined on a daily basis by dividing the modified adjusted rate per annum by 365.",
    "(c) For purposes of this section, “business day” means any day other than a Saturday, Sunday, or any day designated as a state holiday.",
    "(d) This section does not apply to any payment made pursuant to a deficiency determination, a determination where a return has not been filed, or a jeopardy determination issued by the department.",
    "(e) This section only applies to electronic payments of fees."]
  -- CA:46154.5@RTC46154.5.2021432164
  | .ca46154x5 =>
    ["(a) If the department finds, taking into account all facts and circumstances, that it is inequitable to compute interest at the modified adjusted rate per month or fraction thereof, as defined in subdivision (b) of Section 6591.5, interest shall be computed at the modified adjusted daily rate from the date on which the fee was due until the date of payment, if all of the following occur:",
    "(1) The payment of the fee was made one business day after the date the fee was due.",
    "(2) The person was granted relief from all penalties that applied to that fee payment.",
    "(3) The person files a request for an adjustment.",
    "(b) For purposes of this section, “modified adjusted daily rate” means the modified adjusted rate per annum as defined in subdivision (a) of Section 6591.5 determined on a daily basis by dividing the modified adjusted rate per annum by 365.",
    "(c) For purposes of this section, “business day” means any day other than a Saturday, Sunday, or any day designated as a state holiday.",
    "(d) This section shall not apply to any payment made pursuant to a deficiency determination, a determination where no return has been filed, or a jeopardy determination issued by the department.",
    "(e) This section shall only apply to electronic payments of fees."]
  -- CA:50112.1@RTC50112.1.2021432166
  | .ca50112x1 =>
    ["(a) If the department finds, taking into account all facts and circumstances, that it is inequitable to compute interest at the modified adjusted rate per month or fraction thereof, as defined in subdivision (b) of Section 6591.5, interest shall be computed at the modified adjusted daily rate from the date on which the fee was due until the date of payment, if all of the following occur:",
    "(1) The payment of the fee was made one business day after the date the fee was due.",
    "(2) The person was granted relief from all penalties that applied to that fee payment.",
    "(3) The person files a request for an adjustment.",
    "(b) For purposes of this section, “modified adjusted daily rate” means the modified adjusted rate per annum, as defined in subdivision (a) of Section 6591.5, determined on a daily basis by dividing the modified adjusted rate per annum by 365.",
    "(c) For purposes of this section, “business day” means any day other than a Saturday, Sunday, or any day designated as a state holiday.",
    "(d) This section does not apply to any payment made pursuant to a deficiency determination, a determination where a return has not been filed, or a jeopardy determination issued by the department.",
    "(e) This section only applies to electronic payments of fees."]
  -- CA:55042.5@RTC55042.5.2021432169
  | .ca55042x5 =>
    ["(a) If the department finds, taking into account all facts and circumstances, that it is inequitable to compute interest at the modified adjusted rate per month or fraction thereof, as defined in subdivision (b) of Section 6591.5, interest shall be computed at the modified adjusted daily rate from the date on which the fee was due until the date of payment, if all of the following occur:",
    "(1) The payment of the fee was made one business day after the date the fee was due.",
    "(2) The person was granted relief from all penalties that applied to that fee payment.",
    "(3) The person files a request for an adjustment.",
    "(b) For purposes of this section, “modified adjusted daily rate” means the modified adjusted rate per annum, as defined in subdivision (a) of Section 6591.5, determined on a daily basis by dividing the modified adjusted rate per annum by 365.",
    "(c) For purposes of this section, “business day” means any day other than a Saturday, Sunday, or any day designated as a state holiday.",
    "(d) This section does not apply to any payment made pursuant to a deficiency determination, a determination where a return has not been filed, or a jeopardy determination issued by the department.",
    "(e) This section only applies to electronic payments of fees."]
  -- CA:60207.5@RTC60207.5.2021432172
  | .ca60207x5 =>
    ["(a) If the department finds, taking into account all facts and circumstances, that it is inequitable to compute interest at the modified adjusted rate per month or fraction thereof, as defined in subdivision (b) of Section 6591.5, interest shall be computed at the modified adjusted daily rate from the date on which the tax was due until the date of payment, if all of the following occur:",
    "(1) The payment of tax was made one business day after the date the tax was due.",
    "(2) The person was granted relief from all penalties that applied to that payment of tax.",
    "(3) The person files a request for an adjustment.",
    "(b) For purposes of this section, “modified adjusted daily rate” means the modified adjusted rate per annum, as defined in subdivision (a) of Section 6591.5, determined on a daily basis by dividing the modified adjusted rate per annum by 365.",
    "(c) For purposes of this section, “business day” means any day other than a Saturday, Sunday, or any day designated as a state holiday.",
    "(d) This section does not apply to any payment made pursuant to a deficiency determination, a determination where a return has not been filed, or a jeopardy determination issued by the department.",
    "(e) This section only applies to electronic payments of taxes."]
  -- CA:7655.5@RTC7655.5.202143216
  | .ca7655x5 =>
    ["(a) If the department finds, taking into account all facts and circumstances, that it is inequitable to compute interest at the modified adjusted rate per month or fraction thereof, as defined in subdivision (b) of Section 6591.5, interest shall be computed at the modified adjusted daily rate from the date on which the tax or prepayment was due until the date of payment, if all of the following occur:",
    "(1) The payment of tax or the prepayment was made one business day after the date the tax or prepayment was due.",
    "(2) The person was granted relief from all penalties that applied to that payment of tax or prepayment.",
    "(3) The person files for an adjustment.",
    "(b) For purposes of this section, “modified adjusted daily rate” means the modified adjusted rate per annum as defined in subdivision (a) of Section 6591.5 determined on a daily basis by dividing the modified adjusted rate per annum by 365.",
    "(c) For purposes of this section, “business day” means any day other than a Saturday, Sunday, or any day designated as a state holiday.",
    "(d) This section shall not apply to any payment made pursuant to a deficiency determination, a determination where no return has been filed, or a jeopardy determination issued by the department.",
    "(e) This section shall only apply to electronic payments or prepayments of taxes."]
  -- CA:8876.5@RTC8876.5.202143217
  | .ca8876x5 =>
    ["(a) If the department finds, taking into account all facts and circumstances, that it is inequitable to compute interest at the modified adjusted rate per month or fraction thereof, as defined in subdivision (b) of Section 6591.5, interest shall be computed at the modified adjusted daily rate from the date on which the tax was due until the date of payment, if all of the following occur:",
    "(1) The payment of tax was made one business day after the date the tax was due.",
    "(2) The person was granted relief from all penalties that applied to that payment of tax.",
    "(3) The person files a request for an adjustment.",
    "(b) For purposes of this section, “modified adjusted daily rate” means the modified adjusted rate per annum as defined in subdivision (a) of Section 6591.5 determined on a daily basis by dividing the modified adjusted rate per annum by 365.",
    "(c) For purposes of this section, “business day” means any day other than a Saturday, Sunday, or any day designated as a state holiday.",
    "(d) This section shall not apply to any payment made pursuant to a deficiency determination, a determination where no return has been filed, or a jeopardy determination issued by the department.",
    "(e) This section shall only apply to electronic payments of taxes."]
  -- CA:6591.6@RTC6591.6.202143214
  | .ca6591x6 =>
    ["(a) If the department finds, taking into account all facts and circumstances, that it is inequitable to compute interest at the modified adjusted rate per month or fraction thereof, as defined in subdivision (b) of Section 6591.5, interest shall be computed at the modified adjusted daily rate from the date on which the tax or prepayment was due until the date of payment, if all of the following occur:",
    "(1) The payment of tax or the prepayment was made one business day after the date the tax or prepayment was due.",
    "(2) The person was granted relief from all penalties that applied to that payment of tax or prepayment.",
    "(3) The person files a request for an adjustment.",
    "(b) For purposes of this section, “modified adjusted daily rate” means the modified adjusted rate per annum as defined in subdivision (a) of Section 6591.5 determined on a daily basis by dividing the modified adjusted rate per annum by 365.",
    "(c) For purposes of this section, “business day” means any day other than a Saturday, Sunday, or any day designated as a state holiday.",
    "(d) This section shall not apply to any payment made pursuant to a deficiency determination, a determination where no return has been filed, or a jeopardy determination issued by the department.",
    "(e) This section shall only apply to electronic payments or prepayments of taxes."]
  -- CA:30185@RTC30185.20162574
  | .ca30185 =>
    ["(a) Except as provided in subdivision (b) and otherwise provided in Section 30172, the board for good cause may extend for not to exceed one month the time for making any report or return or paying any amount of tax required under this part. The extension may be granted at any time provided a request therefor is filed with the board within or prior to the period for which the extension may be granted.",
    "(b) (1) In the case of a disaster, the board, for a period not to exceed three months, may extend the time for making any report or return or paying any tax required under this part. The extension may be granted at any time provided a request therefor is filed with the board within or before the period for which the extension may be granted.",
    "(2) For purposes of this section, “disaster” means fire, flood, storm, tidal wave, earthquake, or similar public calamity, whether or not resulting from natural causes.",
    "(c) Any person to whom an extension is granted pursuant to this section shall pay, in addition to the amount of tax, interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the amount of tax would have been due without the extension to the date of payment."]
  -- CA:32253@RTC32253.20162575
  | .ca32253 =>
    ["(a) Except as provided in subdivision (b), the board for good cause may extend for not to exceed one month the time for making any report or paying any tax.",
    "(b) (1) In the case of a disaster, the board, for a period not to exceed three months, may extend the time for making any report or return or paying any tax required under this part. The extension may be granted at any time provided a request therefor is filed with the board within or before the period for which the extension may be granted.",
    "(2) For purposes of this section, “disaster” means fire, flood, storm, tidal wave, earthquake, or similar public calamity, whether or not resulting from natural causes.",
    "(c) Any person to whom an extension is granted and who pays the tax within the period for which the extension is granted shall pay, in addition to the tax, interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date the tax would have been due without the extension to the date of payment."]
  -- CA:38405@RTC38405.202143232
  | .ca38405 =>
    ["(a) Except as provided in subdivision (b), the California Department of Tax and Fee Administration for good cause may extend for not to exceed one month the time for making any return or paying any amount required to be paid under this part. The extension may be granted at any time provided a request therefor is filed with the California Department of Tax and Fee Administration within or prior to the period for which the extension may be granted.",
    "(b) (1) In the case of a disaster, the California Department of Tax and Fee Administration, for a period not to exceed three months, may extend the time for making any report or return or paying any tax required under this part. The extension may be granted at any time provided a request therefor is filed with the California Department of Tax and Fee Administration within or before the period for which the extension may be granted.",
    "(2) For purposes of this section, “disaster” means fire, flood, storm, tidal wave, earthquake, or similar public calamity, whether or not resulting from natural causes.",
    "(c) Any person to whom an extension is granted shall pay, in addition to the tax, interest at the modified adjusted rate per month, or fraction thereof, as defined in Section 6591.5, from the date on which the tax would have been due without the extension until the date of payment."]
  -- CA:40065@RTC40065.20162577
  | .ca40065 =>
    ["(a) Except as provided in subdivision (b), the board for good cause may extend not to exceed one month the time for making any return or paying any amount required to be paid under this part. The extension may be granted at any time provided a request therefor is filed with the board within or prior to the period for which the extension may be granted.",
    "(b) (1) In the case of a disaster, the board, for a period not to exceed three months, may extend the time for making any report or return or paying any surcharge required under this part. The extension may be granted at any time provided a request therefor is filed with the board within or before the period for which the extension may be granted.",
    "(2) For purposes of this section, “disaster” means fire, flood, storm, tidal wave, earthquake, or similar public calamity, whether or not resulting from natural causes.",
    "(c) Any person to whom an extension is granted shall pay, in addition to the surcharge, interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the surcharge would have been due without the extension of the date of payment."]
  -- CA:41054@RTC41054.202143271
  | .ca41054 =>
    ["(a) Except as provided in subdivision (b), the department, for good cause, may extend not to exceed one month the time for making any return or paying any amount required to be paid under this part. The extension may be granted at any time provided a request therefor is filed with the department within or prior to the period for which the extension may be granted.",
    "(b) (1) In the case of a disaster, the department, for a period not to exceed three months, may extend the time for making any report or return or paying any surcharge required under this part. The extension may be granted at any time provided a request therefor is filed with the department within or before the period for which the extension may be granted.",
    "(2) For purposes of this section, “disaster” means fire, flood, storm, tidal wave, earthquake, or similar public calamity, whether or not resulting from natural causes."]
  -- CA:43154@RTC43154.20162579
  | .ca43154 =>
    ["(a) Except as provided in subdivision (b), the board for good cause may extend, for a period of time not to exceed one month, the time for making any return or paying any amount required to be paid under this part. The extension may be granted at any time provided a request therefor is filed with the board within or prior to the period for which the extension may be granted.",
    "(b) (1) In the case of a disaster, the board, for a period not to exceed three months, may extend the time for making any report or return or paying any tax required under this part. The extension may be granted at any time provided a request therefor is filed with the board within or before the period for which the extension may be granted.",
    "(2) For purposes of this section, “disaster” means fire, flood, storm, tidal wave, earthquake, or similar public calamity, whether or not resulting from natural causes.",
    "(c) Any person to whom an extension is granted shall pay, in addition to the tax, interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the tax would have been due without the extension until the date of payment."]
  -- CA:45152@RTC45152.201625710
  | .ca45152 =>
    ["(a) Except as provided in subdivision (b), the board for good cause may extend, for not to exceed one month, the time for making any report or return or paying any amount required to be paid under this part. The extension may be granted at any time if a request therefor is filed with the board within or prior to the period for which the extension may be granted.",
    "(b) (1) In the case of a disaster, the board, for a period not to exceed three months, may extend the time for making any report or return or paying any fee required under this part. The extension may be granted at any time provided a request therefor is filed with the board within or before the period for which the extension may be granted.",
    "(2) For purposes of this section, “disaster” means fire, flood, storm, tidal wave, earthquake, or similar public calamity, whether or not resulting from natural causes.",
    "(c) Any person to whom an extension is granted shall pay, in addition to the fee, interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5 from the date on which the fee would have been due without the extension until the date of payment."]
  -- CA:46153@RTC46153.201625711
  | .ca46153 =>
    ["(a) Except as provided in subdivision (b), the board, for good cause, may extend, for a period not to exceed one month, the time for making any return or paying any amount required to be paid under this part. The extension may be granted at any time if a request for the extension is filed with the board within or prior to the period for which the extension may be granted.",
    "(b) (1) In the case of a disaster, the board, for a period not to exceed three months, may extend the time for making any report or return or paying any fee required under this part. The extension may be granted at any time provided a request therefor is filed with the board within or before the period for which the extension may be granted.",
    "(2) For purposes of this section, “disaster” means fire, flood, storm, tidal wave, earthquake, or similar public calamity, whether or not resulting from natural causes.",
    "(c) Any person to whom an extension is granted shall pay, in addition to the fee, interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5 from the date on which the fee would have been due without the extension until the date of payment."]
  -- CA:55041@RTC55041.201625713
  | .ca55041 =>
    ["(a) Except as provided in subdivision (b), the board for good cause may extend, for not to exceed one month, the time for making any return or paying any amount required to be paid under this part. The extension may be granted at any time if a request therefor is filed with the board within or prior to the period for which the extension may be granted.",
    "(b) (1) In the case of a disaster, the board, for a period not to exceed three months, may extend the time for making any report or return or paying any fee required under this part. The extension may be granted at any time provided a request therefor is filed with the board within or before the period for which the extension may be granted.",
    "(2) For purposes of this section, “disaster” means fire, flood, storm, tidal wave, earthquake, or similar public calamity, whether or not resulting from natural causes.",
    "(c) Any person to whom an extension is granted shall pay, in addition to the fee, interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5 from the date on which the fee would have been due without the extension until the date of payment."]
  -- CA:60208@RTC60208.201625714
  | .ca60208 =>
    ["(a) Except as provided in subdivision (b), the board for good cause may extend for a period not to exceed one month, the time for making any report or return or paying any tax required under this part. The extension may be granted at any time provided a request therefor is filed with the board within or prior to the period for which the extension may be granted.",
    "(b) (1) In the case of a disaster, the board, for a period not to exceed three months, may extend the time for making any report or return or paying any tax required under this part. The extension may be granted at any time provided a request therefor is filed with the board within or before the period for which the extension may be granted.",
    "(2) For purposes of this section, “disaster” means fire, flood, storm, tidal wave, earthquake, or similar public calamity, whether or not resulting from natural causes.",
    "(c) Any person to whom an extension is granted shall pay, in addition to the tax, interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the tax would have been due without the extension to the date of payment."]
  -- CA:7656@RTC7656.20162572
  | .ca7656 =>
    ["(a) Except as provided in subdivision (b), the board for good cause may extend for not to exceed one month the time for making any report or return or paying any tax required under this part. The extension may be granted at any time if a request therefor is filed with the board within or prior to the period for which the extension may be granted.",
    "(b) (1) In the case of a disaster, the board, for a period not to exceed three months, may extend the time for making any report or return or paying any tax required under this part. The extension may be granted at any time provided a request therefor is filed with the board within or before the period for which the extension may be granted.",
    "(2) For purposes of this section, “disaster” means fire, flood, storm, tidal wave, earthquake, or similar public calamity, whether or not resulting from natural causes.",
    "(c) Any person to whom an extension is granted shall pay, in addition to the tax, interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the tax would have been due without the extension to the date of payment."]
  -- CA:8754@RTC8754.20162573
  | .ca8754 =>
    ["(a) Except as provided in subdivision (b), the board for good cause may extend for not to exceed one month the time for making any return or paying any tax required under this part. The extension may be granted at any time, provided a request therefor is filed with the board within or prior to the period for which the extension may be granted.",
    "(b) (1) In the case of a disaster, the board, for a period not to exceed three months, may extend the time for making any report or return or paying any tax required under this part. The extension may be granted at any time provided a request therefor is filed with the board within or before the period for which the extension may be granted.",
    "(2) For purposes of this section, “disaster” means fire, flood, storm, tidal wave, earthquake, or similar public calamity, whether or not resulting from natural causes.",
    "(c) Any user to whom an extension is granted shall pay, in addition to the tax, interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the tax would have been due without the extension to the date of payment."]
  -- CA:50111@RTC50111.201625712
  | .ca50111 =>
    ["(a) Except as provided in subdivision (b), the board for good cause may extend, for up to one month, the time period within which a person is required to submit a report or pay a sum of money under this part. The extension may be granted at any time if a request is filed with the board within, or prior to the commencement of, the period for which the extension may be granted.",
    "(b) (1) In the case of a disaster, the board, for a period not to exceed three months, may extend the time for making any report or return or paying any fee required under this part. The extension may be granted at any time provided a request therefor is filed with the board within or before the period for which the extension may be granted.",
    "(2) For purposes of this section, “disaster” means fire, flood, storm, tidal wave, earthquake, or similar public calamity, whether or not resulting from natural causes.",
    "(c) Any person to whom an extension is granted shall pay, in addition to the fee, interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the fee would have been due without the extension until the date of payment."]
  -- CA:30172@RTC30172.1961884
  | .ca30172 =>
    ["The board for good cause may extend for not to exceed five days the time for paying any amount owing for stamps or meter register settings purchased on the deferred-payment basis provided a request for the extension is filed with the board within or prior to the period for which the extension may be granted."]
  -- CA:6459@RTC6459.20162571
  | .ca6459 =>
    ["(a) (1) Except as provided in subdivisions (b) and (c), the board for good cause may extend for not to exceed one month the time for making any return or paying any amount required to be paid under this part. The extension may be granted at any time provided a request therefor is filed with the board within or prior to the period for which the extension may be granted.",
    "(2) Any person to whom an extension is granted shall pay, in addition to the tax, interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the tax would have been due without the extension until the date of payment.",
    "(b) (1) The board may grant an extension for more than one month if both of the following conditions occur:",
    "(A) A budget for the state has not been adopted by July 1.",
    "(B) The person requesting the extension is a creditor of the state who has not been paid because of the state’s failure to timely adopt a budget.",
    "(2) Any extension granted under this subdivision shall expire no later than the last day of the month following the month in which the budget is adopted or one month from the due date of the return or payment, whichever comes later.",
    "(3) Any person to whom an extension has been granted under this subdivision shall pay, in addition to the tax, interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the tax would have been due without the extension until the date of payment. However, no interest shall be due on that portion of the payment equivalent to the amount due to the person from the state on the due date of the payment.",
    "(c) (1) In the case of a disaster, the board, for a period not to exceed three months, may extend the time for making any report or return or paying any tax required under this part. The extension may be granted at any time provided a request therefor is filed with the board within or before the period for which the extension may be granted.",
    "(2) Any person to whom an extension is granted shall pay, in addition to the tax, interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the tax would have been due without the extension until the date of payment.",
    "(3) For purposes of this section, “disaster” means fire, flood, storm, tidal wave, earthquake, or similar public calamity, whether or not resulting from natural causes."]
  -- CA:6459.5@RTC6459.5.20224743
  | .ca6459x5 =>
    ["(a) Subject to subdivision (c), if the Governor issues a state of emergency proclamation, the department may extend the time, for a period not to exceed three months, for making any report or return or paying any tax required under this part for any person in an area identified in the state of emergency proclamation.",
    "(b) If the department makes an extension pursuant to subdivision (a), any person in an area identified in a state of emergency proclamation shall not be required to file a request for the extension.",
    "(c) The department may make the extension in subdivision (a) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less."]
  -- CA:11501@RTC11501.1996872147
  | .ca11501 =>
    ["At any time within four years after any person is delinquent in the payment of any amount herein required to be paid, or within 10 years after the last recording of an abstract under Section 11495 or the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, the board or its authorized representative may issue a warrant for the enforcement of any liens and for the collection of any amount required to be paid to the state under this part. The warrant shall be directed to any sheriff or marshal and shall have the same effect as a writ of execution. The warrant shall be levied and sale made pursuant to it in the same manner and with the same effect as a levy of and a sale pursuant to a writ of execution."]
  -- CA:19231@RTC19231.19933126
  | .ca19231 =>
    ["The Franchise Tax Board or its authorized representative may issue a warrant for the collection of any tax, interest, or penalty and for the enforcement of any lien."]
  -- CA:19232@RTC19232.1998931448
  | .ca19232 =>
    ["The warrant shall be directed to any sheriff, marshal, or the Department of the California Highway Patrol and shall have the same force and effect as a writ of execution. The warrant shall be levied and sale made pursuant to it in the same manner and with the same force and effect as a levy of and sale pursuant to a writ of execution."]
  -- CA:30341@RTC30341.1996872153
  | .ca30341 =>
    ["At any time within three years after any person is delinquent in the payment of any amount herein required to be paid, or within 10 years after the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, the board or its authorized representative may issue a warrant for the enforcement of any liens and for the collection of any amount required to be paid to the state under this part. The warrant shall be directed to any sheriff or marshal and shall have the same effect as a writ of execution. The warrant shall be levied and sale made pursuant to it in the same manner and with the same effect as a levy and a sale pursuant to a writ of execution."]
  -- CA:32365@RTC32365.1996872155
  | .ca32365 =>
    ["At any time within three years after any person is delinquent in the payment of any amount herein required to be paid, or within 10 years after the last recording of an abstract under Section 32362 or the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, the board or its authorized representative may issue a warrant for the enforcement of any liens and for the collection of any amount required to be paid to the state under this part. The warrant shall be directed to any sheriff or marshal and shall have the same effect as a writ of execution. The warrant shall be levied and sale made pursuant to it in the same manner and with the same effect as a levy of and a sale pursuant to a writ of execution."]
  -- CA:38541@RTC38541.1996872157
  | .ca38541 =>
    ["At any time within three years after any person is delinquent in the payment of any amount herein required to be paid, or within 10 years after the last recording of an abstract under Section 38523 or the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, the board or its authorized representative may issue a warrant for the enforcement of any liens and for the collection of any amount required to be paid to the state under this part. The warrant shall be directed to any sheriff or marshal and shall have the same effect as a writ of execution. The warrant shall be levied and sale made pursuant to it in the same manner and with the same effect as a levy of and a sale pursuant to a writ of execution."]
  -- CA:40161@RTC40161.1996872159
  | .ca40161 =>
    ["At any time within five years after any person is delinquent in the payment of any amount required to be paid under this part the board or its authorized representative may issue a warrant for the collection of any amount required to be paid to the state under this part. The warrant shall be directed to any sheriff or marshal and shall have the same effect as a writ of execution. The warrant shall be levied and sale made pursuant to it in the same manner and with the same effect as a levy and a sale pursuant to a writ of execution."]
  -- CA:41125@RTC41125.2021432122
  | .ca41125 =>
    ["At any time within five years after any person is delinquent in the payment of any amount required to be paid under this part the department or its authorized representative may issue a warrant for the collection of any amount required to be paid to the state under this part. The warrant shall be directed to any sheriff or marshal and shall have the same effect as a writ of execution. The warrant shall be levied and sale made pursuant to it in the same manner and with the same effect as a levy and a sale pursuant to a writ of execution."]
  -- CA:43421@RTC43421.1996872163
  | .ca43421 =>
    ["At any time within three years after any person is delinquent in the payment of any amount herein required to be paid, or within 10 years after the last recording of an abstract under Section 43412 or the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, the board, or its authorized representative, may issue a warrant for the enforcement of any liens and for the collection of any amount required to be paid to the state under this part. The warrant shall be directed to any sheriff or marshal and shall have the same effect as a writ of execution. The warrant shall be levied and sale made pursuant to it in the same manner and with the same effect as a levy of, and sale pursuant to, a writ of execution."]
  -- CA:45501@RTC45501.1996872165
  | .ca45501 =>
    ["At any time within three years after any person is delinquent in the payment of any amount required to be paid under this part, or the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, the board, or its authorized representative, may issue a warrant for the enforcement of any lien and for the collection of any amount required to be paid to the state under this part. The warrant shall be directed to any sheriff or marshal and shall have the same effect as a writ of execution. The warrant shall be levied and sale made pursuant to it in the same manner and with the same effect as a levy of, and sale pursuant to, a writ of execution."]
  -- CA:46431@RTC46431.1996872167
  | .ca46431 =>
    ["At any time within three years after any person is delinquent in the payment of any amount herein required to be paid, or the last recording or filing of a notice of lien under Section 7171 of the Government Code, the board, or its authorized representative, may issue a warrant for the enforcement of any liens and for the collection of any amount required to be paid to the state under this part. The warrant shall be directed to any sheriff or marshal and shall have the same effect as a writ of execution. The warrant shall be levied and sale made pursuant to it in the same manner and with the same effect as a levy of, and sale pursuant to, a writ of execution."]
  -- CA:50125@RTC50125.1996872169
  | .ca50125 =>
    ["At any time within three years after any person is delinquent in the payment of any amount required to be paid under this part, or the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, the board, or its authorized representative, may issue a warrant for the enforcement of any lien and for the collection of any amount required to be paid to the state under this part. The warrant shall be directed to any sheriff or marshal and has the same effect as a writ of execution. The warrant shall be levied and sale made pursuant to it in the same manner and with the same effect as a levy of, and sale pursuant to, a writ of execution."]
  -- CA:55161@RTC55161.2022474102
  | .ca55161 =>
    ["At any time within three years after any person is delinquent in the payment of any amount herein required to be paid, or within 10 years after the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, the department, or its authorized representative, may issue a warrant for the enforcement of any liens and for the collection of any amount required to be paid to the state under this part. The warrant shall be directed to any sheriff or marshal, or the Department of the California Highway Patrol, and shall have the same effect as a writ of execution. The warrant shall be levied and sale made pursuant to it in the manner and with the same effect as a levy of, and sale pursuant to, a writ of execution."]
  -- CA:60451@RTC60451.1996872173
  | .ca60451 =>
    ["At any time within three years after any person is delinquent in the payment of any amount required by this part to be paid or within 10 years after the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, the board or its authorized representative may issue a warrant for the enforcement of any liens and for the collection of any amount required to be paid to the state under this part. The warrant shall be directed to any sheriff or marshal and shall have the same effect as a writ of execution. The warrant shall be levied and sale made pursuant to it in the same manner and with the same effect as a levy of and a sale pursuant to a writ of execution."]
  -- CA:6776@RTC6776.1998931446
  | .ca6776 =>
    ["At any time within three years after any person is delinquent in the payment of any amount herein required to be paid, or within 10 years after the last recording of an abstract under Section 6738 or the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, the board or its authorized representative may issue a warrant for the enforcement of any liens and for the collection of any amount required to be paid to the state under this part. The warrant shall be directed to any sheriff, marshal, or the Department of the California Highway Patrol and shall have the same effect as a writ of execution. The warrant shall be levied and sale made pursuant to it in the same manner and with the same effect as a levy of and a sale pursuant to a writ of execution and shall be levied within five working days following receipt of the warrant."]
  -- CA:7881@RTC7881.198060026
  | .ca7881 =>
    ["At any time within three years after any person is delinquent in the payment of any amount herein required to be paid or within 10 years after the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, the Controller or his authorized representative may issue a warrant for the enforcement of any liens and for the collection of any amount required to be paid to the state under this part."]
  -- CA:7882@RTC7882.1996872143
  | .ca7882 =>
    ["The warrant shall be directed to any sheriff or marshal and shall have the same force and effect as a writ of execution. The warrant shall be levied and sale made pursuant to it in the same manner and with the same force and effect as a levy of and sale pursuant to a writ of execution."]
  -- CA:9001@RTC9001.1996872145
  | .ca9001 =>
    ["At any time within three years after any person is delinquent in the payment of any amount herein required to be paid or within 10 years after the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, the board or its authorized representative may issue a warrant for the enforcement of any liens and for the collection of any amount required to be paid to the state under this part. The warrant shall be directed to any sheriff or marshal and shall have the same effect as a writ of execution. The warrant shall be levied and sale made pursuant to it in the same manner and with the same effect as a levy of and a sale pursuant to a writ of execution."]
  -- CA:11502@RTC11502.1996872148
  | .ca11502 =>
    ["The board may pay or advance to the sheriff or marshal, the same fees, commissions, and expenses for his or her services as are provided by law for similar services pursuant to a writ of execution. The board, and not the court, shall approve the fees for publication in a newspaper."]
  -- CA:19233@RTC19233.1998931449
  | .ca19233 =>
    ["The Franchise Tax Board shall pay or advance to the sheriff, marshal, or the Department of the California Highway Patrol the same fees, commissions, and expenses as are provided by law for similar services pursuant to a writ of execution. The Franchise Tax Board, and not the court, shall approve the fees for publication in a newspaper."]
  -- CA:30342@RTC30342.1996872154
  | .ca30342 =>
    ["The board shall pay the sheriff or marshal, upon the completion of his or her services pursuant to a warrant, the same fees, commissions, and expenses for his or her services as are provided by law for similar services pursuant to a writ of execution. The board, and not the court, shall approve the fees for publication in a newspaper."]
  -- CA:32366@RTC32366.1996872156
  | .ca32366 =>
    ["The board may pay or advance to the sheriff or marshal, the same fees, commissions, and expenses for his or her services as are provided by law for similar services pursuant to a writ of execution. The board, and not the court, shall approve the fees for publication in a newspaper."]
  -- CA:38542@RTC38542.1996872158
  | .ca38542 =>
    ["The board may pay or advance to the sheriff or marshal, the same fees, commissions, and expenses for his or her services as are provided by law for similar services pursuant to a writ of execution. The board, and not the court, shall approve the fees for publication in a newspaper."]
  -- CA:40162@RTC40162.1996872160
  | .ca40162 =>
    ["The board shall pay the sheriff or marshal, upon the completion of his or her services pursuant to a warrant, the same fees, commissions, and expenses for his or her services as are provided by law for similar services pursuant to a writ of execution. The board, and not the court, shall approve the fees for publication in a newspaper."]
  -- CA:41126@RTC41126.2021432123
  | .ca41126 =>
    ["The department shall pay the sheriff or marshal upon the completion of that person’s services pursuant to a warrant, the same fees, commissions, and expenses for that person’s services as are provided by law for similar services pursuant to a writ of execution. The department, and not the court, shall approve the fees for publication in a newspaper."]
  -- CA:43422@RTC43422.1996872164
  | .ca43422 =>
    ["The board may pay or advance to the sheriff or marshal, the same fees, commissions, and expenses for their services as are provided by law for similar services pursuant to a writ of execution. The board, and not the court, shall approve the fees for publication in a newspaper."]
  -- CA:45502@RTC45502.1996872166
  | .ca45502 =>
    ["The board may pay or advance to the sheriff or marshal, the same fees, commissions, or expenses for services as are provided by law for similar services pursuant to a writ of execution. The board, and not the court, shall approve the fees for publication in a newspaper."]
  -- CA:46432@RTC46432.1996872168
  | .ca46432 =>
    ["The board may pay or advance to the sheriff or marshal, the same fees, commissions, and expenses for their services as are provided by law for similar services pursuant to a writ of execution. The board, and not the court, shall approve the fees for publication in a newspaper."]
  -- CA:50126@RTC50126.1996872170
  | .ca50126 =>
    ["The board may pay or advance to the sheriff or marshal, the same fees, commissions, or expenses for services as are provided by law for similar services pursuant to a writ of execution. The board, and not the court, shall approve the fees for publication in a newspaper."]
  -- CA:55162@RTC55162.2022474103
  | .ca55162 =>
    ["The department may pay or advance to the sheriff, marshal, or Department of the California Highway Patrol the same fees, commissions, and expenses for their services as are provided by law for similar services pursuant to writ of execution. The department, and not the court, shall approve the fees for publication in a newspaper."]
  -- CA:60452@RTC60452.1996872174
  | .ca60452 =>
    ["The board may pay or advance to the sheriff or marshal, the same fees, commissions, and expenses for his or her services as are provided by law for similar services pursuant to a writ of execution. The board, and not the court, shall approve the fees for publication in a newspaper."]
  -- CA:6777@RTC6777.1998931447
  | .ca6777 =>
    ["The board may pay or advance to the sheriff, marshal, or the Department of the California Highway Patrol, the same fees, commissions, and expenses for services as are provided by law for similar services rendered pursuant to a writ of execution. The board, and not the court, shall approve the fees for publication in a newspaper."]
  -- CA:7883@RTC7883.1996872144
  | .ca7883 =>
    ["The Controller may pay or advance to the sheriff or marshal, the same fees, commissions, and expenses for his or her services as are provided by law for similar services pursuant to a writ of execution. The Controller, and not the court, shall approve the fees for publication in a newspaper."]
  -- CA:9002@RTC9002.1996872146
  | .ca9002 =>
    ["The board may pay or advance to the sheriff or marshal, the same fees, commissions, and expenses for his or her services as are provided by law for similar services pursuant to a writ of execution. The board, and not the court, shall approve the fees for publication in a newspaper."]
  -- CA:11503@RTC11503.198749818
  | .ca11503 =>
    ["The fees, commissions, and expenses are the obligation of the person required to pay any amount under this part and may be collected from him or her by virtue of the warrant or in any other manner provided in this part for the collection of the tax."]
  -- CA:19234@RTC19234.19933126
  | .ca19234 =>
    ["The fees, commissions, and expenses are an obligation of the taxpayer and may be collected from the taxpayer by virtue of the warrant or in any other manner provided in this part for the collection of a tax."]
  -- CA:30343@RTC30343.19591040
  | .ca30343 =>
    ["The fees, commissions, and expenses are the obligation of the person required to pay any amount under this part and may be collected from him by virtue of the warrant or in any other manner provided in this part for the collection of the tax."]
  -- CA:32367@RTC32367.1957809
  | .ca32367 =>
    ["The fees, commissions, and expenses are the obligation of the person required to pay any amount under this part and may be collected from him by virtue of the warrant or in any other manner provided in this part for the collection of the tax."]
  -- CA:38543@RTC38543.1976176
  | .ca38543 =>
    ["The fees, commissions, and expenses are the obligation of the person required to pay any amount under this part and may be collected from him by virtue of the warrant or in any other manner provided in this part for the collection of the tax."]
  -- CA:40163@RTC40163.1974991
  | .ca40163 =>
    ["The fees, commissions, and expenses are the obligation of the person required to pay any amount under this part and may be collected from him by virtue of the warrant or in any other manner provided in this part for the collection of the surcharge."]
  -- CA:41127@RTC41127.1976443
  | .ca41127 =>
    ["The fees, commissions, and expenses are the obligation of the person required to pay any amount under this part and may be collected from him by virtue of the warrant or in any other manner provided in this part for the collection of the surcharge."]
  -- CA:43423@RTC43423.19817563
  | .ca43423 =>
    ["The fees, commissions, and expenses are the obligation of the person required to pay any amount under this part and may be collected from him or her by virtue of the warrant or in any other manner provided in this part for the collection of the tax."]
  -- CA:45503@RTC45503.198713196
  | .ca45503 =>
    ["The fees, commissions, and expenses are the obligation of the person required to pay any amount under this part and may be collected from him or her by virtue of the warrant or in any other manner provided in this part for the collection of the fee."]
  -- CA:46433@RTC46433.19913006
  | .ca46433 =>
    ["The fees, commissions, and expenses are the obligation of the person required to pay any amount under this part and may be collected from him or her by virtue of the warrant or in any other manner provided in this part for the collection of the fee."]
  -- CA:50127@RTC50127.198914426
  | .ca50127 =>
    ["The fees, commissions, and expenses are the obligation of the person required to pay any amount under this part and may be collected from the person by the warrant or in any other manner provided in this part for the collection of the fee."]
  -- CA:55163@RTC55163.19924071
  | .ca55163 =>
    ["The fees, commissions, and expenses are the obligation of the person required to pay any amount under this part and may be collected from him or her by virtue of the warrant or in any other manner provided in this part for the collection of the fee."]
  -- CA:60453@RTC60453.199491217
  | .ca60453 =>
    ["The fees, commissions, and expenses are the obligation of the person required to pay any amount under this part and may be collected from him or her by virtue of the warrant or in any other manner provided in this part for the collection of the tax."]
  -- CA:6778@RTC6778.194136
  | .ca6778 =>
    ["The fees, commissions, and expenses are the obligation of the person required to pay any amount under this part and may be collected from him by virtue of the warrant or in any other manner provided in this part for the collection of the tax."]
  -- CA:7884@RTC7884.1959508
  | .ca7884 =>
    ["The fees, commissions, and expenses are the obligation of the person required to pay any amount under this part and may be collected from him by virtue of the warrant or in any other manner provided in this part for the collection of the tax."]
  -- CA:9003@RTC9003.19551782
  | .ca9003 =>
    ["The fees, commissions, and expenses are the obligation of the person required to pay any amount under this part and may be collected from him by virtue of the warrant or in any other manner provided in this part for the collection of the tax."]
end TaxLaw.StateProcedureCalamityReliefLaw
