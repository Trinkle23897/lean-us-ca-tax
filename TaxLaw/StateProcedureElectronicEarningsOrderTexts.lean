import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.StateProcedureElectronicEarningsOrderLaw
open Lean

inductive Code where
  | ca30354x6
  | ca38578
  | ca40169
  | ca41127x9
  | ca43450
  | ca45611
  | ca46467
  | ca50138x9
  | ca55212
  | ca60496
  | ca9036
  | ca19264
  | ca32387x1
  | ca30185x5
  | ca32253x5
  | ca38405x5
  | ca40065x5
  | ca41054x5
  | ca46153x5
  | ca50111x5
  | ca55041x5
  | ca60208x5
  | ca7656x5
  | ca8754x5
  | ca43154x5
  | ca45152x5
  | ca30191
  | ca32261
  | ca40068
  | ca43171
  | ca45161
  | ca46161
  | ca50112x8
  | ca55051
  | ca60251
  | ca7659x91
  | ca8761
  | ca41061
  | ca32263
  | ca40069x5
  | ca41063
  | ca45163
  | ca50112x10
  | ca55053
  | ca43173
  | ca46163
  | ca8763
  | ca30193
  | ca60253
  | ca7659x93
  | ca40176
  | ca41132
  | ca43506
  | ca45855x5
  | ca46606
  | ca50155x5
  | ca60609x5
  | ca8257
  | ca9255x2
  | ca32455x5
  | ca38707
  | ca11656
  | ca30455x5
  | ca55305
  | ca30456
  | ca32456
  | ca43504
  | ca45854
  | ca46605
  | ca55304
  | ca60610
  | ca8256
  | ca9257
  | ca50155
  | ca30265
  | ca38434
  | ca38447
  | ca40097
  | ca41091
  | ca8855
  | ca30244
  | ca60340
  | ca8829
  | ca38425
  | ca40085
  | ca41084
  | ca30225
  | ca46255
  | ca8805
  | ca60304
  | ca7663
  | ca30354
  | ca32389
  | ca43448
  | ca60493
  | ca9033
  | ca11253
  | ca38504
  | ca40167
  | ca41127x6
  | ca45609
  | ca46464
  | ca50138x6
  | ca55209
  | ca32472x1
  | ca40212x5
  | ca43523x5
  | ca45868x5
  | ca60632x1
  | ca9272x1
  | ca46623x5
  | ca50156x17
  | ca55333x5
  | ca11254
  | ca38505
  | ca30459x2A
  | ca41172x5
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .ca30354x6 => "30354.6"
  | .ca38578 => "38578"
  | .ca40169 => "40169"
  | .ca41127x9 => "41127.9"
  | .ca43450 => "43450"
  | .ca45611 => "45611"
  | .ca46467 => "46467"
  | .ca50138x9 => "50138.9"
  | .ca55212 => "55212"
  | .ca60496 => "60496"
  | .ca9036 => "9036"
  | .ca19264 => "19264"
  | .ca32387x1 => "32387.1"
  | .ca30185x5 => "30185.5"
  | .ca32253x5 => "32253.5"
  | .ca38405x5 => "38405.5"
  | .ca40065x5 => "40065.5"
  | .ca41054x5 => "41054.5"
  | .ca46153x5 => "46153.5"
  | .ca50111x5 => "50111.5"
  | .ca55041x5 => "55041.5"
  | .ca60208x5 => "60208.5"
  | .ca7656x5 => "7656.5"
  | .ca8754x5 => "8754.5"
  | .ca43154x5 => "43154.5"
  | .ca45152x5 => "45152.5"
  | .ca30191 => "30191"
  | .ca32261 => "32261"
  | .ca40068 => "40068"
  | .ca43171 => "43171"
  | .ca45161 => "45161"
  | .ca46161 => "46161"
  | .ca50112x8 => "50112.8"
  | .ca55051 => "55051"
  | .ca60251 => "60251"
  | .ca7659x91 => "7659.91"
  | .ca8761 => "8761"
  | .ca41061 => "41061"
  | .ca32263 => "32263"
  | .ca40069x5 => "40069.5"
  | .ca41063 => "41063"
  | .ca45163 => "45163"
  | .ca50112x10 => "50112.10"
  | .ca55053 => "55053"
  | .ca43173 => "43173"
  | .ca46163 => "46163"
  | .ca8763 => "8763"
  | .ca30193 => "30193"
  | .ca60253 => "60253"
  | .ca7659x93 => "7659.93"
  | .ca40176 => "40176"
  | .ca41132 => "41132"
  | .ca43506 => "43506"
  | .ca45855x5 => "45855.5"
  | .ca46606 => "46606"
  | .ca50155x5 => "50155.5"
  | .ca60609x5 => "60609.5"
  | .ca8257 => "8257"
  | .ca9255x2 => "9255.2"
  | .ca32455x5 => "32455.5"
  | .ca38707 => "38707"
  | .ca11656 => "11656"
  | .ca30455x5 => "30455.5"
  | .ca55305 => "55305"
  | .ca30456 => "30456"
  | .ca32456 => "32456"
  | .ca43504 => "43504"
  | .ca45854 => "45854"
  | .ca46605 => "46605"
  | .ca55304 => "55304"
  | .ca60610 => "60610"
  | .ca8256 => "8256"
  | .ca9257 => "9257"
  | .ca50155 => "50155"
  | .ca30265 => "30265"
  | .ca38434 => "38434"
  | .ca38447 => "38447"
  | .ca40097 => "40097"
  | .ca41091 => "41091"
  | .ca8855 => "8855"
  | .ca30244 => "30244"
  | .ca60340 => "60340"
  | .ca8829 => "8829"
  | .ca38425 => "38425"
  | .ca40085 => "40085"
  | .ca41084 => "41084"
  | .ca30225 => "30225"
  | .ca46255 => "46255"
  | .ca8805 => "8805"
  | .ca60304 => "60304"
  | .ca7663 => "7663"
  | .ca30354 => "30354"
  | .ca32389 => "32389"
  | .ca43448 => "43448"
  | .ca60493 => "60493"
  | .ca9033 => "9033"
  | .ca11253 => "11253"
  | .ca38504 => "38504"
  | .ca40167 => "40167"
  | .ca41127x6 => "41127.6"
  | .ca45609 => "45609"
  | .ca46464 => "46464"
  | .ca50138x6 => "50138.6"
  | .ca55209 => "55209"
  | .ca32472x1 => "32472.1"
  | .ca40212x5 => "40212.5"
  | .ca43523x5 => "43523.5"
  | .ca45868x5 => "45868.5"
  | .ca60632x1 => "60632.1"
  | .ca9272x1 => "9272.1"
  | .ca46623x5 => "46623.5"
  | .ca50156x17 => "50156.17"
  | .ca55333x5 => "55333.5"
  | .ca11254 => "11254"
  | .ca38505 => "38505"
  | .ca30459x2A => "30459.2A"
  | .ca41172x5 => "41172.5"

def Code.words : Code → List String
  -- CA:30354.6@RTC30354.6.20235116
  | .ca30354x6 =>
    ["(a) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, and 706.105 of the Code of Civil Procedure, the California Department of Tax and Fee Administration may serve earnings withholding orders for taxes and any other notice or document required to be served or provided in connection with an earnings withholding order for taxes according to Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure to government and private employers by electronic transmission or other electronic technology.",
    "(b) Upon consent of the employer, the California Department of Tax and Fee Administration may provide service by electronic transmission or other electronic technology under this section.",
    "(c) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, 706.125, and 706.126 of the Code of Civil Procedure, the California Department of Tax and Fee Administration may receive the employer’s return, as described in Section 706.126 of the Code of Civil Procedure, by electronic transmission or other electronic technology.",
    "(d) This section shall apply in the same manner and with the same force and effect and to the full extent as if this section had been incorporated in full into Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure.",
    "(e) This section shall apply to notices served or provided on or after the effective date of the act adding this section."]
  -- CA:38578@RTC38578.202351116
  | .ca38578 =>
    ["(a) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, and 706.105 of the Code of Civil Procedure, the California Department of Tax and Fee Administration may serve earnings withholding orders for taxes and any other notice or document required to be served or provided in connection with an earnings withholding order for taxes according to Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure to government and private employers by electronic transmission or other electronic technology.",
    "(b) Upon consent of the employer, the California Department of Tax and Fee Administration may provide service by electronic transmission or other electronic technology under this section.",
    "(c) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, 706.125, and 706.126 of the Code of Civil Procedure, the California Department of Tax and Fee Administration may receive the employer’s return, as described in Section 706.126 of the Code of Civil Procedure, by electronic transmission or other electronic technology.",
    "(d) This section shall apply in the same manner and with the same force and effect and to the full extent as if this section had been incorporated in full into Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure.",
    "(e) This section shall apply to notices served or provided on or after the effective date of the act adding this section."]
  -- CA:40169@RTC40169.202351117
  | .ca40169 =>
    ["(a) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, and 706.105 of the Code of Civil Procedure, the California Department of Tax and Fee Administration may serve earnings withholding orders for taxes and any other notice or document required to be served or provided in connection with an earnings withholding order for taxes according to Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure to government and private employers by electronic transmission or other electronic technology.",
    "(b) Upon consent of the employer, the California Department of Tax and Fee Administration may provide service by electronic transmission or other electronic technology under this section.",
    "(c) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, 706.125, and 706.126 of the Code of Civil Procedure, the California Department of Tax and Fee Administration may receive the employer’s return, as described in Section 706.126 of the Code of Civil Procedure, by electronic transmission or other electronic technology.",
    "(d) This section shall apply in the same manner and with the same force and effect and to the full extent as if this section had been incorporated in full into Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure.",
    "(e) This section shall apply to notices served or provided on or after the effective date of the act adding this section."]
  -- CA:41127.9@RTC41127.9.202351123
  | .ca41127x9 =>
    ["(a) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, and 706.105 of the Code of Civil Procedure, the California Department of Tax and Fee Administration may serve earnings withholding orders for taxes and any other notice or document required to be served or provided in connection with an earnings withholding order for taxes according to Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure to government and private employers by electronic transmission or other electronic technology.",
    "(b) Upon consent of the employer, the California Department of Tax and Fee Administration may provide service by electronic transmission or other electronic technology under this section.",
    "(c) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, 706.125, and 706.126 of the Code of Civil Procedure, the California Department of Tax and Fee Administration may receive the employer’s return, as described in Section 706.126 of the Code of Civil Procedure, by electronic transmission or other electronic technology.",
    "(d) This section shall apply in the same manner and with the same force and effect and to the full extent as if this section had been incorporated in full into Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure.",
    "(e) This section shall apply to notices served or provided on or after the effective date of the act adding this section."]
  -- CA:43450@RTC43450.202351127
  | .ca43450 =>
    ["(a) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, and 706.105 of the Code of Civil Procedure, the California Department of Tax and Fee Administration may serve earnings withholding orders for taxes and any other notice or document required to be served or provided in connection with an earnings withholding order for taxes according to Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure to government and private employers by electronic transmission or other electronic technology.",
    "(b) Upon consent of the employer, the California Department of Tax and Fee Administration may provide service by electronic transmission or other electronic technology under this section.",
    "(c) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, 706.125, and 706.126 of the Code of Civil Procedure, the California Department of Tax and Fee Administration may receive the employer’s return, as described in Section 706.126 of the Code of Civil Procedure, by electronic transmission or other electronic technology.",
    "(d) This section shall apply in the same manner and with the same force and effect and to the full extent as if this section had been incorporated in full into Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure.",
    "(e) This section shall apply to notices served or provided on or after the effective date of the act adding this section."]
  -- CA:45611@RTC45611.202351129
  | .ca45611 =>
    ["(a) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, and 706.105 of the Code of Civil Procedure, the California Department of Tax and Fee Administration may serve earnings withholding orders for taxes and any other notice or document required to be served or provided in connection with an earnings withholding order for taxes according to Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure to government and private employers by electronic transmission or other electronic technology.",
    "(b) Upon consent of the employer, the California Department of Tax and Fee Administration may provide service by electronic transmission or other electronic technology under this section.",
    "(c) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, 706.125, and 706.126 of the Code of Civil Procedure, the California Department of Tax and Fee Administration may receive the employer’s return, as described in Section 706.126 of the Code of Civil Procedure, by electronic transmission or other electronic technology.",
    "(d) This section shall apply in the same manner and with the same force and effect and to the full extent as if this section had been incorporated in full into Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure.",
    "(e) This section shall apply to notices served or provided on or after the effective date of the act adding this section."]
  -- CA:46467@RTC46467.202351131
  | .ca46467 =>
    ["(a) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, and 706.105 of the Code of Civil Procedure, the California Department of Tax and Fee Administration may serve earnings withholding orders for taxes and any other notice or document required to be served or provided in connection with an earnings withholding order for taxes according to Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure to government and private employers by electronic transmission or other electronic technology.",
    "(b) Upon consent of the employer, the California Department of Tax and Fee Administration may provide service by electronic transmission or other electronic technology under this section.",
    "(c) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, 706.125, and 706.126 of the Code of Civil Procedure, the California Department of Tax and Fee Administration may receive the employer’s return, as described in Section 706.126 of the Code of Civil Procedure, by electronic transmission or other electronic technology.",
    "(d) This section shall apply in the same manner and with the same force and effect and to the full extent as if this section had been incorporated in full into Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure.",
    "(e) This section shall apply to notices served or provided on or after the effective date of the act adding this section."]
  -- CA:50138.9@RTC50138.9.202351133
  | .ca50138x9 =>
    ["(a) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, and 706.105 of the Code of Civil Procedure, the California Department of Tax and Fee Administration may serve earnings withholding orders for taxes and any other notice or document required to be served or provided in connection with an earnings withholding order for taxes according to Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure to government and private employers by electronic transmission or other electronic technology.",
    "(b) Upon consent of the employer, the California Department of Tax and Fee Administration may provide service by electronic transmission or other electronic technology under this section.",
    "(c) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, 706.125, and 706.126 of the Code of Civil Procedure, the California Department of Tax and Fee Administration may receive the employer’s return, as described in Section 706.126 of the Code of Civil Procedure, by electronic transmission or other electronic technology.",
    "(d) This section shall apply in the same manner and with the same force and effect and to the full extent as if this section had been incorporated in full into Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure.",
    "(e) This section shall apply to notices served or provided on or after the effective date of the act adding this section."]
  -- CA:55212@RTC55212.202351136
  | .ca55212 =>
    ["(a) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, and 706.105 of the Code of Civil Procedure, the California Department of Tax and Fee Administration may serve earnings withholding orders for taxes and any other notice or document required to be served or provided in connection with an earnings withholding order for taxes according to Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure to government and private employers by electronic transmission or other electronic technology.",
    "(b) Upon consent of the employer, the California Department of Tax and Fee Administration may provide service by electronic transmission or other electronic technology under this section.",
    "(c) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, 706.125, and 706.126 of the Code of Civil Procedure, the California Department of Tax and Fee Administration may receive the employer’s return, as described in Section 706.126 of the Code of Civil Procedure, by electronic transmission or other electronic technology.",
    "(d) This section shall apply in the same manner and with the same force and effect and to the full extent as if this section had been incorporated in full into Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure.",
    "(e) This section shall apply to notices served or provided on or after the effective date of the act adding this section."]
  -- CA:60496@RTC60496.202351139
  | .ca60496 =>
    ["(a) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, and 706.105 of the Code of Civil Procedure, the California Department of Tax and Fee Administration may serve earnings withholding orders for taxes and any other notice or document required to be served or provided in connection with an earnings withholding order for taxes according to Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure to government and private employers by electronic transmission or other electronic technology.",
    "(b) Upon consent of the employer, the California Department of Tax and Fee Administration may provide service by electronic transmission or other electronic technology under this section.",
    "(c) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, 706.125, and 706.126 of the Code of Civil Procedure, the California Department of Tax and Fee Administration may receive the employer’s return, as described in Section 706.126 of the Code of Civil Procedure, by electronic transmission or other electronic technology.",
    "(d) This section shall apply in the same manner and with the same force and effect and to the full extent as if this section had been incorporated in full into Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure.",
    "(e) This section shall apply to notices served or provided on or after the effective date of the act adding this section."]
  -- CA:9036@RTC9036.20235114
  | .ca9036 =>
    ["(a) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, and 706.105 of the Code of Civil Procedure, the California Department of Tax and Fee Administration may serve earnings withholding orders for taxes and any other notice or document required to be served or provided in connection with an earnings withholding order for taxes according to Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure to government and private employers by electronic transmission or other electronic technology.",
    "(b) Upon consent of the employer, the California Department of Tax and Fee Administration may provide service by electronic transmission or other electronic technology under this section.",
    "(c) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, 706.125, and 706.126 of the Code of Civil Procedure, the California Department of Tax and Fee Administration may receive the employer’s return, as described in Section 706.126 of the Code of Civil Procedure, by electronic transmission or other electronic technology.",
    "(d) This section shall apply in the same manner and with the same force and effect and to the full extent as if this section had been incorporated in full into Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure.",
    "(e) This section shall apply to notices served or provided on or after the effective date of the act adding this section."]
  -- CA:19264@RTC19264.20202973
  | .ca19264 =>
    ["(a) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, and 706.105 of the Code of Civil Procedure, the Franchise Tax Board may serve earnings withholding orders for taxes and any other notice or document required to be served or provided in connection with an earnings withholding order for taxes pursuant to Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure to government and private employers by electronic transmission or other electronic technology.",
    "(b) Upon consent of the employer, the Franchise Tax Board may provide service by electronic transmission or other electronic technology under this section.",
    "(c) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, 706.125, and 706.126 of the Code of Civil Procedure, the Franchise Tax Board may receive the “employer’s return,” as described in Section 706.126 of the Code of Civil Procedure, by electronic transmission or other electronic technology.",
    "(d) This section shall apply in the same manner and with the same force and effect and to the full extent as if this section had been incorporated in full into Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure.",
    "(e) This section shall apply to notices served or provided on or after the effective date of the act adding this section."]
  -- CA:32387.1@RTC32387.1.20235118
  | .ca32387x1 =>
    ["(a) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, and 706.105 of the Code of Civil Procedure, the board may serve earnings withholding orders for taxes and any other notice or document required to be served or provided in connection with an earnings withholding order for taxes according to Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure to government and private employers by electronic transmission or other electronic technology.",
    "(b) Upon consent of the employer, the board may provide service by electronic transmission or other electronic technology under this section.",
    "(c) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, 706.125, and 706.126 of the Code of Civil Procedure, the board may receive the employer’s return, as described in Section 706.126 of the Code of Civil Procedure, by electronic transmission or other electronic technology.",
    "(d) This section shall apply in the same manner and with the same force and effect and to the full extent as if this section had been incorporated in full into Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure.",
    "(e) This section shall apply to notices served or provided on or after the effective date of the act adding this section."]
  -- CA:30185.5@RTC30185.5.202247429
  | .ca30185x5 =>
    ["(a) Subject to subdivision (c), if the Governor issues a state of emergency proclamation, the department may extend the time, for a period not to exceed three months, for making any report or return or paying any tax required under this part for any person in an area identified in the state of emergency proclamation.",
    "(b) If the department makes an extension pursuant to subdivision (a), any person in an area identified in a state of emergency proclamation shall not be required to file a request for the extension.",
    "(c) The department may make the extension in subdivision (a) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less."]
  -- CA:32253.5@RTC32253.5.20222991
  | .ca32253x5 =>
    ["(a) Subject to subdivision (c), if the Governor issues a state of emergency proclamation, the board may extend the time, for a period not to exceed three months, for making any report or return or paying any tax required under this part for any person in an area identified in the state of emergency proclamation.",
    "(b) If the board makes an extension pursuant to subdivision (a), any person in an area identified in a state of emergency proclamation shall not be required to file a request for the extension.",
    "(c) The board may make the extension in subdivision (a) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less."]
  -- CA:38405.5@RTC38405.5.202247444
  | .ca38405x5 =>
    ["(a) Subject to subdivision (c), if the Governor issues a state of emergency proclamation, the department may extend the time, for a period not to exceed three months, for making any report or return or paying any tax required under this part for any person in an area identified in the state of emergency proclamation.",
    "(b) If the department makes an extension pursuant to subdivision (a), any person in an area identified in a state of emergency proclamation shall not be required to file a request for the extension.",
    "(c) The department may make the extension in subdivision (a) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less."]
  -- CA:40065.5@RTC40065.5.202247450
  | .ca40065x5 =>
    ["(a) Subject to subdivision (c), if the Governor issues a state of emergency proclamation, the department may extend the time, for a period not to exceed three months, for making any report or return or paying any tax required under this part for any person in an area identified in the state of emergency proclamation.",
    "(b) If the department makes an extension pursuant to subdivision (a), any person in an area identified in a state of emergency proclamation shall not be required to file a request for the extension.",
    "(c) The department may make the extension in subdivision (a) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less."]
  -- CA:41054.5@RTC41054.5.202247457
  | .ca41054x5 =>
    ["(a) Subject to subdivision (c), if the Governor issues a state of emergency proclamation, the department may extend the time, for a period not to exceed three months, for making any report or return or paying any surcharge required under this part for any person in an area identified in the state of emergency proclamation.",
    "(b) If the department makes an extension pursuant to subdivision (a), any person in an area identified in a state of emergency proclamation shall not be required to file a request for the extension.",
    "(c) The department may make the extension in subdivision (a) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less."]
  -- CA:46153.5@RTC46153.5.202247481
  | .ca46153x5 =>
    ["(a) Subject to subdivision (c), if the Governor issues a state of emergency proclamation, the department may extend the time, for a period not to exceed three months, for making any report or return or paying any fee required under this part for any person in an area identified in the state of emergency proclamation.",
    "(b) If the department makes an extension pursuant to subdivision (a), any person in an area identified in a state of emergency proclamation shall not be required to file a request for the extension.",
    "(c) The department may make the extension in subdivision (a) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less."]
  -- CA:50111.5@RTC50111.5.202247490
  | .ca50111x5 =>
    ["(a) Subject to subdivision (c), if the Governor issues a state of emergency proclamation, the department may extend the time, for a period not to exceed three months, for making any report or return or paying any fee required under this part for any person in an area identified in the state of emergency proclamation.",
    "(b) If the department makes an extension pursuant to subdivision (a), any person in an area identified in a state of emergency proclamation shall not be required to file a request for the extension.",
    "(c) The department may make the extension in subdivision (a) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less."]
  -- CA:55041.5@RTC55041.5.202247499
  | .ca55041x5 =>
    ["(a) Subject to subdivision (c), if the Governor issues a state of emergency proclamation, the department may extend the time, for a period not to exceed three months, for making any report or return or paying any tax required under this part for any person in an area identified in the state of emergency proclamation.",
    "(b) If the department makes an extension pursuant to subdivision (a), any person in an area identified in a state of emergency proclamation shall not be required to file a request for the extension.",
    "(c) The department may make the extension in subdivision (a) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less."]
  -- CA:60208.5@RTC60208.5.2022474110
  | .ca60208x5 =>
    ["(a) Subject to subdivision (c), if the Governor issues a state of emergency proclamation, the department may extend the time, for a period not to exceed three months, for making any report or return or paying any tax required under this part for any person in an area identified in the state of emergency proclamation.",
    "(b) If the department makes an extension pursuant to subdivision (a), any person in an area identified in a state of emergency proclamation shall not be required to file a request for the extension.",
    "(c) The department may make the extension in subdivision (a) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less."]
  -- CA:7656.5@RTC7656.5.202247413
  | .ca7656x5 =>
    ["(a) Subject to subdivision (c), if the Governor issues a state of emergency proclamation, the department may extend the time, for a period not to exceed three months, for making any report or return or paying any tax required under this part for any person in an area identified in the state of emergency proclamation.",
    "(b) If the department makes an extension pursuant to subdivision (a), any person in an area identified in a state of emergency proclamation shall not be required to file a request for the extension.",
    "(c) The department may make the extension in subdivision (a) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less."]
  -- CA:8754.5@RTC8754.5.202247418
  | .ca8754x5 =>
    ["(a) Subject to subdivision (c), if the Governor issues a state of emergency proclamation, the department may extend the time, for a period not to exceed three months, for making any report or return or paying any tax required under this part for any person in an area identified in the state of emergency proclamation.",
    "(b) If the department makes an extension pursuant to subdivision (a), any person in an area identified in a state of emergency proclamation shall not be required to file a request for the extension.",
    "(c) The department may make the extension in subdivision (a) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less."]
  -- CA:43154.5@RTC43154.5.202247467
  | .ca43154x5 =>
    ["(a) Subject to subdivision (c), if the Governor issues a state of emergency proclamation, the California Department of Tax and Fee Administration may extend the time, for a period not to exceed three months, for making any report or return or paying any tax required under this part for any person in an area identified in the state of emergency proclamation.",
    "(b) If the California Department of Tax and Fee Administration makes an extension pursuant to subdivision (a), any person in an area identified in a state of emergency proclamation shall not be required to file a request for the extension.",
    "(c) The California Department of Tax and Fee Administration may make the extension in subdivision (a) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less."]
  -- CA:45152.5@RTC45152.5.202247474
  | .ca45152x5 =>
    ["(a) Subject to subdivision (c), the Governor issues a state of emergency proclamation, the department may extend the time, for a period not to exceed three months, for making any report or return or paying any fee required under this part for any person in an area identified in the state of emergency proclamation.",
    "(b) If the department makes an extension pursuant to subdivision (a), any person in an area identified in a state of emergency proclamation shall not be required to file a request for the extension.",
    "(c) The department may make the extension in subdivision (a) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less."]
  -- CA:30191@RTC30191.200092316
  | .ca30191 =>
    ["If the board finds that a person’s failure to make payment by an appropriate electronic funds transfer in accordance with board procedures is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and in the absence of willful neglect, that person shall be relieved of the penalty provided in subdivision (e) of Section 30190. Any person seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which he or she bases his or her claim for relief."]
  -- CA:32261@RTC32261.200092325
  | .ca32261 =>
    ["If the board finds that a person’s failure to make payment by an appropriate electronic funds transfer in accordance with board procedures is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and in the absence of willful neglect, that person shall be relieved of the penalty provided in subdivision (e) of Section 32260. Any person seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which he or she bases his or her claim for relief."]
  -- CA:40068@RTC40068.200092329
  | .ca40068 =>
    ["If the board finds that a person’s failure to make payment by an appropriate electronic funds transfer in accordance with board procedures is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and in the absence of willful neglect, that person shall be relieved of the penalty provided in subdivision (e) of Section 40067. Any person seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which he or she bases his or her claim for relief."]
  -- CA:43171@RTC43171.200092345
  | .ca43171 =>
    ["If the board finds that a person’s failure to make payment by an appropriate electronic funds transfer in accordance with board procedures is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and in the absence of willful neglect, that person shall be relieved of the penalty provided in subdivision (e) of Section 43170. Any person seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which he or she bases his or her claim for relief."]
  -- CA:45161@RTC45161.200092352
  | .ca45161 =>
    ["If the board finds that a person’s failure to make payment by an appropriate electronic funds transfer in accordance with board procedures is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and in the absence of willful neglect, that person shall be relieved of the penalty provided in subdivision (e) of Section 45160. Any person seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which he or she bases his or her claim for relief."]
  -- CA:46161@RTC46161.200092358
  | .ca46161 =>
    ["If the board finds that a person’s failure to make payment by an appropriate electronic funds transfer in accordance with board procedures is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and in the absence of willful neglect, that person shall be relieved of the penalty provided in subdivision (e) of Section 46160. Any person seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which he or she bases his or her claim for relief."]
  -- CA:50112.8@RTC50112.8.200092365
  | .ca50112x8 =>
    ["If the board finds that a person’s failure to make payment by an appropriate electronic funds transfer in accordance with board procedures is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and in the absence of willful neglect, that person shall be relieved of the penalty provided in subdivision (e) of Section 50112.7. Any person seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which he or she bases his or her claim for relief."]
  -- CA:55051@RTC55051.200092371
  | .ca55051 =>
    ["If the board finds that a person’s failure to make payment by an appropriate electronic funds transfer in accordance with board procedures is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and in the absence of willful neglect, that person shall be relieved of the penalty provided in subdivision (e) of Section 55050. Any person seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which he or she bases his or her claim for relief."]
  -- CA:60251@RTC60251.200092376
  | .ca60251 =>
    ["If the board finds that a person’s failure to make payment by an appropriate electronic funds transfer in accordance with board procedures is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and in the absence of willful neglect, that person shall be relieved of the penalty provided in subdivision (e) of Section 60250. Any person seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which he or she bases his or her claim for relief."]
  -- CA:7659.91@RTC7659.91.200125113
  | .ca7659x91 =>
    ["If the board finds that a person’s failure to make payment by an appropriate electronic funds transfer in accordance with board procedures is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and in the absence of willful neglect, that person shall be relieved of the penalty provided in subdivision (e) of Section 7659.9. Any person seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which he or she bases his or her claim for relief."]
  -- CA:8761@RTC8761.200092311
  | .ca8761 =>
    ["If the board finds that a person’s failure to make payment by an appropriate electronic funds transfer in accordance with board procedures is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and in the absence of willful neglect, that person shall be relieved of the penalty provided in subdivision (e) of Section 8760. Any person seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which he or she bases his or her claim for relief."]
  -- CA:41061@RTC41061.202143275
  | .ca41061 =>
    ["If the department finds that a person’s failure to make payment by an appropriate electronic funds transfer in accordance with department procedures is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and in the absence of willful neglect, that person shall be relieved of the penalty provided in subdivision (e) of Section 41060. Any person seeking to be relieved of the penalty shall file with the department a statement under penalty of perjury setting forth the facts upon which that person bases the claim for relief."]
  -- CA:32263@RTC32263.200245915
  | .ca32263 =>
    ["(a) Any return, declaration, statement, or other document required to be made under this part that is filed using electronic media shall be filed and authenticated pursuant to any method or form the board may prescribe.",
    "(b) Notwithstanding any other law, any return, declaration, statement, or other document otherwise required to be signed that is filed by the taxpayer using electronic media in a form as required by the board shall be deemed to be a signed, valid original document, including upon reproduction to paper form by the board.",
    "(c) Electronic media includes, but is not limited to, computer modem, magnetic media, optical disk, facsimile machine, or telephone."]
  -- CA:40069.5@RTC40069.5.2015303500
  | .ca40069x5 =>
    ["(a) Any return, declaration, statement, or other document required to be made under this part that is filed using electronic media shall be filed and authenticated pursuant to any method or form the board may prescribe.",
    "(b) Notwithstanding any other law, any return, declaration, statement, or other document otherwise required to be signed that is filed by the taxpayer using electronic media in a form as required by the board shall be deemed to be a signed, valid original document, including upon reproduction to paper form by the board.",
    "(c) Electronic media includes, but is not limited to, computer modem, magnetic media, optical disk, facsimile machine, or telephone."]
  -- CA:41063@RTC41063.202143277
  | .ca41063 =>
    ["(a) Any return, declaration, statement, or other document required to be made under this part that is filed using electronic media shall be filed and authenticated pursuant to any method or form the department may prescribe.",
    "(b) Notwithstanding any other law, any return, declaration, statement, or other document otherwise required to be signed that is filed by the taxpayer using electronic media in a form as required by the department shall be deemed to be a signed, valid original document, including upon reproduction to paper form by the department.",
    "(c) Electronic media includes, but is not limited to, computer modem, magnetic media, optical disk, facsimile machine, or telephone."]
  -- CA:45163@RTC45163.200245929
  | .ca45163 =>
    ["(a) Any return, declaration, statement, or other document required to be made under this part that is filed using electronic media shall be filed and authenticated pursuant to any method or form the board may prescribe.",
    "(b) Notwithstanding any other law, any return, declaration, statement, or other document otherwise required to be signed that is filed by the taxpayer using electronic media in a form as required by the board shall be deemed to be a signed, valid original document, including upon reproduction to paper form by the board.",
    "(c) Electronic media includes, but is not limited to, computer modem, magnetic media, optical disk, facsimile machine, or telephone."]
  -- CA:50112.10@RTC50112.10.200245933
  | .ca50112x10 =>
    ["(a) Any return, declaration, statement, or other document required to be made under this part that is filed using electronic media shall be filed and authenticated pursuant to any method or form the board may prescribe.",
    "(b) Notwithstanding any other law, any return, declaration, statement, or other document otherwise required to be signed that is filed by the taxpayer using electronic media in a form as required by the board shall be deemed to be a signed, valid original document, including upon reproduction to paper form by the board.",
    "(c) Electronic media includes, but is not limited to, computer modem, magnetic media, optical disk, facsimile machine, or telephone."]
  -- CA:55053@RTC55053.200154352
  | .ca55053 =>
    ["(a) Any return, declaration, statement, or other document required to be made under this part that is filed using electronic media shall be filed and authenticated pursuant to any method or form the board may prescribe.",
    "(b) Notwithstanding any other law, any return, declaration, statement, or other document otherwise required to be signed that is filed by the taxpayer using electronic media in a form as required by the board shall be deemed to be a signed, valid original document, including upon reproduction to paper form by the board.",
    "(c) Electronic media includes, but is not limited to, computer modem, magnetic media, optical disk, facsimile machine, or telephone."]
  -- CA:43173@RTC43173.200245927
  | .ca43173 =>
    ["(a) Any return, declaration, statement, or other document required to be made under this part that is filed using electronic media shall be filed and authenticated pursuant to any method or form the board may prescribe.",
    "(b) Notwithstanding any other law, any return declaration, statement, or other document otherwise required to be signed that is filed by the taxpayer using electronic media in a form as required by the board shall be deemed to be a signed, valid original document, including upon reproduction to paper form by the board.",
    "(c) Electronic media includes, but is not limited to, computer modem, magnetic media, optical disk, facsimile machine, or telephone."]
  -- CA:46163@RTC46163.200245931
  | .ca46163 =>
    ["(a) Any return, declaration, statement, or other document required to be made under this part that is filed using electronic media shall be filed and authenticated pursuant to any method or form the board may prescribe.",
    "(b) Notwithstanding any other law, any return declaration, statement, or other document otherwise required to be signed that is filed by the taxpayer using electronic media in a form as required by the board shall be deemed to be a signed, valid original document, including upon reproduction to paper form by the board.",
    "(c) Electronic media includes, but is not limited to, computer modem, magnetic media, optical disk, facsimile machine, or telephone."]
  -- CA:8763@RTC8763.20024596
  | .ca8763 =>
    ["(a) Any return, declaration, statement, or other document required to be made under this part that is filed using electronic media shall be filed and authenticated pursuant to any method or form the board may prescribe.",
    "(b) Notwithstanding any other law, any return declaration, statement, or other document otherwise required to be signed that is filed by the taxpayer using electronic media in a form as required by the board shall be deemed to be a signed, valid original document, including upon reproduction to paper form by the board.",
    "(c) Electronic media includes, but is not limited to, computer modem, magnetic media, optical disk, facsimile machine, or telephone."]
  -- CA:30193@RTC30193.200245913
  | .ca30193 =>
    ["(a) Any return, report, declaration, statement, or other document required to be made under this part that is filed using electronic media shall be filed and authenticated pursuant to any method or form the board may prescribe.",
    "(b) Notwithstanding any other law, any return declaration, statement, or other document otherwise required to be signed that is filed by the taxpayer using electronic media in a form as required by the board shall be deemed to be a signed, valid original document, including upon reproduction to paper form by the board.",
    "(c) Electronic media includes, but is not limited to, computer modem, magnetic media, optical disk, facsimile machine, or telephone."]
  -- CA:60253@RTC60253.200142968
  | .ca60253 =>
    ["(a) Any return, report, declaration, statement, or other document required to be made under this part that is filed using electronic media shall be filed and authenticated pursuant to any method or form the board may prescribe.",
    "(b) Notwithstanding any other law, any return, declaration, statement, or other document otherwise required to be signed that is filed by the taxpayer using electronic media in a form as required by the board shall be deemed to be a signed, valid original document, including upon reproduction to paper form by the board.",
    "(c) Electronic media includes, but is not limited to, computer modem, magnetic media, optical disk, facsimile machine, or telephone.",
    "(d) Upon written approval of the board, a person may satisfy the requirements of subdivision (a) by executing and providing to the board a consent and authorization for the Internal Revenue Service to provide to the board under Section 6103 of the Internal Revenue Code, the return filed by the person under Section 48.4101-2 of Title 26 of the Code of Federal Regulations. The board, in its sole discretion, may rescind its approval and require a person to file reports as specified in subdivision (a)."]
  -- CA:7659.93@RTC7659.93.200142933
  | .ca7659x93 =>
    ["(a) Any return, report, declaration statement, or other document required to be made under this part that is filed using electronic media shall be filed and authenticated pursuant to any method or form the board may prescribe.",
    "(b) Notwithstanding any other law, any return, report, declaration, statement, or other document otherwise required to be signed that is filed by the taxpayer using electronic media in a form as required by the board shall be deemed to be a signed, valid original document, including upon reproduction to paper form by the board.",
    "(c) Electronic media includes, but is not limited to, computer modem, magnetic media, optical disk, facsimile machine, or telephone.",
    "(d) Upon written approval of the board, a person may satisfy the requirements of subdivision (a) by executing and providing to the board a consent and authorization for the Internal Revenue Service to provide to the board under Section 6103 of the Internal Revenue Code, the return filed by the person under Section 48.4101-2 of Title 26 of the Code of Federal Regulations. The board, in its sole discretion, may rescind its approval and require a person to file reports as specified in subdivision (a)."]
  -- CA:40176@RTC40176.2000105246
  | .ca40176 =>
    ["(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 4 (commencing with Section 40051), or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined not more than one thousand dollars ($1,000) or imprisoned no more than one year, or both, together with the costs of prosecution:",
    "(1) Discloses any information furnished to him or her for, or in connection with, the preparation of the return.",
    "(2) Uses that information for any purpose other than to prepare, or assist in preparing, the return.",
    "(b) Subdivision (a) shall not apply to disclosure of information if that disclosure is made pursuant to the person’s consent or pursuant to a subpoena, court order, or other compulsory legal process."]
  -- CA:41132@RTC41132.2000105254
  | .ca41132 =>
    ["(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 4 (commencing with Section 41050), or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined not more than one thousand dollars ($1,000) or imprisoned no more than one year, or both, together with the costs of prosecution:",
    "(1) Discloses any information furnished to him or her for, or in connection with, the preparation of the return.",
    "(2) Uses that information for any purpose other than to prepare, or assist in preparing, the return.",
    "(b) Subdivision (a) shall not apply to disclosure of information if that disclosure is made pursuant to the person’s consent or pursuant to a subpoena, court order, or other compulsory legal process."]
  -- CA:43506@RTC43506.2000105262
  | .ca43506 =>
    ["(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 3 (commencing with Section 43151), or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined not more than one thousand dollars ($1,000) or imprisoned no more than one year, or both, together with the costs of prosecution:",
    "(1) Discloses any information furnished to him or her for, or in connection with, the preparation of the return.",
    "(2) Uses that information for any purpose other than to prepare, or assist in preparing, the return.",
    "(b) Subdivision (a) shall not apply to disclosure of information if that disclosure is made pursuant to the person’s consent or pursuant to a subpoena, court order, or other compulsory legal process."]
  -- CA:45855.5@RTC45855.5.2000105270
  | .ca45855x5 =>
    ["(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 3 (commencing with Section 45151), or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined not more than one thousand dollars ($1,000) or imprisoned no more than one year, or both, together with the costs of prosecution:",
    "(1) Discloses any information furnished to him or her for, or in connection with, the preparation of the return.",
    "(2) Uses that information for any purpose other than to prepare, or assist in preparing, the return.",
    "(b) Subdivision (a) shall not apply to disclosure of information if that disclosure is made pursuant to the person’s consent or pursuant to a subpoena, court order, or other compulsory legal process."]
  -- CA:46606@RTC46606.2000105278
  | .ca46606 =>
    ["(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 3 (commencing with Section 46151), or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined not more than one thousand dollars ($1,000) or imprisoned no more than one year, or both, together with the costs of prosecution:",
    "(1) Discloses any information furnished to him or her for, or in connection with, the preparation of the return.",
    "(2) Uses that information for any purpose other than to prepare, or assist in preparing, the return.",
    "(b) Subdivision (a) shall not apply to disclosure of information if that disclosure is made pursuant to the person’s consent or pursuant to a subpoena, court order, or other compulsory legal process."]
  -- CA:50155.5@RTC50155.5.2000105286
  | .ca50155x5 =>
    ["(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 3 (commencing with Section 50109), or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined not more than one thousand dollars ($1,000) or imprisoned no more than one year, or both, together with the costs of prosecution:",
    "(1) Discloses any information furnished to him or her for, or in connection with, the preparation of the return.",
    "(2) Uses that information for any purpose other than to prepare, or assist in preparing, the return.",
    "(b) Subdivision (a) shall not apply to disclosure of information if that disclosure is made pursuant to the person’s consent or pursuant to a subpoena, court order, or other compulsory legal process."]
  -- CA:60609.5@RTC60609.5.20001052102
  | .ca60609x5 =>
    ["(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 6 (commencing with Section 60201), or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined not more than one thousand dollars ($1,000) or imprisoned no more than one year, or both, together with the costs of prosecution:",
    "(1) Discloses any information furnished to him or her for, or in connection with, the preparation of the return.",
    "(2) Uses that information for any purpose other than to prepare, or assist in preparing, the return.",
    "(b) Subdivision (a) shall not apply to disclosure of information if that disclosure is made pursuant to the person’s consent or pursuant to a subpoena, court order, or other compulsory legal process."]
  -- CA:8257@RTC8257.2000105210
  | .ca8257 =>
    ["(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 5 (commencing with Section 7651), or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined not more than one thousand dollars ($1,000) or imprisoned no more than one year, or both, together with the costs of prosecution:",
    "(1) Discloses any information furnished to him or her for, or in connection with, the preparation of the return.",
    "(2) Uses that information for any purpose other than to prepare, or assist in preparing, the return.",
    "(b) Subdivision (a) shall not apply to disclosure of information if that disclosure is made pursuant to the person’s consent or pursuant to a subpoena, court order, or other compulsory legal process."]
  -- CA:9255.2@RTC9255.2.2000105218
  | .ca9255x2 =>
    ["(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 4 (commencing with Section 8751), or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined not more than one thousand dollars ($1,000) or imprisoned no more than one year, or both, together with the costs of prosecution:",
    "(1) Discloses any information furnished to him or her for, or in connection with, the preparation of the return.",
    "(2) Uses that information for any purpose other than to prepare, or assist in preparing, the return.",
    "(b) Subdivision (a) shall not apply to disclosure of information if that disclosure is made pursuant to the person’s consent or pursuant to a subpoena, court order, or other compulsory legal process."]
  -- CA:32455.5@RTC32455.5.2000105236
  | .ca32455x5 =>
    ["(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 6 of this part, or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined not more than one thousand dollars ($1,000) or imprisoned no more than one year, or both, together with the costs of prosecution:",
    "(1) Discloses any information furnished to him or her for, or in connection with, the preparation of the return.",
    "(2) Uses that information for any purpose other than to prepare, or assist in preparing, the return.",
    "(b) Subdivision (a) shall not apply to disclosure of information if that disclosure is made pursuant to the person’s consent or pursuant to a subpoena, court order, or other compulsory legal process."]
  -- CA:38707@RTC38707.2000105239.3
  | .ca38707 =>
    ["(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 5 of this part, or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined not more than one thousand dollars ($1,000) or imprisoned no more than one year, or both, together with the costs of prosecution:",
    "(1) Discloses any information furnished to him or her for, or in connection with, the preparation of the return.",
    "(2) Uses that information for any purpose other than to prepare, or assist in preparing, the return.",
    "(b) Subdivision (a) shall not apply to disclosure of information if that disclosure is made pursuant to the person’s consent or pursuant to a subpoena, court order, or other compulsory legal process."]
  -- CA:11656@RTC11656.2000105221.5
  | .ca11656 =>
    ["(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 2 (commencing with Section 11251) of this part, or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined not more than one thousand dollars ($1,000) or imprisoned no more than one year, or both, together with the costs of prosecution:",
    "(1) Discloses any information furnished to him or her for, or in connection with, the preparation of the return.",
    "(2) Uses that information for any purpose other than to prepare, or assist in preparing, the return.",
    "(b) Subdivision (a) shall not apply to disclosure of information if that disclosure is made pursuant to the person’s consent or pursuant to a subpoena, court order, or other compulsory legal process."]
  -- CA:30455.5@RTC30455.5.2000105228
  | .ca30455x5 =>
    ["(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 4 (commencing with Section 30181) of this part, or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined not more than one thousand dollars ($1,000) or imprisoned no more than one year, or both, together with the costs of prosecution:",
    "(1) Discloses any information furnished to him or her for, or in connection with, the preparation of the return, or",
    "(2) Uses that information for any purpose other than to prepare, or assist in preparing, the return.",
    "(b) Subdivision (a) shall not apply to disclosure of information if that disclosure is made pursuant to the person’s consent or pursuant to a subpoena, court order, or other compulsory legal process."]
  -- CA:55305@RTC55305.2000105294
  | .ca55305 =>
    ["(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 3 (commencing with Section 55041), or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined not more than one thousand dollars ($1,000) or imprisoned no more than one year, or both, together with the costs of prosecution:",
    "(1) Discloses any information furnished to him or her for, or in connection with, the preparation of the return.",
    "(2) Uses that information for any purpose other than to prepare, or assist in preparing, the return.",
    "(b) Subdivision (a) shall not apply to disclosure of information if that disclosure is made pursuant to the person’s consent or pursuant to a subpoena, court order, or other compulsory legal process."]
  -- CA:30456@RTC30456.1974610
  | .ca30456 =>
    ["A certificate by the board or an employee of the board stating that a notice required by this part was given by mailing or personal service shall be prima facie evidence in any administrative or judicial proceeding of the fact and regularity of the mailing or personal service in accordance with any requirement of this part for the giving of a notice. Unless otherwise specifically required, any notice provided by this part to be mailed or served may be given either by mailing or by personal service in the manner provided for giving notice of a deficiency determination."]
  -- CA:32456@RTC32456.1974610
  | .ca32456 =>
    ["A certificate by the board or an employee of the board stating that a notice required by this part was given by mailing or personal service shall be prima facie evidence in any administrative or judicial proceeding of the fact and regularity of the mailing or personal service in accordance with any requirement of this part for the giving of a notice. Unless otherwise specifically required, any notice provided by this part to be mailed or served may be given either by mailing or by personal service in the manner provided for giving notice of a deficiency determination."]
  -- CA:43504@RTC43504.19817563
  | .ca43504 =>
    ["A certificate by the board or an employee of the board stating that a notice required by this part was given by mailing or personal service shall be prima facie evidence in any administrative or judicial proceeding of the fact and regularity of the mailing or personal service in accordance with any requirement of this part for the giving of a notice. Unless otherwise specifically required, any notice provided by this part to be mailed or served may be given either by mailing or by personal service in the manner provided for giving notice of a deficiency determination."]
  -- CA:45854@RTC45854.198713196
  | .ca45854 =>
    ["A certificate by the board or an employee of the board stating that a notice required by this part was given by mailing or personal service shall be prima facie evidence in any administrative or judicial proceeding of the fact and regularity of the mailing or personal service in accordance with any requirement of this part for the giving of a notice. Unless otherwise specifically required, any notice provided by this part to be mailed or served may be given either by mailing or by personal service in the manner provided for giving notice of a deficiency determination."]
  -- CA:46605@RTC46605.19913006
  | .ca46605 =>
    ["A certificate by the board or an employee of the board stating that a notice required by this part was given by mailing or personal service shall be prima facie evidence in any administrative or judicial proceeding of the fact and regularity of the mailing or personal service in accordance with any requirement of this part for the giving of a notice. Unless otherwise specifically required, any notice provided by this part to be mailed or served may be given either by mailing or by personal service in the manner provided for giving notice of a deficiency determination."]
  -- CA:55304@RTC55304.19924071
  | .ca55304 =>
    ["A certificate by the board or an employee of the board stating that a notice required by this part was given by mailing or personal service shall be prima facie evidence in any administrative or judicial proceeding of the fact and regularity of the mailing or personal service in accordance with any requirement of this part for the giving of a notice. Unless otherwise specifically required, any notice provided by this part to be mailed or served may be given either by mailing or by personal service in the manner provided for giving notice of a deficiency determination."]
  -- CA:60610@RTC60610.199491217
  | .ca60610 =>
    ["A certificate by the board or an employee of the board stating that a notice required by this part was given by mailing or personal service shall be prima facie evidence in any administrative or judicial proceeding of the fact and regularity of the mailing or personal service in accordance with any requirement of this part for the giving of a notice. Unless otherwise specifically required, any notice provided by this part to be mailed or served may be given either by mailing or by personal service in the manner provided for giving notice of a deficiency determination."]
  -- CA:8256@RTC8256.1974610
  | .ca8256 =>
    ["A certificate by the board or an employee of the board stating that a notice required by this part was given by mailing or personal service shall be prima facie evidence in any administrative or judicial proceeding of the fact and regularity of the mailing or personal service in accordance with any requirement of this part for the giving of a notice. Unless otherwise specifically required, any notice provided by this part to be mailed or served may be given either by mailing or by personal service in the manner provided for giving notice of a deficiency determination."]
  -- CA:9257@RTC9257.1974610
  | .ca9257 =>
    ["A certificate by the board or an employee of the board stating that a notice required by this part was given by mailing or personal service shall be prima facie evidence in any administrative or judicial proceeding of the fact and regularity of the mailing or personal service in accordance with any requirement of this part for the giving of a notice. Unless otherwise specifically required, any notice provided by this part to be mailed or served may be given either by mailing or by personal service in the manner provided for giving notice of a deficiency determination."]
  -- CA:50155@RTC50155.198914426
  | .ca50155 =>
    ["A certificate by the board or an employee of the board stating that a notice required by this part was given by mailing or personal service is prima facie evidence in any administrative or judicial proceeding of the fact and regularity of the mailing or personal service in accordance with any requirement of this part for the giving of a notice. Unless otherwise specifically required, any notice provided by this part to be mailed or served may be given either by mailing or by personal service in the manner provided for giving notice of a deficiency determination."]
  -- CA:30265@RTC30265.202449942
  | .ca30265 =>
    ["Any notice required by this article shall be served in the manner prescribed for service of notice of a deficiency determination."]
  -- CA:38434@RTC38434.202449960
  | .ca38434 =>
    ["Any notice required by this article shall be served in the manner prescribed for service of notice of a deficiency determination."]
  -- CA:38447@RTC38447.202449961
  | .ca38447 =>
    ["Any notice required by this article shall be served in the manner prescribed for service of notice of a deficiency determination."]
  -- CA:40097@RTC40097.202449970
  | .ca40097 =>
    ["Any notice required by this article shall be served in the manner prescribed for service of notice of a deficiency determination."]
  -- CA:41091@RTC41091.202449976
  | .ca41091 =>
    ["Any notice required by this article shall be served in the manner prescribed for service of notice of a deficiency determination."]
  -- CA:8855@RTC8855.202449929
  | .ca8855 =>
    ["Any notice required by this article shall be served in the manner prescribed for service of notice of a deficiency determination."]
  -- CA:30244@RTC30244.202449940
  | .ca30244 =>
    ["Any notice required by this article may be served in the manner prescribed for service of notice of a deficiency determination."]
  -- CA:60340@RTC60340.2024499123
  | .ca60340 =>
    ["Any notice required by this article may be served in the manner prescribed for service of notice of a deficiency determination."]
  -- CA:8829@RTC8829.202449927
  | .ca8829 =>
    ["Any notice required by this article may be served in the manner prescribed for service of notice of a deficiency determination."]
  -- CA:38425@RTC38425.202449959
  | .ca38425 =>
    ["Promptly after making its determination the department shall give to the person written notice of the estimate, determination, and penalty, the notice to be served in the manner prescribed for service of notice of a deficiency determination."]
  -- CA:40085@RTC40085.202449969
  | .ca40085 =>
    ["Promptly after making its determination the department shall give to the person written notice of the estimate, determination, and penalty, the notice to be served in the manner prescribed for service of notice of a deficiency determination."]
  -- CA:41084@RTC41084.202449975
  | .ca41084 =>
    ["Promptly after making its determination the department shall give to the person written notice of the estimate, determination, and penalty, the notice to be served in the manner prescribed for service of notice of a deficiency determination."]
  -- CA:30225@RTC30225.202449938
  | .ca30225 =>
    ["Promptly after making its determination the department shall give to the person written notice of its estimate and determination, and of the penalty, the notice to be served in the manner prescribed for service of notice of a deficiency determination."]
  -- CA:46255@RTC46255.2024499100
  | .ca46255 =>
    ["Promptly after making its determination, the department shall give to the person written notice of the estimate, determination, and penalty, the notice to be served in the manner prescribed for service of notice of a deficiency determination."]
  -- CA:8805@RTC8805.202449926
  | .ca8805 =>
    ["Promptly after making its determination the department shall give to the user written notice of its estimate and determination, the notice to be served in the manner prescribed for service of notice of a deficiency determination."]
  -- CA:60304@RTC60304.199491217
  | .ca60304 =>
    ["Promptly after making its determination, the board shall give to the delinquent person written notice of the estimate, including tax, interest, and penalty. The notice shall be given in the manner prescribed in Section 60311 for giving notice of a deficiency determination."]
  -- CA:7663@RTC7663.2000105312
  | .ca7663 =>
    ["Promptly after making its determination the board shall give to the delinquent supplier written notice of the estimate, tax, and penalty, the notice shall be given in the manner prescribed in Section 7671 for giving notice of a deficiency determination."]
  -- CA:30354@RTC30354.2000105225
  | .ca30354 =>
    ["(a) The board may, in its discretion, enter into a written installment payment agreement with a person for the payment of any taxes due, together with interest thereon and any applicable penalties, in installments over an agreed period. With mutual consent, the board and the taxpayer may alter or modify the agreement.",
    "(b) Upon failure of a person to fully comply with the terms of an installment payment agreement with the board, the board may terminate the agreement by mailing a notice of termination to the person. The notice shall include an explanation of the basis for the termination and inform the person of his or her right to request an administrative review of the termination. Fifteen days after the mailing of the notice, the installment payment agreement shall be void, and the total amount of the tax, interest, and penalties due shall be immediately payable.",
    "(c) The board shall establish procedures for an administrative review for persons requesting that review whose installment payment agreements are terminated under subdivision (b). The collection of taxes, interest, and penalties that are the subject of the terminated installment payment agreement may not be stayed during this administrative review process.",
    "(d) Subdivision (b) shall not apply to any case where the board finds collection of the tax to be in jeopardy.",
    "(e) Except in the case of fraud, if an installment payment agreement is entered into within 45 days from the date on which the board’s notice of determination or redetermination becomes final, and the person complies with the terms of the installment payment agreement, the board shall relieve the penalty imposed pursuant to Section 30264."]
  -- CA:32389@RTC32389.2000105233
  | .ca32389 =>
    ["(a) The board may, in its discretion, enter into a written installment payment agreement with a person for the payment of any taxes due, together with interest thereon and any applicable penalties, in installments over an agreed period. With mutual consent, the board and the taxpayer may alter or modify the agreement.",
    "(b) Upon failure of a person to fully comply with the terms of an installment payment agreement with the board, the board may terminate the agreement by mailing a notice of termination to the person. The notice shall include an explanation of the basis for the termination and inform the person of his or her right to request an administrative review of the termination. Fifteen days after the mailing of the notice, the installment payment agreement shall be void, and the total amount of the tax, interest, and penalties due shall be immediately payable.",
    "(c) The board shall establish procedures for an administrative review for persons requesting that review whose installment payment agreements are terminated under subdivision (b). The collection of taxes, interest, and penalties that are the subject of the terminated installment payment agreement may not be stayed during this administrative review process.",
    "(d) Subdivision (b) shall not apply to any case where the board finds collection of the tax to be in jeopardy.",
    "(e) Except in the case of fraud, if an installment payment agreement is entered into within 45 days from the date on which the board’s notice of determination or redetermination becomes final, and the person complies with the terms of the installment payment agreement, the board shall relieve the penalty imposed pursuant to Section 32305."]
  -- CA:43448@RTC43448.2000105259
  | .ca43448 =>
    ["(a) The board may, in its discretion, enter into a written installment payment agreement with a person for the payment of any taxes due, together with interest thereon and any applicable penalties, in installments over an agreed period. With mutual consent, the board and the taxpayer may alter or modify the agreement.",
    "(b) Upon failure of a person to fully comply with the terms of an installment payment agreement with the board, the board may terminate the agreement by mailing a notice of termination to the person. The notice shall include an explanation of the basis for the termination and inform the person of his or her right to request an administrative review of the termination. Fifteen days after the mailing of the notice, the installment payment agreement shall be void, and the total amount of the tax, interest, and penalties due shall be immediately payable.",
    "(c) The board shall establish procedures for an administrative review for persons requesting that review whose installment payment agreements are terminated under subdivision (b). The collection of taxes, interest, and penalties that are the subject of the terminated installment payment agreement may not be stayed during this administrative review process.",
    "(d) Subdivision (b) shall not apply to any case where the board finds collection of the tax to be in jeopardy.",
    "(e) Except in the case of fraud, if an installment payment agreement is entered into within 45 days from the date on which the board’s notice of determination or redetermination becomes final, and the person complies with the terms of the installment payment agreement, the board shall relieve the penalty imposed pursuant to Section 43306."]
  -- CA:60493@RTC60493.2000105299
  | .ca60493 =>
    ["(a) The board may, in its discretion, enter into a written installment payment agreement with a person for the payment of any taxes due, together with interest thereon and any applicable penalties, in installments over an agreed period. With mutual consent, the board and the taxpayer may alter or modify the agreement.",
    "(b) Upon failure of a person to fully comply with the terms of an installment payment agreement with the board, the board may terminate the agreement by mailing a notice of termination to the person. The notice shall include an explanation of the basis for the termination and inform the person of his or her right to request an administrative review of the termination. Fifteen days after the mailing of the notice, the installment payment agreement shall be void, and the total amount of the tax, interest, and penalties due shall be immediately payable.",
    "(c) The board shall establish procedures for an administrative review for persons requesting that review whose installment payment agreements are terminated under subdivision (b). The collection of taxes, interest, and penalties that are the subject of the terminated installment payment agreement may not be stayed during this administrative review process.",
    "(d) Subdivision (b) shall not apply to any case where the board finds collection of the tax to be in jeopardy.",
    "(e) Except in the case of fraud, if an installment payment agreement is entered into within 45 days from the date on which the board’s notice of determination or redetermination becomes final, and the person complies with the terms of the installment payment agreement, the board shall relieve the penalty imposed pursuant to Section 60355."]
  -- CA:9033@RTC9033.2000105215
  | .ca9033 =>
    ["(a) The board may, in its discretion, enter into a written installment payment agreement with a person for the payment of any taxes due, together with interest thereon and any applicable penalties, in installments over an agreed period. With mutual consent, the board and the taxpayer may alter or modify the agreement.",
    "(b) Upon failure of a person to fully comply with the terms of an installment payment agreement with the board, the board may terminate the agreement by mailing a notice of termination to the person. The notice shall include an explanation of the basis for the termination and inform the person of his or her right to request an administrative review of the termination. Fifteen days after the mailing of the notice, the installment payment agreement shall be void, and the total amount of the tax, interest, and penalties due shall be immediately payable.",
    "(c) The board shall establish procedures for an administrative review for persons requesting that review whose installment payment agreements are terminated under subdivision (b). The collection of taxes, interest, and penalties that are the subject of the terminated installment payment agreement may not be stayed during this administrative review process.",
    "(d) Subdivision (b) shall not apply to any case where the board finds collection of the tax to be in jeopardy.",
    "(e) Except in the case of fraud, if an installment payment agreement is entered into within 45 days from the date on which the board’s notice of determination or redetermination becomes final, and the person complies with the terms of the installment payment agreement, the board shall relieve the penalty imposed pursuant to Section 8854."]
  -- CA:11253@RTC11253.2000105219.5
  | .ca11253 =>
    ["(a) The board may, in its discretion, enter into a written installment payment agreement with a person for the payment of any taxes due, together with interest thereon and any applicable penalties, in installments over an agreed period. With mutual consent, the board and the taxpayer may alter or modify the agreement.",
    "(b) Upon failure of a person to fully comply with the terms of an installment payment agreement with the board, the board may terminate the agreement by mailing a notice of termination to the person. The notice shall include an explanation of the basis for the termination and inform the person of his or her right to request an administrative review of the termination. Fifteen days after the mailing of the notice, the installment payment agreement shall be void, and the total amount of the tax, interest, and penalties due shall be immediately payable.",
    "(c) The board shall establish procedures for an administrative review for persons requesting that review whose installment payment agreements are terminated under subdivision (b). The collection of taxes, interest, and penalties that are the subject of the terminated installment payment agreement may not be stayed during this administrative review process.",
    "(d) The notice requirement in subdivision (b) shall not apply to any case where the board finds collection of the tax to be in jeopardy.",
    "Except in the case of fraud, if an installment payment agreement is entered into within 45 days from the due date of the tax bill, and the person complies with the terms of the installment payment agreement, the board shall relieve the penalty imposed pursuant to Section 11341."]
  -- CA:38504@RTC38504.2000105237.9
  | .ca38504 =>
    ["(a) The board may, in its discretion, enter into a written installment payment agreement with a person for the payment of any taxes due, together with interest thereon and any applicable penalties, in installments over an agreed period. With mutual consent, the board and the taxpayer may alter or modify the agreement.",
    "(b) Upon failure of a person to fully comply with the terms of an installment payment agreement with the board, the board may terminate the agreement by mailing a notice of termination to the person. The notice shall include an explanation of the basis for the termination and inform the person of his or her right to request an administrative review of the termination. Fifteen days after the mailing of the notice, the installment payment agreement shall be void, and the total amount of the tax, interest, and penalties due shall be immediately payable.",
    "(c) The board shall establish procedures for an administrative review for persons requesting that review whose installment payment agreements are terminated under subdivision (b). The collection of taxes, interest, and penalties that are the subject of the terminated installment payment agreement may not be stayed during this administrative review process.",
    "(d) The notice requirement in subdivision (b) shall not apply to any case where the board finds collection of the tax to be in jeopardy.",
    "(e) Except in the case of fraud, if an installment payment agreement is entered into within 45 days from the date in which the board’s notice of determination or redetermination becomes final, and the person complies with the terms of the installment payment agreement, the board shall relieve the penalty imposed pursuant to Section 38446."]
  -- CA:40167@RTC40167.2000105244
  | .ca40167 =>
    ["(a) The board may, in its discretion, enter into a written installment payment agreement with a person for the payment of any surcharges due, together with interest thereon and any applicable penalties, in installments over an agreed period. With mutual consent, the board and the person liable for the surcharge may alter or modify the agreement.",
    "(b) Upon failure of a person to fully comply with the terms of an installment payment agreement with the board, the board may terminate the agreement by mailing a notice of termination to the person. The notice shall include an explanation of the basis for the termination and inform the person of his or her right to request an administrative review of the termination. Fifteen days after the mailing of the notice, the installment payment agreement shall be void, and the total amount of the surcharge, interest, and penalties due shall be immediately payable.",
    "(c) The board shall establish procedures for an administrative review for persons requesting that review whose installment payment agreements are terminated under subdivision (b). The collection of surcharge, interest, and penalties that are the subject of the terminated installment payment agreement may not be stayed during this administrative review process.",
    "(d) Except in the case of fraud, if an installment payment agreement is entered into within 45 days from the date on which the board’s notice of determination or redetermination becomes final and the person complies with the terms of the installment payment agreement, the board shall relieve the penalty imposed pursuant to Section 40096."]
  -- CA:41127.6@RTC41127.6.2021432125
  | .ca41127x6 =>
    ["(a) The department may, in its discretion, enter into a written installment payment agreement with a person for the payment of any surcharges due, together with interest thereon and any applicable penalties, in installments over an agreed period. With mutual consent, the department and the taxpayer may alter or modify the agreement.",
    "(b) Upon failure of a person to fully comply with the terms of an installment payment agreement with the department, the department may terminate the agreement by mailing a notice of termination to the person. The notice shall include an explanation of the basis for the termination and inform the person of the person’s right to request an administrative review of the termination. Fifteen days after the mailing of the notice, the installment payment agreement shall be void, and the total amount of the surcharge, interest, and penalties due shall be immediately payable.",
    "(c) The department shall establish procedures for an administrative review for persons requesting that review whose installment payment agreements are terminated under subdivision (b). The collection of surcharges, interest, and penalties that are the subject of the terminated installment payment agreement may not be stayed during this administrative review process.",
    "(d) Subdivision (b) shall not apply to any case where the department finds collection of the surcharge to be in jeopardy.",
    "(e) Except in the case of fraud, if an installment payment agreement is entered into within 45 days from the date on which the department’s notice of determination or redetermination becomes final, and the person complies with the terms of the installment payment agreement, the department shall relieve the penalty imposed pursuant to Section 41090."]
  -- CA:45609@RTC45609.2000105267
  | .ca45609 =>
    ["(a) The board may, in its discretion, enter into a written installment payment agreement with a person for the payment of any fees due, together with interest thereon and any applicable penalties, in installments over an agreed period. With mutual consent, the board and the fee payer may alter or modify the agreement.",
    "(b) Upon failure of a person to fully comply with the terms of an installment payment agreement with the board, the board may terminate the agreement by mailing a notice of termination to the person. The notice shall include an explanation of the basis for the termination and inform the person of his or her right to request an administrative review of the termination. Fifteen days after the mailing of the notice, the installment payment agreement shall be void, and the total amount of the fee, interest, and penalties due shall be immediately payable.",
    "(c) The board shall establish procedures for an administrative review for persons requesting that review whose installment payment agreements are terminated under subdivision (b). The collection of fees, interest, and penalties that are the subject of the terminated installment payment agreement may not be stayed during this administrative review process.",
    "(d) Subdivision (b) shall not apply to any case where the board finds collection of the fee to be in jeopardy.",
    "(e) Except in the case of fraud, if an installment payment agreement is entered into within 45 days from the date on which the board’s notice of determination or redetermination becomes final, and the person complies with the terms of the installment payment agreement, the board shall relieve the penalty imposed pursuant to Section 45306."]
  -- CA:46464@RTC46464.2000105275
  | .ca46464 =>
    ["(a) The board may, in its discretion, enter into a written installment payment agreement with a person for the payment of any fees due, together with interest thereon and any applicable penalties, in installments over an agreed period. With mutual consent, the board and the fee payer may alter or modify the agreement.",
    "(b) Upon failure of a person to fully comply with the terms of an installment payment agreement with the board, the board may terminate the agreement by mailing a notice of termination to the person. The notice shall include an explanation of the basis for the termination and inform the person of his or her right to request an administrative review of the termination. Fifteen days after the mailing of the notice, the installment payment agreement shall be void, and the total amount of the fees, interest, and penalties due shall be immediately payable.",
    "(c) The board shall establish procedures for an administrative review for persons requesting that review whose installment payment agreements are terminated under subdivision (b). The collection of fees, interest, and penalties that are the subject of the terminated installment payment agreement may not be stayed during this administrative review process.",
    "(d) Subdivision (b) shall not apply to any case where the board finds collection of the fee to be in jeopardy.",
    "(e) Except in the case of fraud, if an installment payment agreement is entered into within 45 days from the date on which the board’s notice of determination or redetermination become final, and the person complies with the terms of the installment payment agreement, the board shall relieve the penalty imposed pursuant to Section 46356."]
  -- CA:50138.6@RTC50138.6.2000105283
  | .ca50138x6 =>
    ["(a) The board may, in its discretion, enter into a written installment payment agreement with a person for the payment of any fees due, together with interest thereon and any applicable penalties, in installments over an agreed period. With mutual consent, the board and the fee payer may alter or modify the agreement.",
    "(b) Upon failure of a person to fully comply with the terms of an installment payment agreement with the board, the board may terminate the agreement by mailing a notice of termination to the person. The notice shall include an explanation of the basis for the termination and inform the person of his or her right to request an administrative review of the termination. Fifteen days after the mailing of the notice, the installment payment agreement shall be void, and the total amount of the fees, interest, and penalties due shall be immediately payable.",
    "(c) The board shall establish procedures for an administrative review for persons requesting that review whose installment payment agreements are terminated under subdivision (b). The collection of fees, interest, and penalties that are the subject of the terminated installment payment agreement may not be stayed during this administrative review process.",
    "(d) Subdivision (b) shall not apply to any case where the board finds collection of the fee to be in jeopardy.",
    "(e) Except in the case of fraud, if an installment payment agreement is entered into within 45 days from the date on which the board’s notice of determination or redetermination becomes final, and the person complies with the terms of the installment payment agreement, the board shall relieve the penalty imposed pursuant to Section 50119."]
  -- CA:55209@RTC55209.2000105291
  | .ca55209 =>
    ["(a) The board may, in its discretion, enter into a written installment payment agreement with a person for the payment of any fees due, together with interest thereon and any applicable penalties, in installments over an agreed period. With mutual consent, the board and the fee payer may alter or modify the agreement.",
    "(b) Upon failure of a person to fully comply with the terms of an installment payment agreement with the board, the board may terminate the agreement by mailing a notice of termination to the person. The notice shall include an explanation of the basis for the termination and inform the person of his or her right to request an administrative review of the termination. Fifteen days after the mailing of the notice, the installment payment agreement shall be void, and the total amount of the fees, interest, and penalties due shall be immediately payable.",
    "(c) The board shall establish procedures for an administrative review for persons requesting that review whose installment payment agreements are terminated under subdivision (b). The collection of fees, interest, and penalties that are the subject of the terminated installment payment agreement may not be stayed during this administrative review process.",
    "(d) Subdivision (b) shall not apply to any case where the board finds collection of the fee to be in jeopardy.",
    "(e) Except in the case of fraud, if an installment payment agreement is entered into within 45 days from the date on which the board’s notice of determination or redetermination becomes final, and the person complies with the terms of the installment payment agreement, the board shall relieve the penalty imposed pursuant to Section 55086."]
  -- CA:32472.1@RTC32472.1.199992927
  | .ca32472x1 =>
    ["(a) Except in any case where the board finds collection of the tax to be in jeopardy, if any property has been levied upon, the property or the proceeds from the sale of the property shall be returned to the taxpayer if the board determines any one of the following:",
    "(1) The levy on the property was not in accordance with the law.",
    "(2) The taxpayer has entered into and is in compliance with an installment payment agreement pursuant to Section 32389 to satisfy the tax liability for which the levy was imposed, unless that or another agreement allows for the levy.",
    "(3) The return of the property will facilitate the collection of the tax liability or will be in the best interest of the state and the taxpayer.",
    "(b) Property returned under paragraphs (1) and (2) of subdivision (a) is subject to the provisions of Section 32474."]
  -- CA:40212.5@RTC40212.5.199992937
  | .ca40212x5 =>
    ["(a) Except in any case where the board finds collection of the tax to be in jeopardy, if any property has been levied upon, the property or the proceeds from the sale of the property shall be returned to the taxpayer if the board determines any one of the following:",
    "(1) The levy on the property was not in accordance with the law.",
    "(2) The taxpayer has entered into and is in compliance with an installment payment agreement pursuant to Section 40167 to satisfy the tax liability for which the levy was imposed, unless that or another agreement allows for the levy.",
    "(3) The return of the property will facilitate the collection of the tax liability or will be in the best interest of the state and the taxpayer.",
    "(b) Property returned under paragraphs (1) and (2) of subdivision (a) is subject to the provisions of Section 40214."]
  -- CA:43523.5@RTC43523.5.199992950
  | .ca43523x5 =>
    ["(a) Except in any case where the board finds collection of the tax to be in jeopardy, if any property has been levied upon, the property or the proceeds from the sale of the property shall be returned to the taxpayer if the board determines any one of the following:",
    "(1) The levy on the property was not in accordance with the law.",
    "(2) The taxpayer has entered into and is in compliance with an installment payment agreement pursuant to Section 43448 to satisfy the tax liability for which the levy was imposed, unless that or another agreement allows for the levy.",
    "(3) The return of the property will facilitate the collection of the tax liability or will be in the best interest of the state and the taxpayer.",
    "(b) Property returned under paragraphs (1) and (2) of subdivision (a) is subject to the provisions of Section 43525."]
  -- CA:45868.5@RTC45868.5.199992957
  | .ca45868x5 =>
    ["(a) Except in any case where the board finds collection of the tax to be in jeopardy, if any property has been levied upon, the property or the proceeds from the sale of the property shall be returned to the taxpayer if the board determines any one of the following:",
    "(1) The levy on the property was not in accordance with the law.",
    "(2) The taxpayer has entered into and is in compliance with an installment payment agreement pursuant to Section 45609 to satisfy the tax liability for which the levy was imposed, unless that or another agreement allows for the levy.",
    "(3) The return of the property will facilitate the collection of the tax liability or will be in the best interest of the state and the taxpayer.",
    "(b) Property returned under paragraphs (1) and (2) of subdivision (a) is subject to the provisions of Section 45870."]
  -- CA:60632.1@RTC60632.1.199992986
  | .ca60632x1 =>
    ["(a) Except in any case where the board finds collection of the tax to be in jeopardy, if any property has been levied upon, the property or the proceeds from the sale of the property shall be returned to the taxpayer if the board determines any one of the following:",
    "(1) The levy on the property was not in accordance with the law.",
    "(2) The taxpayer has entered into and is in compliance with an installment payment agreement pursuant to Section 60493 to satisfy the tax liability for which the levy was imposed, unless that or another agreement allows for the levy.",
    "(3) The return of the property will facilitate the collection of the tax liability or will be in the best interest of the state and the taxpayer.",
    "(b) Property returned under paragraphs (1) and (2) of subdivision (a) is subject to the provisions of Section 60633.1."]
  -- CA:9272.1@RTC9272.1.199992910
  | .ca9272x1 =>
    ["(a) Except in any case where the board finds collection of the tax to be in jeopardy, if any property has been levied upon, the property or the proceeds from the sale of the property shall be returned to the taxpayer if the board determines any one of the following:",
    "(1) The levy on the property was not in accordance with the law.",
    "(2) The taxpayer has entered into and is in compliance with an installment payment agreement pursuant to Section 9033 to satisfy the tax liability for which the levy was imposed, unless that or another agreement allows for the levy.",
    "(3) The return of the property will facilitate the collection of the tax liability or will be in the best interest of the state and the taxpayer.",
    "(b) Property returned under paragraphs (1) and (2) of subdivision (a) is subject to the provisions of Section 9274."]
  -- CA:46623.5@RTC46623.5.199992964
  | .ca46623x5 =>
    ["(a) Except in any case where the board finds collection of the fee to be in jeopardy, if any property has been levied upon, the property or the proceeds from the sale of the property shall be returned to the fee payer if the board determines any one of the following:",
    "(1) The levy on the property was not in accordance with the law.",
    "(2) The fee payer has entered into and is in compliance with an installment payment agreement pursuant to Section 46464 to satisfy the fee liability for which the levy was imposed, unless that or another agreement allows for the levy.",
    "(3) The return of the property will facilitate the collection of the fee liability or will be in the best interest of the state and the fee payer.",
    "(b) Property returned under paragraphs (1) and (2) of subdivision (a) is subject to the provisions of Section 46625."]
  -- CA:50156.17@RTC50156.17.199992973
  | .ca50156x17 =>
    ["(a) Except in any case where the board finds collection of the fee to be in jeopardy, if any property has been levied upon, the property or the proceeds from the sale of the property shall be returned to the fee payer if the board determines any one of the following:",
    "(1) The levy on the property was not in accordance with the law.",
    "(2) The fee payer has entered into and is in compliance with an installment payment agreement pursuant to Section 50138.6 to satisfy the fee liability for which the levy was imposed, unless that or another agreement allows for the levy.",
    "(3) The return of the property will facilitate the collection of the fee liability or will be in the best interest of the state and the fee payer.",
    "(b) Property returned under paragraphs (1) and (2) of subdivision (a) is subject to the provisions of Section 50156.14."]
  -- CA:55333.5@RTC55333.5.199992979
  | .ca55333x5 =>
    ["(a) Except in any case where the board finds collection of the fee to be in jeopardy, if any property has been levied upon, the property or the proceeds from the sale of the property shall be returned to the fee payer if the board determines any one of the following:",
    "(1) The levy on the property was not in accordance with the law.",
    "(2) The fee payer has entered into and is in compliance with an installment payment agreement pursuant to Section 55209 to satisfy the fee liability for which the levy was imposed, unless that or another agreement allows for the levy.",
    "(3) The return of the property will facilitate the collection of the fee liability or will be in the best interest of the state and the fee payer.",
    "(b) Property returned under paragraphs (1) and (2) of subdivision (a) is subject to the provisions of Section 55335."]
  -- CA:11254@RTC11254.199992913
  | .ca11254 =>
    ["Except in any case where the board finds collection of the tax to be in jeopardy, if any property has been levied upon, the property or the proceeds from the sale of the property shall be returned to the taxpayer if the board determines any one of the following:",
    "(a) The levy on the property was not in accordance with the law.",
    "(b) The taxpayer has entered into and is in compliance with an installment payment agreement pursuant to Section 11253 to satisfy the tax liability for which the levy was imposed, unless that or another agreement allows for the levy.",
    "(c) The return of the property will facilitate the collection of the tax liability or will be in the best interest of the state and the taxpayer."]
  -- CA:38505@RTC38505.199992931
  | .ca38505 =>
    ["Except in any case where the board finds collection of the tax to be in jeopardy, if any property has been levied upon, the property or the proceeds from the sale of the property shall be returned to the taxpayer if the board determines any one of the following:",
    "(a) The levy on the property was not in accordance with the law.",
    "(b) The taxpayer has entered into and is in compliance with an installment payment agreement pursuant to Section 38504 to satisfy the tax liability for which the levy was imposed, unless that or another agreement allows for the levy.",
    "(c) The return of the property will facilitate the collection of the tax liability or will be in the best interest of the state and the taxpayer."]
  -- CA:30459.2A@RTC30459.2A.199992920
  | .ca30459x2A =>
    ["(a) Except in any case where the board finds collection of the tax to be in jeopardy, if any property has been levied upon, the property or the proceeds from the sale of the property shall be returned to the taxpayer if the board determines any one of the following:",
    "(1) The levy on the property was not in accordance with the law.",
    "(2) The taxpayer has entered into and is in compliance with an installment payment agreement pursuant to Section 30354 to satisfy the tax liability for which the levy was imposed, unless that or another agreement allows for the levy.",
    "(3) The return of the property will facilitate the collection of the tax liability or will be in the best interest of the state and the taxpayer.",
    "(b) Property returned under paragraphs (1) and (2) of subdivision (a) shall be subject to the provisions of Section 30459.4."]
  -- CA:41172.5@RTC41172.5.2021432149
  | .ca41172x5 =>
    ["(a) If any property has been levied upon, the property or the proceeds from the sale of the property shall be returned to the taxpayer if the department determines any one of the following:",
    "(1) The levy on the property was not in accordance with the law.",
    "(2) The taxpayer has entered into and is in compliance with an installment payment agreement pursuant to Section 41127.5 to satisfy the surcharge liability for which the levy was imposed, unless that or another agreement allows for the levy.",
    "(3) The return of the property will facilitate the collection of the surcharge liability or will be in the best interest of the state and the taxpayer.",
    "(b) Property returned under paragraphs (1) and (2) of subdivision (a) is subject to the provisions of Section 41174."]
end TaxLaw.StateProcedureElectronicEarningsOrderLaw
