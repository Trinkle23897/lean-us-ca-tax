import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.StateProcedurePetitionForReviewLaw
open Lean

inductive Code where
  | ca30261
  | ca32301
  | ca38441
  | ca40091
  | ca41085
  | ca43301
  | ca45301
  | ca46351
  | ca50114
  | ca55081
  | ca60350
  | ca7710
  | ca8851
  | ca6561
  | ca30261x5
  | ca32301x5
  | ca38442
  | ca40092
  | ca41086
  | ca43302
  | ca45302
  | ca46352
  | ca50115
  | ca55082
  | ca60351
  | ca7710x5
  | ca8851x5
  | ca6561x5
  | ca30262
  | ca32302
  | ca38443
  | ca40093
  | ca41087
  | ca43303
  | ca45303
  | ca46353
  | ca50116
  | ca55083
  | ca60352
  | ca7711
  | ca8852
  | ca6562
  | ca30263
  | ca32304
  | ca38445
  | ca40095
  | ca41089
  | ca43305
  | ca45305
  | ca46355
  | ca50118
  | ca55085
  | ca60354
  | ca7712
  | ca8853
  | ca6564
  | ca30266
  | ca32303
  | ca38444
  | ca40094
  | ca41088
  | ca43304
  | ca45304
  | ca46354
  | ca50117
  | ca55084
  | ca60353
  | ca7711x5
  | ca8852x5
  | ca6563
  | ca30264
  | ca32305
  | ca38446
  | ca40096
  | ca41090
  | ca43306
  | ca45306
  | ca46356
  | ca50119
  | ca55086
  | ca60355
  | ca7713
  | ca8854
  | ca6565
  | ca7715
  | ca7716
  | ca30281
  | ca32252
  | ca38451
  | ca40101
  | ca41095
  | ca43155
  | ca45153
  | ca46154
  | ca50112
  | ca55042
  | ca60207
  | ca7655
  | ca8876
  | ca6591
  | ca43152x7
  | ca43155x01
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .ca30261 => "30261"
  | .ca32301 => "32301"
  | .ca38441 => "38441"
  | .ca40091 => "40091"
  | .ca41085 => "41085"
  | .ca43301 => "43301"
  | .ca45301 => "45301"
  | .ca46351 => "46351"
  | .ca50114 => "50114"
  | .ca55081 => "55081"
  | .ca60350 => "60350"
  | .ca7710 => "7710"
  | .ca8851 => "8851"
  | .ca6561 => "6561"
  | .ca30261x5 => "30261.5"
  | .ca32301x5 => "32301.5"
  | .ca38442 => "38442"
  | .ca40092 => "40092"
  | .ca41086 => "41086"
  | .ca43302 => "43302"
  | .ca45302 => "45302"
  | .ca46352 => "46352"
  | .ca50115 => "50115"
  | .ca55082 => "55082"
  | .ca60351 => "60351"
  | .ca7710x5 => "7710.5"
  | .ca8851x5 => "8851.5"
  | .ca6561x5 => "6561.5"
  | .ca30262 => "30262"
  | .ca32302 => "32302"
  | .ca38443 => "38443"
  | .ca40093 => "40093"
  | .ca41087 => "41087"
  | .ca43303 => "43303"
  | .ca45303 => "45303"
  | .ca46353 => "46353"
  | .ca50116 => "50116"
  | .ca55083 => "55083"
  | .ca60352 => "60352"
  | .ca7711 => "7711"
  | .ca8852 => "8852"
  | .ca6562 => "6562"
  | .ca30263 => "30263"
  | .ca32304 => "32304"
  | .ca38445 => "38445"
  | .ca40095 => "40095"
  | .ca41089 => "41089"
  | .ca43305 => "43305"
  | .ca45305 => "45305"
  | .ca46355 => "46355"
  | .ca50118 => "50118"
  | .ca55085 => "55085"
  | .ca60354 => "60354"
  | .ca7712 => "7712"
  | .ca8853 => "8853"
  | .ca6564 => "6564"
  | .ca30266 => "30266"
  | .ca32303 => "32303"
  | .ca38444 => "38444"
  | .ca40094 => "40094"
  | .ca41088 => "41088"
  | .ca43304 => "43304"
  | .ca45304 => "45304"
  | .ca46354 => "46354"
  | .ca50117 => "50117"
  | .ca55084 => "55084"
  | .ca60353 => "60353"
  | .ca7711x5 => "7711.5"
  | .ca8852x5 => "8852.5"
  | .ca6563 => "6563"
  | .ca30264 => "30264"
  | .ca32305 => "32305"
  | .ca38446 => "38446"
  | .ca40096 => "40096"
  | .ca41090 => "41090"
  | .ca43306 => "43306"
  | .ca45306 => "45306"
  | .ca46356 => "46356"
  | .ca50119 => "50119"
  | .ca55086 => "55086"
  | .ca60355 => "60355"
  | .ca7713 => "7713"
  | .ca8854 => "8854"
  | .ca6565 => "6565"
  | .ca7715 => "7715"
  | .ca7716 => "7716"
  | .ca30281 => "30281"
  | .ca32252 => "32252"
  | .ca38451 => "38451"
  | .ca40101 => "40101"
  | .ca41095 => "41095"
  | .ca43155 => "43155"
  | .ca45153 => "45153"
  | .ca46154 => "46154"
  | .ca50112 => "50112"
  | .ca55042 => "55042"
  | .ca60207 => "60207"
  | .ca7655 => "7655"
  | .ca8876 => "8876"
  | .ca6591 => "6591"
  | .ca43152x7 => "43152.7"
  | .ca43155x01 => "43155.01"

def Code.words : Code → List String
  -- CA:30261@RTC30261.1982454169
  | .ca30261 =>
    ["Any person against whom a determination is made under Article 2 (commencing with Section 30201) or 3 (commencing with Section 30221) may petition for a redetermination within 30 days after service upon the person of notice thereof. If a petition for redetermination is not filed within the 30-day period, the determination becomes final at the expiration of the period."]
  -- CA:32301@RTC32301.1982454174
  | .ca32301 =>
    ["Any person from whom an amount is determined to be due under Article 2 (commencing with Section 32271) or 3 (commencing with Section 32291) or any person directly interested may petition for a redetermination thereof within 30 days after service upon him or her of notice of the determination. If a petition for redetermination is not filed within the 30-day period, the amount determined to be due becomes final at the expiration thereof."]
  -- CA:38441@RTC38441.1976176
  | .ca38441 =>
    ["Any person against whom a determination is made under Articles 2 or 3 of this chapter or any person directly interested may petition for a redetermination within 30 days after service upon the person of notice thereof. If a petition for redetermination is not filed within the 30-day period, the detemination becomes final at the expiration of the period."]
  -- CA:40091@RTC40091.1974991
  | .ca40091 =>
    ["Any person against whom a determination is made under Article 3 (commencing with Section 40071) or 4 (commencing with Section 40081) of this chapter may petition for a redetermination within 30 days after service upon the person of notice thereof. If a petition for redetermination is not filed within the 30-day period, the determination becomes final at the expiration of the period."]
  -- CA:41085@RTC41085.1976443
  | .ca41085 =>
    ["Any person against whom a determination is made under Article 3 or 4 of this chapter may petition for a redetermination within 30 days after service upon the person of notice thereof. If a petition for redetermination is not filed within the 30-day period, the determination becomes final at the expiration of the period."]
  -- CA:43301@RTC43301.1984170712
  | .ca43301 =>
    ["Any person from whom an amount is determined to be due under Article 2 (commencing with Section 43201), or any person directly interested, may petition for a redetermination thereof within 30 days after service upon him or her of notice of the determination. If a petition for redetermination is not filed within the 30-day period, the amount determined to be due becomes final at the expiration thereof.",
    "No petition for redetermination of taxes determined under this part shall be accepted or considered by the board if the petition is founded upon the grounds that the director has improperly or erroneously determined that any substance is a hazardous or extremely hazardous waste. Any appeal of a determination that a substance is a hazardous or extremely hazardous waste shall be made to the director."]
  -- CA:45301@RTC45301.198713196
  | .ca45301 =>
    ["Any person from whom an amount is determined to be due under Article 2 (commencing with Section 45201), or any person directly interested, may petition for a redetermination thereof within 30 days after service upon him or her of notice of the determination. If a petition for redetermination is not filed within the 30-day period, the amount determined to be due becomes final at the expiration thereof."]
  -- CA:46351@RTC46351.19913006
  | .ca46351 =>
    ["Any person from whom an amount is determined to be due under Article 2 (commencing with Section 46201) or Article 3 (commencing with Section 46251), or any person directly interested, may petition for a redetermination thereof within 30 days after service upon him or her of notice of the determination. If a petition for redetermination is not filed within the 30-day period, the amount determined to be due becomes final at the expiration thereof."]
  -- CA:50114@RTC50114.1990136654
  | .ca50114 =>
    ["Any person from whom an amount is determined to be due under Article 2 (commencing with Section 50113), or any person directly interested, may petition for a redetermination thereof within 30 days after service of a notice of determination on that person. If a petition for redetermination is not filed within the 30-day period, the amount determined to be due becomes final at the expiration of that time period."]
  -- CA:55081@RTC55081.19924071
  | .ca55081 =>
    ["Any person from whom an amount is determined to be due under Article 2 (commencing with Section 55061), or any person directly interested, may petition for a redetermination thereof within 30 days after service upon him or her of notice of the determination. If a petition for redetermination is not filed within the 30–day period, the amount determined to be due becomes final at the expiration thereof."]
  -- CA:60350@RTC60350.199491217
  | .ca60350 =>
    ["Any person against whom a determination is made by the board under Article 2 (commencing with Section 60301) and Article 3 (commencing with Section 60310) may petition for a redetermination within 30 days after the date the notice thereof is given to him or her. If a petition for redetermination is not filed within the 30-day period, the determination becomes final at the expiration of the period."]
  -- CA:7710@RTC7710.2000105312
  | .ca7710 =>
    ["Any supplier against whom a determination is made by the board under Article 3 (commencing with Section 7660) and Article 4 (commencing with Section 7670) may petition for a redetermination within 30 days after the date the notice thereof is given to him. If a petition for redetermination is not filed within the 30-day period, the determination becomes final at the expiration of the period."]
  -- CA:8851@RTC8851.1984193115
  | .ca8851 =>
    ["Any user against whom a determination is made under Article 2 (commencing with Section 8776) or 3 (commencing with Section 8801) may petition for a redetermination within 30 days after service upon the user of notice thereof. If a petition for redetermination is not filed within the 30-day period, the determination becomes final at the expiration of the period."]
  -- CA:6561@RTC6561.1982454149
  | .ca6561 =>
    ["Any person against whom a determination is made under Article 2 (commencing with Section 6481) or 3 (commencing with Section 6511) or any person directly interested may petition for a redetermination within 30 days after service upon the person of notice thereof. If a petition for redetermination is not filed within the 30-day period, the determination becomes final at the expiration of that period."]
  -- CA:30261.5@RTC30261.5.1967881
  | .ca30261x5 =>
    ["Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded. The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision upon the petition for redetermination."]
  -- CA:32301.5@RTC32301.5.1967881
  | .ca32301x5 =>
    ["Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded. The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision upon the petition for redetermination."]
  -- CA:38442@RTC38442.1976176
  | .ca38442 =>
    ["Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded. The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision upon the petitioner for redetermination."]
  -- CA:40092@RTC40092.1974991
  | .ca40092 =>
    ["Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded. The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision upon the petition for redetermination."]
  -- CA:41086@RTC41086.202143288
  | .ca41086 =>
    ["Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded. The petition may be amended to state additional grounds at any time prior to the date on which the department issues its order or decision upon the petition for redetermination."]
  -- CA:43302@RTC43302.19817563
  | .ca43302 =>
    ["Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded. The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision upon the petition for redetermination."]
  -- CA:45302@RTC45302.198713196
  | .ca45302 =>
    ["Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded. The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision on the petition for redetermination."]
  -- CA:46352@RTC46352.19913006
  | .ca46352 =>
    ["Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded. The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision upon the petition for redetermination."]
  -- CA:50115@RTC50115.198914426
  | .ca50115 =>
    ["Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded. The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision on the petition for redetermination."]
  -- CA:55082@RTC55082.19924071
  | .ca55082 =>
    ["Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded. The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision upon the petition for redetermination."]
  -- CA:60351@RTC60351.199491217
  | .ca60351 =>
    ["Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded. The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision upon the petition for redetermination."]
  -- CA:7710.5@RTC7710.5.2000105312
  | .ca7710x5 =>
    ["Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded. The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision upon the petition for the redetermination."]
  -- CA:8851.5@RTC8851.5.1967881
  | .ca8851x5 =>
    ["Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded. The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision upon the petition for redetermination."]
  -- CA:6561.5@RTC6561.5.1967881
  | .ca6561x5 =>
    ["Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded. The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision upon the petition for redetermination."]
  -- CA:30262@RTC30262.19591040
  | .ca30262 =>
    ["If a petition for redetermination is filed within the 30-day period, the board shall reconsider the determination and, if the person has so requested in his petition, shall grant him an oral hearing and shall give him at least 10 days’ notice of the time and place of the hearing. The board may continue the hearing from time to time as may be necessary."]
  -- CA:32302@RTC32302.1967881
  | .ca32302 =>
    ["If a petition for redetermination is filed within the 30-day period, the board shall reconsider the amount determined to be due, and if the person has so requested in his petition, shall grant him an oral hearing and shall give him 10 days’ notice of the time and place of the hearing. The board may continue the hearing from time to time as may be necessary."]
  -- CA:38443@RTC38443.1976176
  | .ca38443 =>
    ["If a petition for redetermination is filed within the 30-day period, the board shall reconsider the determination and, if the person has so requested in his petition, shall grant the person an oral hearing and shall give him 10 days’ notice of the time and place of the hearing. The board may continue the hearing from time to time as may be necessary."]
  -- CA:40093@RTC40093.1974991
  | .ca40093 =>
    ["If a petition for redetermination is filed within the 30-day period, the board shall reconsider the determination and, if the person has so requested in his petition, shall grant the person an oral hearing and shall give him 10 days’ notice of the time and place of the hearing. The board may continue the hearing from time to time as may be necessary."]
  -- CA:41087@RTC41087.202143289
  | .ca41087 =>
    ["If a petition for redetermination is filed within the 30-day period, the department shall reconsider the determination and, if the person has so requested in the person’s petition, shall grant the person an oral hearing and shall give the person 10 days’ written notice of the time and place of the hearing. The department may continue the hearing from time to time as may be necessary."]
  -- CA:43303@RTC43303.1984170713
  | .ca43303 =>
    ["If a petition for redetermination is filed within the 30-day period, the board shall reconsider the amount determined to be due, and, if the person has so requested in his or her petition, the board shall grant him or her an oral hearing and shall give him or her 10 days’ notice of the time and place of the hearing. The board may continue the hearing from time to time as may be necessary."]
  -- CA:45303@RTC45303.198713196
  | .ca45303 =>
    ["If a petition for redetermination is filed within the 30-day period, the board shall reconsider the amount determined to be due, and, if the person has so requested in his or her petition, the board shall grant him or her an oral hearing and shall give him or her 10 days’ notice of the time and place of the hearing. The board may continue the hearing from time to time as may be necessary."]
  -- CA:46353@RTC46353.19913006
  | .ca46353 =>
    ["If a petition for redetermination is filed within the 30-day period, the board shall reconsider the amount determined to be due, and, if the person has so requested in his or her petition, the board shall grant him or her an oral hearing and shall give him or her 10 days’ notice of the time and place of the hearing. The board may continue the hearing from time to time as may be necessary."]
  -- CA:50116@RTC50116.198914426
  | .ca50116 =>
    ["If a petition for redetermination is filed within the period specified in Section 50114, the board shall reconsider the amount determined to be due, and, if the person has so requested in the person’s petition, the board shall grant the person an oral hearing and shall give the person 10 days’ notice of the time and place of the hearing. The board may continue the hearing from time to time as may be necessary."]
  -- CA:55083@RTC55083.19924071
  | .ca55083 =>
    ["If a petition for redetermination is filed within the 30-day period, the board shall reconsider the amount determined to be due, and if the person has so requested in his or her petition, the board shall grant him or her an oral hearing and shall give him or her 10 days’ notice of the time and place of the hearing. The board may continue the hearing from time to time as may be necessary."]
  -- CA:60352@RTC60352.199491217
  | .ca60352 =>
    ["If a petition for redetermination is filed within the 30-day period, the board shall reconsider the determination and, if the person has so requested in his or her petition, shall grant him or her an oral hearing and shall give 10 days’ notice of the time and place of the hearing. Service of notice shall be as prescribed by Section 60173. The board may continue the hearing from time to time as may be necessary."]
  -- CA:7711@RTC7711.2000105312
  | .ca7711 =>
    ["If a petition for redetermination is filed within the 30-day period, the board shall reconsider the determination and, if the supplier has so requested in his or her petition shall grant him or her an oral hearing and shall give him or her 10 days notice of the time and place of the hearing. Service of notice shall be as prescribed by Section 7671. The board may continue the hearing from time to time as may be necessary."]
  -- CA:8852@RTC8852.19572129
  | .ca8852 =>
    ["If a petition for redetermination is filed within the 30-day period, the board shall reconsider the determination and, if the user has so requested in his petition, shall grant him an oral hearing and shall give him 10 days’ notice of the time and place of the hearing. The board may continue the hearing from time to time as may be necessary."]
  -- CA:6562@RTC6562.194136
  | .ca6562 =>
    ["If a petition for redetermination is filed within the 30-day period, the board shall reconsider the determination and, if the person has so requested in his petition, shall grant the person an oral hearing and shall give him 10 days’ notice of the time and place of the hearing. The board may continue the hearing from time to time as may be necessary."]
  -- CA:30263@RTC30263.202449941
  | .ca30263 =>
    ["The order or decision of the department upon a petition for redetermination becomes final 30 days after serving of notice thereof."]
  -- CA:32304@RTC32304.1967881
  | .ca32304 =>
    ["The order or decision of the board upon a petition for redetermination shall become final 30 days after service upon the petitioner of notice thereof."]
  -- CA:38445@RTC38445.1976176
  | .ca38445 =>
    ["The order or decision of the board upon a petition for redetermination becomes final 30 days after service upon the petitioner of notice thereof."]
  -- CA:40095@RTC40095.1974991
  | .ca40095 =>
    ["The order or decision of the board upon a petition for redetermination becomes final 30 days after service upon the petitioner of notice thereof."]
  -- CA:41089@RTC41089.202143291
  | .ca41089 =>
    ["The order or decision of the department upon a petition for redetermination becomes final 30 days after service upon the petitioner of notice thereof."]
  -- CA:43305@RTC43305.19817563
  | .ca43305 =>
    ["The order or decision of the board upon a petition for redetermination shall become final 30 days after service upon the petitioner of notice thereof."]
  -- CA:45305@RTC45305.198713196
  | .ca45305 =>
    ["The order or decision of the board upon a petition for redetermination shall become final 30 days after service upon the petitioner of notice thereof."]
  -- CA:46355@RTC46355.19913006
  | .ca46355 =>
    ["The order or decision of the board upon a petition for redetermination shall become final 30 days after service upon the petitioner of notice thereof."]
  -- CA:50118@RTC50118.198914426
  | .ca50118 =>
    ["The order or decision of the board upon a petition for redetermination shall become final 30 days after service upon the petitioner of the notice of the order or decision."]
  -- CA:55085@RTC55085.19924071
  | .ca55085 =>
    ["The order or decision of the board upon a petition for redetermination shall become final 30 days after service upon the petitioner of notice thereof."]
  -- CA:60354@RTC60354.199491217
  | .ca60354 =>
    ["The order or decision of the board upon a petition for redetermination becomes final 30 days after the giving of notice thereof to the person as prescribed by Section 60173."]
  -- CA:7712@RTC7712.2000105312
  | .ca7712 =>
    ["The order or decision of the board upon a petition for redetermination becomes final 30 days after the giving of notice thereof to the supplier as prescribed by Section 7671."]
  -- CA:8853@RTC8853.202449928
  | .ca8853 =>
    ["The order or decision of the department upon a petition for redetermination becomes final 30 days after serving of notice thereof."]
  -- CA:6564@RTC6564.194136
  | .ca6564 =>
    ["The order or decision of the board upon a petition for redetermination becomes final 30 days after service upon the petitioner of notice thereof."]
  -- CA:30266@RTC30266.1996108743
  | .ca30266 =>
    ["The board may decrease or increase the amount of the determination before it becomes final, but may increase the amount of the determination only if a claim for increase is asserted by the board at or before the hearing. Unless the 25 percent penalty imposed by Section 30205 or 30224 applies to the amount of the determination as originally made or as increased, the claim for increase shall be asserted within eight years after the date the return for the period for which the increase is asserted is due."]
  -- CA:32303@RTC32303.1969368
  | .ca32303 =>
    ["The board may decrease or increase the amount of the determination before it becomes final, but the amount may be increased only if a claim for the increase is asserted by the board at or before the hearing. Unless the 25 percent penalty imposed by Section 32271 or Section 32291 applies to the amount of the determination as originally made or as increased, the claim for increase must be asserted within eight years after the date the return for the period for which the increase is asserted was due."]
  -- CA:38444@RTC38444.1976176
  | .ca38444 =>
    ["The board may decrease or increase the amount of the determination before it becomes final, but the amount may be increased only if a claim for the increase is asserted by the board at or before the hearing. Unless the penalty imposed by Section 38415 or Section 38424 applies to the amount of the determination as originally made or as increased, the claim for increase must be asserted within eight years after the last day of the calendar month following the quarterly period for which the increase is asserted."]
  -- CA:40094@RTC40094.1974991
  | .ca40094 =>
    ["The board may decrease or increase the amount of the determination before it becomes final, but the amount may be increased only if a claim for the increase is asserted by the board at or before the hearing. Unless the penalty imposed by Section 40075 or Section 40084 applies to the amount of the determination as originally made or as increased, the claim for increase must be asserted within eight years after the last day of the calendar month following the quarterly period for which the increase is asserted."]
  -- CA:41088@RTC41088.202143290
  | .ca41088 =>
    ["The department may decrease or increase the amount of the determination before it becomes final, but the amount may be increased only if a claim for the increase is asserted by the department at or before the hearing. Unless the penalty imposed by Section 41074 or Section 41080 applies to the amount of the determination as originally made or as increased, the claim for increase shall be asserted within eight years after the last day of the second calendar month following the month for which the increase is asserted."]
  -- CA:43304@RTC43304.20247260
  | .ca43304 =>
    ["The California Department of Tax and Fee Administration may decrease or increase the amount of the determination before it becomes final, but the amount may be increased only if a claim for the increase is asserted by the California Department of Tax and Fee Administration at or before the hearing. Unless the penalty imposed by subdivision (c) of Section 43201 or subdivision (c) of Section 43201.01 applies to the amount of the determination as originally made or as increased, the claim for increase must be asserted within eight years after the date the return for the period for which the increase is asserted was due."]
  -- CA:45304@RTC45304.2006538632
  | .ca45304 =>
    ["The board may decrease or increase the amount of the determination before it becomes final, but the amount may be increased only if a claim for the increase is asserted by the board at or before the hearing. Unless the 25-percent penalty imposed by subdivision (c) of Section 45201 applies to the amount of the determination as originally made or as increased, the claim for increase shall be asserted within eight years after the date the amount of fee for the period for which the increase is asserted was due."]
  -- CA:46354@RTC46354.19913006
  | .ca46354 =>
    ["The board may decrease or increase the amount of the determination before it becomes final, but the amount may be increased only if a claim for the increase is asserted by the board at or before the hearing. Unless the penalty imposed by subdivision (d) of Section 46201 or Section 46254 applies to the amount of the determination as originally made or as increased, the claim for increase shall be asserted within eight years after the date the amount of fee for the period for which the increase is asserted was due."]
  -- CA:50117@RTC50117.198914426
  | .ca50117 =>
    ["The board may decrease or increase the amount of the determination before it becomes final, but the amount may be increased only if a claim for the increase is asserted by the board at or before the hearing."]
  -- CA:55084@RTC55084.19924071
  | .ca55084 =>
    ["The board may decrease or increase the amount of the determination before it becomes final, but the amount may be increased only if a claim for the increase is asserted by the board at or before the hearing. Unless the 25-percent penalty imposed by subdivision (c) of Section 55061 applies to the amount of the determination as originally made or as increased, the claim for increase must be asserted within eight years after the date the return for the period for which the increase is asserted was due."]
  -- CA:60353@RTC60353.199491217
  | .ca60353 =>
    ["The board may decrease or increase the amount of the determination before it becomes final, but the amount may be increased only if a claim for the increase is asserted by the board at or before the hearing. Unless the penalty imposed by Section 60303, 60313, or 60361 applies to the amount of the determination as originally made or as increased, the claim for increase must be asserted within eight years after the date the return for the period for which the increase is asserted was due."]
  -- CA:7711.5@RTC7711.5.2000105312
  | .ca7711x5 =>
    ["The board may decrease or increase the amount of the determination before it becomes final, but the amount may be increased only if a claim for the increase is asserted by the board at or before the hearing. Unless the penalty imposed by Section 7662, Section 7673, or Section 7726 applies to the amount of the determination as originally made or as increased, the claim for increase must be asserted within eight years after the date the return for the period for which the increase is asserted was due."]
  -- CA:8852.5@RTC8852.5.1969368
  | .ca8852x5 =>
    ["The board may decrease or increase the amount of the determination before it becomes final, but the amount may be increased only if a claim for the increase is asserted by the board at or before the hearing. Unless the penalty imposed by Section 8780 or Section 8804 applies to the amount of the determination as originally made or as increased, the claim for increase must be asserted within eight years after the last day of the month following the month for which the return for the period for which the increase is asserted was due or within eight years after the return was filed, whichever period expires the later."]
  -- CA:6563@RTC6563.198417281
  | .ca6563 =>
    ["(a) The board may decrease or increase the amount of the determination before it becomes final, but the amount may be increased only if a claim for the increase is asserted by the board at or before the hearing. Unless the penalty imposed by Section 6485 or Section 6514 applies to the amount of the determination as originally made or as increased, the claim for increase must be asserted during one of the following applicable periods:",
    "(1) In the case of any taxpayer whose reported gross receipts and total sales price of property sold or purchased by him or her is less than ten million dollars ($10,000,000) in each calendar quarter of the period or periods to which the determination applies, within three years after the first deficiency determination or within three years after the time tax records requested by the board were made available, whichever is later.",
    "(2) In the case of any other taxpayer, within eight years after the first deficiency determination or within eight years after the time tax records requested by the board were made available, whichever is later.",
    "(b) If the taxpayer and the board mutually agree, the time limits specified in subdivision (a) may be waived.",
    "(c) The board shall specify the information on which it bases its increase."]
  -- CA:30264@RTC30264.19591040
  | .ca30264 =>
    ["All determinations made by the board under Article 2 or 3 of this chapter are due and payable at the time they become final. If they are not paid when due and payable, a penalty of 10 percent of the amount of the determination, exclusive of interest and penalties, shall be added thereto."]
  -- CA:32305@RTC32305.1967881
  | .ca32305 =>
    ["All amounts determined to be due by the board under Article 2 or 3 of this chapter are due and payable at the time they become final, and if not paid when due and payable, there shall be added thereto a penalty of 10 percent of the amount determined to be due."]
  -- CA:38446@RTC38446.1976176
  | .ca38446 =>
    ["All determinations made by the board under Articles 2 or 3 of this chapter are due and payable at the time they become final. If they are not paid when due and payable, a penalty of 10 percent of the amount of the determination, exclusive of interest and penalties, shall be added thereto."]
  -- CA:40096@RTC40096.1993589163
  | .ca40096 =>
    ["All determinations made by the board under Article 3 (commencing with Section 40071) or Article 4 (commencing with Section 40081) are due and payable at the time they become final. If they are not paid when due and payable, a penalty of 10 percent of the amount of the determination, exclusive of interest and penalties, shall be added thereto."]
  -- CA:41090@RTC41090.202143292
  | .ca41090 =>
    ["All determinations made by the department under Article 3 or 4 of this chapter are due and payable at the time they become final. If they are not paid when due and payable, a penalty of 10 percent of the amount of the determination, exclusive of interest and penalties, shall be added thereto."]
  -- CA:43306@RTC43306.198249634
  | .ca43306 =>
    ["All amounts determined to be due by the board under Article 2 (commencing with Section 43201) are due and payable at the time they become final, and, if not paid when due and payable, a penalty of 10 percent of the amount determined to be due shall be added to the amount due and payable."]
  -- CA:45306@RTC45306.198713196
  | .ca45306 =>
    ["All amounts determined to be due by the board under Article 2 (commencing with Section 45201) are due and payable at the time they become final, and, if not paid when due and payable, a penalty of 10 percent of the amount determined to be due shall be added to the amount due and payable."]
  -- CA:46356@RTC46356.19913006
  | .ca46356 =>
    ["All amounts determined to be due by the board under Article 2 (commencing with Section 46201) or Article 3 (commencing with Section 46251) are due and payable at the time they become final, and, if not paid when due and payable, a penalty of 10 percent of the amount determined to be due shall be added to the amount due and payable."]
  -- CA:50119@RTC50119.1990136655
  | .ca50119 =>
    ["All amounts determined to be due by the board under Article 2 (commencing with Section 50113) are due and payable at the time they become final, and, if not paid when due and payable, a penalty of 10 percent of the amount determined to be due shall be added to the amount due and payable."]
  -- CA:55086@RTC55086.19924071
  | .ca55086 =>
    ["All amounts determined to be due by the board under Article 2 (commencing with Section 55061) are due and payable at the time they become final, and if not paid when due and payable, a penalty of 10 percent of the amount determined to be due shall be added to the amount due and payable."]
  -- CA:60355@RTC60355.199491217
  | .ca60355 =>
    ["All determinations made by the board under this chapter are due and payable at the time they become final. If they are not paid when due and payable, a penalty of 10 percent of the amount of the determination, exclusive of interest and penalties, shall be added thereto. Payment shall be made in the form of a remittance payable to the board and shall be filed with the board together with a copy of the notice of determination which the board shall furnish to the person for that purpose."]
  -- CA:7713@RTC7713.2000105312
  | .ca7713 =>
    ["All determinations made by the board under this chapter are due and payable at the time they become final. If they are not paid when due and payable, a penalty of 10 percent of the amount of the determination, exclusive of interest and penalties, shall be added thereto. Payments shall be made in the form of a remittance payable to the Controller and shall be filed with the board together with a copy of the notice of determination which the board shall furnish to the supplier for that purpose."]
  -- CA:8854@RTC8854.19547
  | .ca8854 =>
    ["All determinations made by the board under Articles 2 or 3 of this chapter are due and payable at the time they become final. If they are not paid when due and payable, a penalty of 10 percent of the amount of the determination, exclusive of interest and penalties, shall be added thereto."]
  -- CA:6565@RTC6565.194136
  | .ca6565 =>
    ["All determinations made by the board under Articles 2 or 3 of this chapter are due and payable at the time they become final. If they are not paid when due and payable, a penalty of 10 per cent of the amount of the determination, exclusive of interest and penalties, shall be added thereto."]
  -- CA:7715@RTC7715.2000105312
  | .ca7715 =>
    ["All payments received by the board from suppliers under this part shall be deposited by the board for the Controller in the State Treasury and appropriate advices of those payments shall be transmitted to the Controller by the board."]
  -- CA:7716@RTC7716.2000105312
  | .ca7716 =>
    ["The board shall notify the Controller of any and all determinations made pursuant to this chapter as well as the amounts self-determined under this part, and the Controller shall keep an appropriate record of all such matters."]
  -- CA:30281@RTC30281.200092317
  | .ca30281 =>
    ["(a) Any person who fails to pay any tax, except a tax determined by the board under Article 2 (commencing with Section 30201) or Article 3 (commencing with Section 30221), within the time required shall pay a penalty of 10 percent of the amount of the tax, in addition to the tax, plus interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the tax became due and payable until the date of payment.",
    "(b) Any person who fails to file a return in accordance with the due date set forth in Section 30181 or Section 30183, shall pay a penalty of 10 percent of the amount of the tax with respect to the period for which the return is required.",
    "(c) The penalties imposed by this section shall be limited to a maximum of 10 percent of the tax for which the return is required for any one return."]
  -- CA:32252@RTC32252.200092321
  | .ca32252 =>
    ["(a) Any taxpayer who fails to pay any tax to the state or any amount of tax required to be collected and paid to the state, except amounts of determinations made by the board under Article 2 (commencing with Section 32271) or Article 3 (commencing with Section 32291), within the time required shall pay a penalty of 10 percent of the amount of the tax, together with interest on that tax at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the tax became due and payable until the date of payment.",
    "(b) Any person who fails to file a return in accordance with the due dates set forth in Sections 32251, or the due date established by the board in accordance with Section 32251.5 shall pay a penalty of fifty dollars ($50).",
    "(c) The penalties imposed by this section shall be limited to either the fifty dollars ($50) provided in subdivision (b), or 10 percent of the tax provided in subdivision (a), whichever is greater."]
  -- CA:38451@RTC38451.202143235
  | .ca38451 =>
    ["(a) Subject to subdivision (c), a person who fails to pay any tax to the state or any amount of tax required to be collected and paid to the state, except amounts of determinations made by the California Department of Tax and Fee Administration under Articles 2 or 3 of this chapter, within the time required shall pay a penalty of 10 percent of the tax or amount of the tax, in addition to the tax or the amount of tax, plus interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5 from the date on which the tax or the amount of tax required to be collected became due and payable to the state until the date of payment.",
    "(b) Subject to subdivision (c), a person who fails to file a return in accordance with the due date set forth in Section 38401 or the due date established by the California Department of Tax and Fee Administration in accordance with Section 38404, shall pay a penalty of one hundred dollars ($100).",
    "(c) A person who is liable for the penalties described in this section shall pay either the penalty described in subdivision (a) or the penalty described in subdivision (b), whichever is greater."]
  -- CA:40101@RTC40101.200092330
  | .ca40101 =>
    ["(a) Any person who fails to pay any surcharge to the state or any amount of surcharge required to be collected and paid to the state, except amounts of determinations made by the board under Article 3 (commencing with Section 40071) or Article 4 (commencing with Section 40081), within the time required shall pay a penalty of 10 percent of the surcharge or amount of the surcharge, in addition to the surcharge or amount of surcharge, plus interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the surcharge or the amount of surcharge required to be collected became due and payable to the state until the date of payment.",
    "(b) Any person who fails to file a return in accordance with the due date set forth in Section 40061 shall pay a penalty of 10 percent of the amount of the surcharge with respect to the period for which the return is required.",
    "(c) The penalties imposed by this section shall be limited to a maximum of 10 percent of the surcharge for which the return is required for any one return."]
  -- CA:41095@RTC41095.202247458
  | .ca41095 =>
    ["(a) Any person who fails to pay any surcharge to the state or any amount of surcharge required to be collected and paid to the state, except amounts of determinations made by the department under Article 3 (commencing with Section 41070) or Article 4 (commencing with Section 41080), within the time required shall pay a penalty of 10 percent of the surcharge in addition to the surcharge or amount of surcharge, plus interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the surcharge or the amount of surcharge required to be collected became due and payable to the state until the date of payment.",
    "(b) Any person who fails to file a return in accordance with the due date set forth in Section 41052 or the due date established by the department in accordance with Section 41052.1, shall pay a penalty of 10 percent of the amount of the surcharge with respect to the period for which the return is required.",
    "(c) The penalties imposed by this section shall be limited to a maximum of 10 percent of the surcharge for which the return is required for any one return."]
  -- CA:43155@RTC43155.2026629
  | .ca43155 =>
    ["(a) Any person who fails to pay any tax, installment, or prepayment, except amounts of determinations made by the California Department of Tax and Fee Administration under Article 2 (commencing with Section 43201), within the time required shall pay a penalty of 10 percent of the tax, installment, or prepayment, plus interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the tax or the amount of tax required to be collected became due and payable to the state until the date of payment.",
    "(b) Any person who fails to file a return with the California Department of Tax and Fee Administration in accordance with this part within the time prescribed for the filing of a return shall pay a penalty of 10 percent of the amount of tax, exclusive of previously remitted installments.",
    "(c) The penalties imposed by this section shall be limited to a maximum of 10 percent of the taxes for which the return, installment, or prepayment is required for any one return, installment, or prepayment.",
    "(d) This section does not apply to a return or payment that becomes due on or after November 30, 2024, for any fee imposed pursuant to Section 25205.5 or former Section 25205.5.2 of the Health and Safety Code."]
  -- CA:45153@RTC45153.2001159186
  | .ca45153 =>
    ["(a) Any person who fails to pay any fee to the state or any amount of fee required to be paid to the state, except amounts of determinations made by the board under Article 2 (commencing with Section 45201), within the time required shall pay a penalty of 10 percent of the fee or amount of the fee in addition to the fee or amount of the fee, plus interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the fee or the amount of the fee required to be paid became due and payable to the state until the date of payment.",
    "(b) Any person who fails to file a return in accordance with the due date set forth in Section 45151, shall pay a penalty of 10 percent of the amount of the surcharge with respect to the period for which the return is required.",
    "(c) The penalties imposed by this section shall be limited to a maximum of 10 percent of the surcharge for which the return is required for any one return."]
  -- CA:46154@RTC46154.200092354
  | .ca46154 =>
    ["(a) Any person who fails to pay any fee to the state or any amount of fee required to be collected and paid to the state, except amounts of determinations made by the board under Article 2 (commencing with Section 46201) or Article 3 (commencing with Section 46251), within the time required shall pay a penalty of 10 percent of the fee or amount of fee, in addition to the fee or amount of fee, plus interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the fee or the amount of fee required to be collected became due and payable to the state until the date of payment.",
    "(b) Any feepayer who fails to file a return in accordance with the due date set forth in subdivision (a) of Section 46151 or the due date established by the board in accordance with Section 46152, shall pay a penalty of 10 percent of the amount of the fee with respect to the period for which the return is required.",
    "(c) The penalties imposed by this section shall be limited to a maximum of 10 percent of the fee for which the return is required for any one return."]
  -- CA:50112@RTC50112.200092360
  | .ca50112 =>
    ["(a) Any feepayer who fails to pay any fee to the state or any amount of fee required to be collected and paid to the state, except amounts of determinations made by the board under Article 2 (commencing with Section 50113) within the time required shall pay a penalty of 10 percent of the amount of the fee, together with interest on that fee at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the fee became due and payable until the date of payment.",
    "(b) Any feepayer who fails to file a return in accordance with the due date set forth in Section 50109 or the due date established by the board in accordance with Section 50110, shall pay a penalty of 10 percent of the amount of the fee with respect to the period for which the return is required.",
    "(c) The penalties imposed by this section shall be limited to a maximum of 10 percent of the fee for which the return is required for any one return."]
  -- CA:55042@RTC55042.200092367
  | .ca55042 =>
    ["(a) Any person who fails to pay any fee, except fees determined by the board under Article 2 (commencing with Section 55061), within the time required shall pay a penalty of 10 percent of the amount of the fee, together with interest on that fee at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the fee became due and payable until the date of payment.",
    "(b) Any person who fails to file a return within the time prescribed for filing the return shall pay a penalty of 10 percent of the amount of the fee with respect to the period for which the return is required.",
    "(c) The penalties imposed by this section shall be limited to a maximum of 10 percent of the fee for which the return is required for any one return."]
  -- CA:60207@RTC60207.200092373
  | .ca60207 =>
    ["(a) Any person who fails to pay the amount of tax shown to be due by that person’s return on or before the last day of the month following the reporting period to which it relates, shall pay a penalty of 10 percent of the tax, together with interest on that tax at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the tax became due and payable to the state until the date of payment.",
    "(b) Any person who fails to file a return in accordance with the due dates set forth in Article 1 (commencing with Section 60201) shall pay a penalty of 10 percent of the amount of taxes with respect to the period for which the return is required.",
    "(c) The penalties imposed by this section shall be limited to a maximum of 10 percent of the taxes for which the return is required for any one return."]
  -- CA:7655@RTC7655.20012518
  | .ca7655 =>
    ["(a) Any person who fails to pay the amount of tax shown to be due by his or her return on or before the last day of the month following the monthly period to which it relates shall pay a penalty of 10 percent of the tax, together with interest on that tax at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the tax became due and payable to the state until the date of payment.",
    "(b) Any supplier who fails to file a return in accordance with the due date set forth in Section 7651 shall pay a penalty of 10 percent of the amount of the tax, exclusive of prepayments, with respect to the period for which the return is required.",
    "(c) The penalties imposed by this section shall be limited to a maximum of 10 percent of the tax for which the return is required, exclusive of any prepayments, for any one return."]
  -- CA:8876@RTC8876.200092312
  | .ca8876 =>
    ["(a) Any user who fails to pay any tax, except taxes determined by the board under Article 2 (commencing with Section 8776) or Article 3 (commencing with Section 8801), within the time required shall pay a penalty of 10 percent of the amount of the tax, together with interest on that tax at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the tax became due and payable until the date of payment.",
    "(b) Any user who fails to file a return in accordance with the due date set forth in Section 8751 or the due date established by the board in accordance with Section 8755, shall pay a penalty of 10 percent of the amount of the tax with respect to the period for which the return is required.",
    "(c) The penalties imposed by this section shall be limited to a maximum of 10 percent of the tax for which the return is required for any one return."]
  -- CA:6591@RTC6591.1996108729
  | .ca6591 =>
    ["(a) Any person who fails to pay any tax to the state or any amount of tax required to be collected and paid to the state, except amounts of determinations made by the board under Article 2 (commencing with Section 6481) or Article 3 (commencing with Section 6511) of this chapter, within the time required shall pay a penalty of 10 percent of the tax or amount of the tax, in addition to the tax or amount of tax, plus interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date on which the tax or the amount of tax required to be collected became due and payable to the state until the date of payment.",
    "(b) Any person who fails to file a return in accordance with the due date set forth in Section 6451 or the due date established by the board in accordance with Section 6455, shall pay a penalty of 10 percent of the amount of taxes, exclusive of prepayments, with respect to the period for which the return is required.",
    "(c) The penalties imposed by this section shall be limited to a maximum of 10 percent of the taxes for which the return is required, exclusive of any prepayments, for any one return."]
  -- CA:43152.7@RTC43152.7.20247251
  | .ca43152x7 =>
    ["(a) (1) The generation and handling fee imposed pursuant to Sections 25205.5 and 25205.5.2 of the Health and Safety Code that is collected and administered under Section 43053 is due and payable in two equal installments, on or before the last day of November and the last day of February of each fiscal year.",
    "(2) Notwithstanding subparagraph (1), for waste generated in the 2022 calendar year, the generation and handling fee imposed pursuant to Sections 25205.5 and 25205.5.2 of the Health and Safety Code that is collected and administered under Section 43053 of this code is due and payable to the California Department of Tax and Fee Administration in two equal installments, on or before November 30, 2023, and February 28, 2024.",
    "(b) Every generator subject to the generation and handling fee imposed pursuant to Sections 25205.5 and 25205.5.2 of the Health and Safety Code shall file a fiscal year return, accompanying the second installment payment required pursuant to subdivision (a), in the form prescribed by the California Department of Tax and Fee Administration, and pay the proper amount of fee due. Returns shall be filed with the California Department of Tax and Fee Administration using electronic media and authenticated in a form or pursuant to methods as may be prescribed by the California Department of Tax and Fee Administration."]
  -- CA:43155.01@RTC43155.01.20266210
  | .ca43155x01 =>
    ["(a) (1) A person who fails to pay any generation and handling fee or installment required pursuant to Section 43152.7, except amounts of determinations made by the California Department of Tax and Fee Administration under Article 2 (commencing with Section 43201), within the time required shall pay a penalty, plus interest at the modified adjusted rate per month, or fraction of a month, established pursuant to Section 6591.5, from the date on which the fee or the amount of fee required to be collected became due and payable to the state until the date of payment, as follows:",
    "(A) For a delinquency period of 30 days or fewer from the date the installment or fee became due and payable, the penalty shall be 10 percent of the amount of the delinquent fee or installment not timely remitted.",
    "(B) For a delinquency period of at least 31 days, but not more than 60 days, from the date the installment or fee became due and payable, the penalty shall be 25 percent of the amount of the delinquent fee or installment not timely remitted.",
    "(C) For a delinquency period of at least 61 days, but not more than 90 days, from the date the installment or fee became due and payable, the penalty shall be 50 percent of the amount of the delinquent fee or installment not timely remitted.",
    "(D) For a delinquency period of 91 days or more from the date the installment or fee became due and payable, the penalty shall be 100 percent of the amount of the delinquent fee or installment not timely remitted.",
    "(2) The penalty imposed by this subdivision shall apply to every delinquent fee or installment.",
    "(b) A person who fails to file a generation and handling fee return required pursuant to Section 43152.7 shall pay a penalty based upon the length of the delinquency, as follows:",
    "(1) For a delinquency period of 30 days or fewer from the date the return became due, the penalty shall be 10 percent of the amount of the fee, exclusive of previously remitted installments.",
    "(2) For a delinquency period of at least 31 days, but not more than 60 days, from the date the return became due, the penalty shall be 25 percent of the amount of the fee, exclusive of previously remitted installments.",
    "(3) For a delinquency period of at least 61 days, but not more than 90 days, from the date the return became due, the penalty shall be 50 percent of the amount of the fee, exclusive of previously remitted installments.",
    "(4) For a delinquency period of 91 days or more from the date the return became due, the penalty shall be 100 percent of the amount of the fee, exclusive of previously remitted installments.",
    "(c) The sum of the penalties imposed pursuant to subdivisions (a) and (b) shall not exceed 100 percent of the total fee required pursuant to Section 25205.5 or former Section 25205.5.2 of the Health and Safety Code.",
    "(d) Notwithstanding any other limitation to the penalty amount imposed for any one installment, fee, or return specified in this part, the penalties imposed pursuant to this section shall be in addition to any other penalties imposed under this part.",
    "(e) This section shall only apply to a return or payment that becomes due on or after November 30, 2024, for any fee imposed pursuant to Section 25205.5 or former Section 25205.5.2 of the Health and Safety Code."]
end TaxLaw.StateProcedurePetitionForReviewLaw
