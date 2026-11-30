import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.StateProcedureFuelLienPriorityLaw
open Lean

inductive Code where
  | ca60441
  | ca60442
  | ca60443
  | ca60444
  | ca8991
  | ca8992
  | ca8993
  | ca8994
  | ca8995
  | ca11491
  | ca11492
  | ca11493
  | ca11494
  | ca19223
  | ca19224
  | ca19201
  | ca19202
  | ca32361
  | ca38521
  | ca38522
  | ca6736
  | ca6737
  | ca11495
  | ca19203
  | ca19204
  | ca19205
  | ca32362
  | ca38523
  | ca38524
  | ca6738
  | ca6739
  | ca11496
  | ca19206
  | ca19207
  | ca19208
  | ca19209
  | ca19226
  | ca30311
  | ca30312
  | ca30313
  | ca30314
  | ca32381
  | ca32382
  | ca32383
  | ca32384
  | ca40151
  | ca40152
  | ca40153
  | ca40154
  | ca41120
  | ca41121
  | ca41122
  | ca41123
  | ca43441
  | ca43442
  | ca43443
  | ca43444
  | ca45601
  | ca45602
  | ca45603
  | ca45604
  | ca46402
  | ca46403
  | ca46404
  | ca46405
  | ca50132
  | ca50133
  | ca50134
  | ca50135
  | ca55201
  | ca55202
  | ca55203
  | ca55204
  | ca60402
  | ca60403
  | ca60404
  | ca60405
  | ca7851
  | ca7852
  | ca7853
  | ca7854
  | ca8952
  | ca8953
  | ca8954
  | ca8955
  | ca11451
  | ca38502
  | ca6702
  | ca30315
  | ca32387
  | ca40155
  | ca41123x5
  | ca43444x2
  | ca45605
  | ca46406
  | ca50136
  | ca55205
  | ca60407
  | ca7855
  | ca8957
  | ca6703
  | ca11452
  | ca38503
  | ca11511
  | ca30355
  | ca32371
  | ca38551
  | ca43431
  | ca45551
  | ca46441
  | ca50128
  | ca55181
  | ca60461
  | ca60462x5
  | ca7891
  | ca9011
  | ca9012x5
  | ca6796
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .ca60441 => "60441"
  | .ca60442 => "60442"
  | .ca60443 => "60443"
  | .ca60444 => "60444"
  | .ca8991 => "8991"
  | .ca8992 => "8992"
  | .ca8993 => "8993"
  | .ca8994 => "8994"
  | .ca8995 => "8995"
  | .ca11491 => "11491"
  | .ca11492 => "11492"
  | .ca11493 => "11493"
  | .ca11494 => "11494"
  | .ca19223 => "19223"
  | .ca19224 => "19224"
  | .ca19201 => "19201"
  | .ca19202 => "19202"
  | .ca32361 => "32361"
  | .ca38521 => "38521"
  | .ca38522 => "38522"
  | .ca6736 => "6736"
  | .ca6737 => "6737"
  | .ca11495 => "11495"
  | .ca19203 => "19203"
  | .ca19204 => "19204"
  | .ca19205 => "19205"
  | .ca32362 => "32362"
  | .ca38523 => "38523"
  | .ca38524 => "38524"
  | .ca6738 => "6738"
  | .ca6739 => "6739"
  | .ca11496 => "11496"
  | .ca19206 => "19206"
  | .ca19207 => "19207"
  | .ca19208 => "19208"
  | .ca19209 => "19209"
  | .ca19226 => "19226"
  | .ca30311 => "30311"
  | .ca30312 => "30312"
  | .ca30313 => "30313"
  | .ca30314 => "30314"
  | .ca32381 => "32381"
  | .ca32382 => "32382"
  | .ca32383 => "32383"
  | .ca32384 => "32384"
  | .ca40151 => "40151"
  | .ca40152 => "40152"
  | .ca40153 => "40153"
  | .ca40154 => "40154"
  | .ca41120 => "41120"
  | .ca41121 => "41121"
  | .ca41122 => "41122"
  | .ca41123 => "41123"
  | .ca43441 => "43441"
  | .ca43442 => "43442"
  | .ca43443 => "43443"
  | .ca43444 => "43444"
  | .ca45601 => "45601"
  | .ca45602 => "45602"
  | .ca45603 => "45603"
  | .ca45604 => "45604"
  | .ca46402 => "46402"
  | .ca46403 => "46403"
  | .ca46404 => "46404"
  | .ca46405 => "46405"
  | .ca50132 => "50132"
  | .ca50133 => "50133"
  | .ca50134 => "50134"
  | .ca50135 => "50135"
  | .ca55201 => "55201"
  | .ca55202 => "55202"
  | .ca55203 => "55203"
  | .ca55204 => "55204"
  | .ca60402 => "60402"
  | .ca60403 => "60403"
  | .ca60404 => "60404"
  | .ca60405 => "60405"
  | .ca7851 => "7851"
  | .ca7852 => "7852"
  | .ca7853 => "7853"
  | .ca7854 => "7854"
  | .ca8952 => "8952"
  | .ca8953 => "8953"
  | .ca8954 => "8954"
  | .ca8955 => "8955"
  | .ca11451 => "11451"
  | .ca38502 => "38502"
  | .ca6702 => "6702"
  | .ca30315 => "30315"
  | .ca32387 => "32387"
  | .ca40155 => "40155"
  | .ca41123x5 => "41123.5"
  | .ca43444x2 => "43444.2"
  | .ca45605 => "45605"
  | .ca46406 => "46406"
  | .ca50136 => "50136"
  | .ca55205 => "55205"
  | .ca60407 => "60407"
  | .ca7855 => "7855"
  | .ca8957 => "8957"
  | .ca6703 => "6703"
  | .ca11452 => "11452"
  | .ca38503 => "38503"
  | .ca11511 => "11511"
  | .ca30355 => "30355"
  | .ca32371 => "32371"
  | .ca38551 => "38551"
  | .ca43431 => "43431"
  | .ca45551 => "45551"
  | .ca46441 => "46441"
  | .ca50128 => "50128"
  | .ca55181 => "55181"
  | .ca60461 => "60461"
  | .ca60462x5 => "60462.5"
  | .ca7891 => "7891"
  | .ca9011 => "9011"
  | .ca9012x5 => "9012.5"
  | .ca6796 => "6796"

def Code.words : Code → List String
  -- CA:60441@RTC60441.199555588
  | .ca60441 =>
    ["Notwithstanding Section 60445, the tax, interest, and penalties are a lien upon and have the effect of an execution duly levied against any qualified motor vehicle in which diesel fuel taxable under this part is used and against any personal property of the interstate user."]
  -- CA:60442@RTC60442.199491217
  | .ca60442 =>
    ["The lien arising under Section 60441 attaches at the time a qualified motor vehicle is operated in this state through the use of diesel fuel taxable under this part."]
  -- CA:60443@RTC60443.199491217
  | .ca60443 =>
    ["The lien arising under Section 60441 shall not be removed until the tax, interest, and penalties are paid or the qualified motor vehicle or other property subject to the lien is sold in payment thereof."]
  -- CA:60444@RTC60444.199491217
  | .ca60444 =>
    ["The lien arising under Section 60441 as to the tax and interest, but exclusive of penalties, upon personal property is paramount to all private liens or encumbrances of whatever character, and to the rights of any conditional vendor or any other holder of the legal title, in or to any qualified motor vehicle that is operated in this state through the use of diesel fuel taxable under this part."]
  -- CA:8991@RTC8991.1977481
  | .ca8991 =>
    ["Notwithstanding the provisions of Section 8996, the excise tax, interest, and penalties are a lien upon and have the effect of an execution duly levied against any motor vehicle in which fuel taxable under this part is used and against any personal property of the user."]
  -- CA:8992@RTC8992.1977481
  | .ca8992 =>
    ["The lien arising under Section 8991 attaches at the time a vehicle is operated in this state through the use of fuel taxable under this part."]
  -- CA:8993@RTC8993.1977481
  | .ca8993 =>
    ["The lien arising under Section 8991 shall not be removed until the excise tax, interest, and penalties are paid or the vehicle or other property subject to the lien is sold in payment thereof."]
  -- CA:8994@RTC8994.1977481
  | .ca8994 =>
    ["The lien arising under Section 8991 as to the tax and interest, but exclusive of penalties, upon personal property is paramount to all private liens or encumbrances of whatever character, and to the rights of any conditional vendor or any other holder of the legal title, in or to any motor vehicle which is operated in this state through the use of fuel taxable under this part."]
  -- CA:8995@RTC8995.1979260
  | .ca8995 =>
    ["The Department of Motor Vehicles may transfer the registered ownership of any motor vehicle using fuel taxable under this part only after a certificate of excise tax clearance has been issued by the board. The certificate may be issued after the payment of all amounts due under this part, according to the records of the board as of the date of the certificate, or after the payment of the amounts is secured to the satisfaction of the board.",
    "An excise tax clearance certificate shall not be required to transfer the registered ownership of a passenger vehicle as defined in Section 465 of the Vehicle Code."]
  -- CA:11491@RTC11491.1947860
  | .ca11491 =>
    ["The tax, together with the interest and penalties thereon, constitutes a lien upon, and has the effect of an execution duly levied against, all private cars and other personal property, belonging to or owned by the person against whom the tax is levied, and a lien upon all real property of said person as provided in Section 11495."]
  -- CA:11492@RTC11492.19829392
  | .ca11492 =>
    ["The lien upon personal property created by this part attaches as of 12:01 a.m. on the first day of January of each year with respect to taxes, together with the interest and penalties thereon, to be levied during the year."]
  -- CA:11493@RTC11493.1947860
  | .ca11493 =>
    ["The lien upon personal property shall not be removed until the tax, interest, and penalties are paid, or the property subject to the lien is sold in payment of the tax, interest, and penalties."]
  -- CA:11494@RTC11494.1947860
  | .ca11494 =>
    ["The lien upon personal property is paramount to all private liens or encumbrances of whatever character, and to the rights of any conditional vendor or other holder of the legal title, in or to any private car assessed under this part."]
  -- CA:19223@RTC19223.19933126
  | .ca19223 =>
    ["Upon recordation or filing of a notice of state tax lien pursuant to Section 7171 of the Government Code by the Franchise Tax Board for any taxes due from the grantor of a trust on income of the trust which is taxable to the grantor under Part 10 (commencing with Section 17001), and upon its giving notice of the recording or filing pursuant to Section 7171 of the Government Code to the fiduciary of the trust, or in case there is more than one fiduciary to any one of the fiduciaries, the amount of the taxes constitutes a lien upon all the real or personal property of the trust in the county owned by the trust or afterwards and before the lien expires acquired by the trust. The lien has the force, effect, and priority of a lien created pursuant to Section 19221."]
  -- CA:19224@RTC19224.19933126
  | .ca19224 =>
    ["The notice required to be given by Section 19223 may be served upon the fiduciary personally, or by mail; if by mail, service shall be made pursuant to Section 1013 of the Code of Civil Procedure and shall be addressed to the fiduciary at his or her address as it appears in the records of the Franchise Tax Board."]
  -- CA:19201@RTC19201.201636624
  | .ca19201 =>
    ["If any amount due under Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or any amount that may be collected by the Franchise Tax Board as though it were a tax, is not paid, the Franchise Tax Board may file in the Office of the Clerk of the Court of Sacramento County, or any other county, a certificate specifying the amount due, the name and last known address of the taxpayer liable for the amount due, and the fact that the Franchise Tax Board has complied with all provisions of the law in the computation and levy of the amount due, and a request that judgment be entered against the taxpayer in the amount set forth in the certificate."]
  -- CA:19202@RTC19202.201636625
  | .ca19202 =>
    ["The clerk of the court immediately upon the filing of the certificate shall enter a judgment for the people of the State of California against the taxpayer in the amount set forth in the certificate. The clerk of the court may file the judgment in a loose-leaf book entitled “Personal Income Tax Judgments” or “Bank and Corporation Tax Judgments,” as appropriate."]
  -- CA:32361@RTC32361.19551842
  | .ca32361 =>
    ["Whenever any tax, interest, or penalty is not paid when due, the board may file in the office of the County Clerk of Sacramento County or any other county a certificate specifying the amount of the tax, interest, and penalty due, the name and last known address of the taxpayer liable for it, that the board has complied with all the provisions of this part in relation to the computation and levy of the tax, and requesting that judgment be entered against the taxpayer in the amount of the tax, interest, and penalty set forth in the certificate. The county clerk immediately upon the filing of the certificate shall enter a judgment for the people of the State of California against the taxpayer in the amount of the tax, interest, and penalty set forth in the certificate. The judgment may be filed by the county clerk in a loose-leaf book entitled “Special Judgment for State Excise Tax.”"]
  -- CA:38521@RTC38521.1976176
  | .ca38521 =>
    ["If any amount required to be paid to the state under this part is not paid when due, the board may within three years after the amount is due file in the office of the County Clerk of Sacramento County, or any county, a certificate specifying the amount required to be paid, interest and penalty due, the name and address as it appears on the records of the board of the person liable, the compliance of the board with this part in relation to the determination of the amount required to be paid, and a request that judgment be entered against the person in the amount required to be paid, together with interest and penalty as set forth in the certificate."]
  -- CA:38522@RTC38522.1976176
  | .ca38522 =>
    ["The county clerk immediately upon the filing of the certificate shall enter a judgment for the people of the State of California against the person in the amount required to be paid, together with interest and penalty as set forth in this certificate. The county clerk may file the judgment in a looseleaf book entitled, “Special Judgments for State Timber Yield Tax.”"]
  -- CA:6736@RTC6736.200329642.5
  | .ca6736 =>
    ["If any amount required to be paid to the state under this part is not paid when due, the board may, within 10 years after the amount is due, file in the office of the Clerk of the Superior Court of Sacramento County, or any county, a certificate specifying the amount required to be paid, interest and penalty due, the name and address as it appears on the records of the board of the person liable, the compliance of the board with this part in relation to the determination of the amount required to be paid, and a request that judgment be entered against the person in the amount required to be paid, together with interest and penalty as set forth in the certificate."]
  -- CA:6737@RTC6737.200329642.7
  | .ca6737 =>
    ["The clerk of the court immediately upon the filing of the certificate shall enter a judgment for the people of the State of California against the person in the amount required to be paid, together with interest and penalty as set forth in this certificate. The clerk of the court may file the judgment in a loose-leaf book entitled, “Special Judgments for State Retail Sales or Use Tax.”"]
  -- CA:11495@RTC11495.197454
  | .ca11495 =>
    ["If any amount required to be paid to the state under this part is not paid when due, the board may within four years after the amount is due file for record in the office of any county recorder a certificate specifying the amount, interest, and penalty due, the name and address as it appears on the records of the board of the person liable for the same, and the fact that the board has complied with all provisions of this part in the determination of the amount required to be paid. From the time of the filing for record, the amount required to be paid together with interest and penalty constitutes a lien upon all real property in the county owned by the person or afterwards and before the lien expires acquired by him. The lien has the force, effect, and priority of a judgment lien and shall continue for 10 years from the time of the filing of the certificate unless sooner released or otherwise discharged. The lien may, within 10 years from the date of the filing of the certificate or within 10 years from the date of the last extension of the lien in the manner herein provided, be extended by filing for record a new certificate in the office of the county recorder of any county and from the time of such filing the lien shall be extended to the real property in such county for 10 years unless sooner released or otherwise discharged."]
  -- CA:19203@RTC19203.19933126
  | .ca19203 =>
    ["An abstract or a copy of the judgment may be recorded with the county recorder of any county. From the time of the recording, the amount set forth constitutes a lien upon all real property of the taxpayer in the county, owned by the taxpayer or afterward and before the lien expires acquired by the taxpayer. Such lien has the force, effect, and priority of a judgment lien and continues for 10 years from the date of the recording unless sooner released or otherwise discharged."]
  -- CA:19204@RTC19204.19933126
  | .ca19204 =>
    ["Within 10 years from the date of the recording or within 10 years from the date of the last extension of the lien in the manner provided in this section, the lien may be extended by recording in the office of the county recorder of any county an abstract or copy of the judgment. From the time of the recording the lien extends to the property in the county for 10 years unless sooner released or otherwise discharged."]
  -- CA:19205@RTC19205.19933126
  | .ca19205 =>
    ["Execution shall issue upon the judgment upon request of the Franchise Tax Board in the same manner as execution may issue upon other judgments, and sales shall be held under the execution as prescribed in the Code of Civil Procedure."]
  -- CA:32362@RTC32362.1965690
  | .ca32362 =>
    ["An abstract or copy of the judgment entered under Section 32361 may be recorded with the county recorder of any county, and from the time of such recording, the amount of the taxes, interest, and penalty set forth in the judgment shall constitute a lien upon all the real property owned by the taxpayer in the county or which he may acquire afterwards and before the lien expires, which lien shall have the force, effect, and priority of a judgment lien and shall continue for 10 years from the time of the recording of the abstract unless sooner released or otherwise discharged. The lien may, within 10 years from the date of the recording of the abstract or within 10 years from the date of the last extension of the lien, be extended by recording a new abstract in the office of the county recorder of any county and from the time of such recording, the lien shall be extended to the real property in such county for 10 years unless sooner released or otherwise discharged. Execution shall issue upon such a judgment upon the request of the board in the same manner as execution may issue upon other judgments, and sales shall be held under the execution as prescribed in the Code of Civil Procedure. In all proceedings under this section the board shall act on behalf of the people of the State of California."]
  -- CA:38523@RTC38523.1976176
  | .ca38523 =>
    ["An abstract of the judgment or a copy may be filed for record with the county recorder of any county. From the time of the filing the amount required to be paid together with interest and penalty set forth constitutes a lien upon all the real property in the county owned by the person liable or afterward and before the lien expires acquired by him. The lien has the force, effect, and priority of a judgment lien and shall continue for 10 years from the date of the judgment so entered by the county clerk unless sooner released or otherwise discharged. The lien may within 10 years from the date of the judgment or within 10 years from the date of the last extension of the lien in the manner herein provided, be extended by filing for record in the office of the county recorder of any county an abstract or copy of the judgment and from the time of such filing the lien shall be extended to the real property in such county for 10 years unless sooner released or otherwise discharged."]
  -- CA:38524@RTC38524.1976176
  | .ca38524 =>
    ["Execution shall issue upon the judgment upon request of the board in the same manner as execution may issue upon other judgments, and sales shall be held under such execution as prescribed in the Code of Civil Procedure."]
  -- CA:6738@RTC6738.200329642.9
  | .ca6738 =>
    ["An abstract of the judgment or a copy of the judgment may be filed for record with the county recorder of any county. From the time of the filing, the amount required to be paid, together with the interest and penalty set forth constitutes a lien upon all the real property in the county owned by the person liable until the lien acquired by that person expires. The lien has the force, effect, and priority of a judgment lien and shall continue for 10 years from the date of the judgment so entered by the clerk of the court unless sooner released or otherwise discharged. The lien may, within 10 years from the date of the judgment, or within 10 years from the date of the last extension of the lien, be extended by filing for record in the office of the county recorder of any county an abstract or copy of the judgment. From the time of filing the lien shall be extended to the property in the county for 10 years unless sooner released or otherwise discharged."]
  -- CA:6739@RTC6739.194136
  | .ca6739 =>
    ["Execution shall issue upon the judgment upon request of the board in the same manner as execution may issue upon other judgments, and sales shall be held under such execution as prescribed in the Code of Civil Procedure."]
  -- CA:11496@RTC11496.1947860
  | .ca11496 =>
    ["The board may at any time release all or any portion of the property subject to any lien provided for in this part from the lien or subordinate the lien to other liens and encumbrances if it determines that the amount, interest, and penalties are sufficiently secured by a lien on other property or that the release or subordination of the lien will not jeopardize the collection of the amount, interest, and penalties."]
  -- CA:19206@RTC19206.19933126
  | .ca19206 =>
    ["The Franchise Tax Board may, at any time, release all or any portion of the property subject to any lien provided for in this article from the lien or subordinate the lien to other liens if it determines that the taxes are sufficiently secured by a lien on other property of the taxpayer or that the release or subordination of the lien will not endanger or jeopardize the collection of the taxes."]
  -- CA:19207@RTC19207.19933126
  | .ca19207 =>
    ["The Franchise Tax Board may release any lien imposed under Section 19203 or 19204 if it finds that the liability represented by the lien, including any interest accrued thereon, is legally unenforceable."]
  -- CA:19208@RTC19208.19933126
  | .ca19208 =>
    ["A certificate by the Franchise Tax Board to the effect that any property has been released from a lien or that the lien has been subordinated to other liens is conclusive evidence that the property has been released or that the lien has been subordinated as provided in the certificate."]
  -- CA:19209@RTC19209.19933126
  | .ca19209 =>
    ["If the Franchise Tax Board records a certificate of release pursuant to Section 19206 or 19207, the cost of recording is an obligation of the taxpayer and may be collected from the taxpayer in any manner provided in this part for the collection of the tax."]
  -- CA:19226@RTC19226.199993121
  | .ca19226 =>
    ["(a) At the request of the owner whose property is subject to any lien under Section 19221, the Franchise Tax Board shall issue a release of lien from that property if the owner is not the person whose unsatisfied liability gave rise to the lien and the owner does either of the following:",
    "(1) Deposits with the Franchise Tax Board an amount of money equal to the value of the interest of the state (as determined by the Franchise Tax Board) in the property.",
    "(2) Furnishes a bond acceptable to the Franchise Tax Board in a like amount.",
    "(b) The Franchise Tax Board shall refund the amount so deposited, pay interest at the overpayment rate under Section 19521, and release the bond, to the extent the Franchise Tax Board determines that either of the following apply:",
    "(1) The unsatisfied liability giving rise to the lien can be satisfied from a source other than the property for which the deposit or bond is made.",
    "(2) The value of the interest of the state in the property is less than the Franchise Tax Board’s prior determination of the value.",
    "(c) If no request is made under subdivision (d), within the period prescribed, the Franchise Tax Board shall do both of the following within 60 days after the expiration of the period:",
    "(1) Apply the amount deposited or collected on the bond, to the extent necessary to satisfy the unsatisfied liability secured by the lien.",
    "(2) Refund (with interest at the overpayment rate under Section 19521) any portion of the amount deposited which is not used to satisfy the liability.",
    "(d) If a release is issued pursuant to this section, the owner may, within 60 days after the day on which the release is issued, request the Franchise Tax Board as provided under subdivision (f) to determine whether the value of the interest of the state (if any) is less than the Franchise Tax Board’s prior determination of the value. No other action may be brought by the owner for a determination.",
    "(e) This section shall not limit the circumstances in which the Franchise Tax Board may release a lien under any circumstances to facilitate the collection of the tax liability or, if that release is in the best interest of the taxpayer and the state, take any action associated with the release of that lien it deems appropriate.",
    "(f) The Taxpayers’ Rights Advocate shall establish procedures for an independent departmental administrative review for requests made under subdivision (d). This administrative review shall not be subject to Chapter 4.5 (commencing with Section 11400) of Part 1 of Division 3 of the Government Code. If the administrative review determines that the Franchise Tax Board’s previous determination of the value of the interest of the state in the property for purposes of this section exceeds the actual value of the state’s interest, the board shall provide a refund of the amount deposited and a release of the bond, to the extent that the aggregate of the amounts thereof exceeds the value so determined. In the case of a refund issued pursuant to this subdivision, interest shall be allowed at the rate prescribed for overpayments from the date the Franchise Tax Board receives the amount to the date of refund.",
    "(g) This section shall be operative on the effective date of the act adding this section."]
  -- CA:30311@RTC30311.198060052
  | .ca30311 =>
    ["If any person is delinquent in the payment of the amount required to be paid by him or in the event a determination has been made against him which remains unpaid, the board may, not later than three years after the payment became delinquent, or within 10 years after the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, give notice thereof personally or by first-class mail to all persons, including any officer or department of the state or any political subdivision or agency of the state, having in their possession or under their control any credits or other personal property belonging to the delinquent, or person against whom a determination has been made which remains unpaid, or owing any debts to the delinquent or such person. In the case of any state officer, department or agency, the notice shall be given to such officer, department or agency prior to the time it presents the claim of the delinquent taxpayer to the State Controller."]
  -- CA:30312@RTC30312.19591040
  | .ca30312 =>
    ["After receiving the notice the persons so notified shall neither transfer nor make any other disposition of the credits, other personal property, or debts in their possession or under their control at the time they receive the notice until the board consents to a transfer or disposition or until 60 days elapse after the receipt of the notice, whichever period expires the earlier."]
  -- CA:30313@RTC30313.1972103
  | .ca30313 =>
    ["All persons so notified shall forthwith after receipt of the notice advise the board of all such credits, other personal property, or debts in their possession, under their control, or owing by them. If such notice seeks to prevent the transfer or other disposition of the deposit in a bank or other credits or personal property in the possession or under the control of a bank, the notice to be effective shall state the amount, interest and penalty due from the person and shall be delivered or mailed to the branch or office of such bank at which such deposit is carried or at which such credits or personal property is held. Notwithstanding any other provision, with respect to a deposit in a bank or other credits or personal property in the possession or under the control of a bank, the notice shall only be effective with respect to an amount not in excess of two times the amount, interest and penalty due from the person."]
  -- CA:30314@RTC30314.19591040
  | .ca30314 =>
    ["If, during the effective period of the notice to withhold, any person so notified makes any transfer or disposition of the property or debts required to be withheld hereunder, to the extent of the value of the property or the amount of the debts thus transferred or paid he shall be liable to the State for any indebtedness due under this part from the person with respect to whose obligation the notice was given if solely by reason of such transfer or disposition the State is unable to recover the indebtedness of the person with respect to whose obligation the notice was given."]
  -- CA:32381@RTC32381.198060061
  | .ca32381 =>
    ["If any taxpayer is delinquent in the payment of any obligations imposed by this part, or in the event a determination has been made against such a taxpayer which remains unpaid, the board may, not later than three years after the payment becomes delinquent, or within 10 years after the last recording of an abstract or copy of judgment under Section 32362 or the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, give notice thereof, personally or by first-class mail to all persons, including any officer or department of the state or any political subdivision or agency of the state, having in their possession or under their control any credits or other personal property belonging to the taxpayer, or owing any debts to the taxpayer. In the case of any state officer, department, or agency, the notice shall be given to such officer, department, or agency prior to the time it presents the claim of the delinquent taxpayer to the State Controller."]
  -- CA:32382@RTC32382.19631397
  | .ca32382 =>
    ["After receiving the notice the person so notified shall neither transfer nor make any other disposition of the credits, other personal property, or debts in their possession or under their control at the time they receive the notice until the board consents to a transfer or disposition or until 60 days elapse after the receipt of the notice, whichever period expires the earlier."]
  -- CA:32383@RTC32383.1972103
  | .ca32383 =>
    ["All persons so notified shall forthwith after receipt of the notice advise the board of all credits, other personal property, or debts in their possession, under their control, or owing by them. If such notice seeks to prevent the transfer or other disposition of a deposit in a bank or other credits or personal property in the possession or under the control of a bank, the notice to be effective shall state the amount, interest and penalty due from the person and shall be delivered or mailed to the branch or office of such bank at which such deposit is carried or at which such credits or personal property is held. Notwithstanding any other provision, with respect to a deposit in a bank or other credits or personal property in the possession or under the control of a bank, the notice shall only be effective with respect to an amount not in excess of two times the amount, interest and penalty due from the person."]
  -- CA:32384@RTC32384.19631397
  | .ca32384 =>
    ["If, during the effective period of the notice to withhold, any person so notified makes any transfer or disposition of the property or debts required to be withheld, to the extent of the value of the property or the amount of the debts thus transferred or paid he shall be liable to the State for any indebtedness due under this part from the person with respect to whose obligation the notice was given if solely by reason of such transfer or disposition the State is unable to recover the indebtedness of the person with respect to whose obligation the notice was given."]
  -- CA:40151@RTC40151.1978827
  | .ca40151 =>
    ["If any person is delinquent in the payment of the amount required to be paid by him or in the event a determination has been made against him which remains unpaid, the board may, not later than five years after the payment became delinquent, give notice thereof personally or by first-class mail to all persons, including any officer or department of the state or any political subdivision or agency of the state, having in their possession or under their control any credits or other personal property belonging to the delinquent, or person against whom a determination has been made which remains unpaid, or owing any debts to the delinquent or such person. In the case of any state officer, department or agency, the notice shall be given to such officer, department or agency prior to the time it presents the claim of the delinquent to the State Controller."]
  -- CA:40152@RTC40152.1974991
  | .ca40152 =>
    ["After receiving the notice the person so notified shall neither transfer nor make any other disposition of the credits, other personal property, or debts in their possession or under their control at the time they receive the notice until the board consents to a transfer or disposition or until 60 days elapse after the receipt of the notice, whichever period expires the earlier."]
  -- CA:40153@RTC40153.1974991
  | .ca40153 =>
    ["All persons so notified shall forthwith after receipt of the notice advise the board of all such credits, other personal property, or debts in their possession, under their control, or owing by them. If such notice seeks to prevent the transfer or other disposition of a deposit in a bank or other credits or personal property in the possession or under the control of a bank, the notice to be effective shall state the amount, interest and penalty due from the person and shall be delivered or mailed to the branch or office of such bank at which such deposit is carried or at which such credits or personal property is held. Notwithstanding any other provision, with respect to a deposit in a bank or other credits or personal property in the possession or under the control of a bank, the notice shall only be effective with respect to an amount not in excess of two times the amount, interest and penalty due from the person."]
  -- CA:40154@RTC40154.1974991
  | .ca40154 =>
    ["If, during the effective period of the notice to withhold, any person so notified makes any transfer or disposition of the property or debts required to be withheld hereunder, to the extent of the value of the property or the amount of the debts thus transferred or paid he shall be liable to the state for any indebtedness due under this part from the person with respect to whose obligation the notice was given if solely by reason of such transfer or disposition the state is unable to recover the indebtedness of the person with respect to whose obligation the notice was given."]
  -- CA:41120@RTC41120.2021432116
  | .ca41120 =>
    ["If any person is delinquent in the payment of the amount required to be paid by that person or if a determination has been made against that person that remains unpaid, the department may, not later than five years after the payment became delinquent, give notice thereof personally or by first-class mail to all persons, including any officer or department of the state or any political subdivision or agency of the state, having in their possession or under their control any credits or other personal property belonging to the delinquent, or any person against whom a determination has been made that remains unpaid or owing any debts to the delinquent or that person. In the case of any state officer, department, or agency, the notice shall be given to that officer, department, or agency prior to the time it presents the claim of the delinquent to the Controller."]
  -- CA:41121@RTC41121.2021432117
  | .ca41121 =>
    ["After receiving the notice the person so notified shall neither transfer nor make any other disposition of the credits, other personal property, or debts in their possession or under their control at the time they receive the notice until the department consents to a transfer or disposition or until 60 days elapse after the receipt of the notice, whichever period expires the earlier."]
  -- CA:41122@RTC41122.2021432118
  | .ca41122 =>
    ["All persons so notified shall forthwith after receipt of the notice advise the department of all credits, other personal property, or debts in their possession, under their control, or owing by them. If the notice seeks to prevent the transfer or other disposition of a deposit in a bank or other credits or personal property in the possession or under the control of a bank, the notice to be effective shall state the amount, interest, and penalty due from the person and shall be delivered or mailed to the branch or office of the bank at which the deposit is carried or at which the credits or personal property is held. Notwithstanding any other provision, with respect to a deposit in a bank or other credits or personal property in the possession or under the control of a bank, the notice shall only be effective with respect to an amount not in excess of two times the amount, interest, and penalty due from the person."]
  -- CA:41123@RTC41123.1976443
  | .ca41123 =>
    ["If, during the effective period of the notice to withhold, any person so notified makes any transfer or disposition of the property or debts required to be withheld hereunder, to the extent of the value of the property or the amount of the debts thus transferred or paid he shall be liable to the state for any indebtedness due under this part from the person with respect to whose obligation the notice was given if solely by reason of such transfer or disposition the state is unable to recover the indebtedness of the person with respect to whose obligation the notice was given."]
  -- CA:43441@RTC43441.19817563
  | .ca43441 =>
    ["If any taxpayer is delinquent in the payment of any obligations imposed by this part, or in the event a determination has been made against such a taxpayer which remains unpaid, the board may, not later than three years after the payment becomes delinquent, or within 10 years after the last recording of an abstract or copy of judgment under Section 43412 or the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, give notice thereof, personally or by first-class mail to all persons, including any officer or department of the state or any political subdivision or agency of the state, having in their possession or under their control any credits or other personal property belonging to the taxpayer, or owing any debts to the taxpayer. In the case of any state officer, department, or agency, the notice shall be given to such officer, department, or agency prior to the time it presents the claim of the delinquent taxpayer to the Controller."]
  -- CA:43442@RTC43442.19817563
  | .ca43442 =>
    ["After receiving the notice the person so notified shall neither transfer nor make any other disposition of the credits, other personal property, or debts in their possession or under their control at the time they receive the notice until the board consents to a transfer or disposition or until 60 days elapse after the receipt of the notice, whichever period expires first."]
  -- CA:43443@RTC43443.198249638
  | .ca43443 =>
    ["All persons so notified shall immediately, after receipt of the notice, advise the board of all credits, other personal property, or debts in their possession, under their control, or owing by them. If the notice seeks to prevent the transfer or other disposition of a deposit in a bank or other credits or personal property in the possession or under the control of a bank, the notice, to be effective, shall state the amount, interest, and penalty due from the person and shall be delivered or mailed to the branch or office of the bank at which the deposit is carried or at which the credits or personal property is held. Notwithstanding any other provision, with respect to a deposit in a bank or other credits or personal property in the possession or under the control of a bank, the notice shall only be effective with respect to an amount not in excess of the amount, interest, and penalty due from the person."]
  -- CA:43444@RTC43444.19817563
  | .ca43444 =>
    ["If, during the effective period of the notice to withhold, any person so notified makes any transfer or disposition of the property or debts required to be withheld, to the extent of the value of the property or the amount of the debts thus transferred or paid, he or she shall be liable to the state for any indebtedness due under this part from the person with respect to whose obligation the notice was given, if solely by reason of such transfer or disposition, the state is unable to recover the indebtedness of the person with respect to whose obligation the notice was given."]
  -- CA:45601@RTC45601.198713196
  | .ca45601 =>
    ["If any fee payer is delinquent in the payment of any obligation imposed by this part, or if any determination has been made against a fee payer which remains unpaid, the board may, not later than three years after the payment becomes delinquent, or the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, give notice thereof, personally or by first-class mail, to all persons, including any officer or department of the state or any political subdivision or agency of the state, having in their possession or under their control any credits or other personal property belonging to the fee payer, or owing any debts to the fee payer. In the case of any state officer, department, or agency, the notice shall be given to the officer, department, or agency prior to the time it presents the claim of the delinquent fee payer to the Controller."]
  -- CA:45602@RTC45602.198713196
  | .ca45602 =>
    ["After receiving the notice, the persons so notified shall not transfer or make any other disposition of the credits, other personal property, or debts in their possession or under their control at the time they receive the notice until the board consents to a transfer or disposition or until 60 days after the receipt of the notice, whichever occurs first."]
  -- CA:45603@RTC45603.198713196
  | .ca45603 =>
    ["All persons so notified shall immediately, after receipt of the notice, advise the board of all credits, other personal property, or debts in their possession, under their control, or owing by them. If the notice seeks to prevent the transfer or other disposition of a deposit in a bank or other credits or personal property in the possession or under the control of a bank, the notice, to be effective, shall state the amount, interest, and penalty due from the person and shall be delivered or mailed to the branch or office of the bank at which the deposit is carried or mailed to the branch or office of the bank at which the deposit is carried or at which the credits or personal property are held. Notwithstanding any other provision of law, with respect to a deposit in a bank or other credits or personal property in the possession or under the control of a bank, the notice shall only be effective with respect to an amount not in excess of the amount, interest, and penalty due from the person."]
  -- CA:45604@RTC45604.198713196
  | .ca45604 =>
    ["If, during the effective period of the notice to withhold, any person so notified makes any transfer or disposition of the property or debts required to be withheld, to the extent of the value of the property or the amount of the debts thus transferred or paid, he or she shall be liable to the state for any indebtedness due under this part from the person with respect to whose obligation the notice was given, if solely by reason of that transfer or disposition, the state is unable to recover the indebtedness of the person with respect to whose obligation the notice was given."]
  -- CA:46402@RTC46402.19913006
  | .ca46402 =>
    ["If any feepayer is delinquent in the payment of any obligations imposed by this part, or in the event a determination has been made against the feepayer which remains unpaid, the board may, not later than three years after the payment becomes delinquent, or the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, give notice thereof, personally or by first-class mail, to all persons, including any officer or department of the state or any political subdivision or agency of the state, having in their possession or under their control any credits or other personal property belonging to the feepayer, or owing any debts to the feepayer. In the case of any state officer, department, or agency, the notice shall be given to the officer, department, or agency prior to the time it presents the claim of the delinquent taxpayer to the Controller."]
  -- CA:46403@RTC46403.19913006
  | .ca46403 =>
    ["After receiving the notice, the person so notified shall neither transfer nor make any other disposition of the credits, other personal property, or debts in their possession or under their control at the time they receive the notice until the board consents to a transfer or disposition or until 60 days elapse after the receipt of the notice, whichever period expires first."]
  -- CA:46404@RTC46404.19913006
  | .ca46404 =>
    ["All persons so notified shall immediately, after receipt of the notice, advise the board of all credits, other personal property, or debts in their possession, under their control, or owing by them. If the notice seeks to prevent the transfer or other disposition of a deposit in a bank or other credits or personal property in the possession or under the control of a bank, the notice, to be effective, shall state the amount, interest, and penalty due from the person and shall be delivered or mailed to the branch or office of the bank at which the deposit is carried at which the credits or personal property is held. Notwithstanding any other provision, with respect to a deposit in a bank or other credits or personal property in the possession or under the control of a bank, the notice shall only be effective with respect to an amount not in excess of the amount, interest, and penalty due from the person."]
  -- CA:46405@RTC46405.19913006
  | .ca46405 =>
    ["If, during the effective period of the notice to withhold, any person so notified makes any transfer or disposition of the property or debts required to be withheld, to the extent of the value of the property or the amount of the debts thus transferred or paid, he or she shall be liable to the state for any indebtedness due under this part from the person with respect to whose obligation the notice was given, if solely by reason of that transfer or disposition, the state is unable to recover the indebtedness of the person with respect to whose obligation the notice was given."]
  -- CA:50132@RTC50132.1990136664
  | .ca50132 =>
    ["If any fee payer is delinquent in the payment of any obligation imposed by this part, or if any determination has been made against a fee payer which remains unpaid, the board may, not later than three years after the payment becomes delinquent, or the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, give notice thereof, personally or by first-class mail, to all persons, including any officer or department of the state or any political subdivision or agency of the state, having in their possession or under their control any credits or other personal property belonging to the fee payer, or owing any debts to the fee payer. In the case of any state officer, department, or agency, the notice shall be given to the officer, department, or agency prior to the time it presents the claim of the delinquent fee payer to the Controller."]
  -- CA:50133@RTC50133.198914426
  | .ca50133 =>
    ["After receiving the notice specified in Section 50132, the persons so notified shall not transfer or make any other disposition of the credits, other personal property, or debts in their possession or under their control at the time they receive the notice until the board consents to a transfer or disposition or until 60 days after the receipt of the notice, whichever occurs first."]
  -- CA:50134@RTC50134.1990136665
  | .ca50134 =>
    ["All persons notified pursuant to Section 50132 shall immediately, after receipt of the notice, advise the board of all credits, other personal property, or debts in their possession, under their control, or owing by them. If the notice seeks to prevent the transfer or other disposition of a deposit in a bank or other credits or personal property in the possession or under the control of a bank, the notice, to be effective, shall state the amount, interest, and penalty due from the person and shall be delivered or mailed to the branch or office of the bank at which the deposit is carried or at which the credits or personal property are held. Notwithstanding any other provision of law, with respect to a deposit in a bank or other credits or personal property in the possession or under the control of a bank, the notice shall only be effective with respect to an amount not in excess of the amount, interest, and penalty due from the person."]
  -- CA:50135@RTC50135.198914426
  | .ca50135 =>
    ["If, during the effective period of the notice to withhold, given pursuant to Section 50132, any person so notified makes any transfer or disposition of the property or debts required to be withheld, to the extent of the value of the property or the amount of the debts thus transferred or paid, the person is liable to the state for any indebtedness due under this part from the fee payer with respect to whose obligation the notice was given, if solely because of that transfer or disposition, the state is unable to recover the indebtedness of the person with respect to whose obligation the notice was given."]
  -- CA:55201@RTC55201.19924071
  | .ca55201 =>
    ["If any feepayer is delinquent in the payment of any obligation imposed by this part, or if any determination has been made against a feepayer which remains unpaid, the board may, not later than three years after the payment becomes delinquent, or within 10 years after the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, give notice thereof, personally or by first-class mail, to all persons, including any officer or department of the state or any political subdivision or agency of the state, having in their possession or under their control any credits or other personal property belonging to the feepayer, or owing any debts to the feepayer. In the case of any state officer, department, or agency, the notice shall be given to the officer, department, or agency prior to the time it presents the claim of the delinquent feepayer to the Controller."]
  -- CA:55202@RTC55202.19924071
  | .ca55202 =>
    ["After receiving the notice, the persons so notified shall not transfer or make any other disposition of the credits, other personal property, or debts in their possession or under their control at the time they receive the notice until the board consents to a transfer or disposition or until 60 days after the receipt of the notice, whichever occurs first."]
  -- CA:55203@RTC55203.1992129542.7
  | .ca55203 =>
    ["All persons so notified shall immediately, after receipt of the notice, advise the board of all credits, other personal property, or debts in their possession, or under their control, or owing by them. If the notice seeks to prevent the transfer or other disposition of a deposit in a bank or other credits or personal property in the possession or under the control of a bank, the notice, to be effective, shall state the amount, interest, and penalty due from the person and shall be delivered or mailed to the branch or office of the bank in accordance with the records of the board, or the branch or office at which the deposit is carried or at which the credits or personal property is held, unless another branch or office is designated by the bank. Notwithstanding any other provision of law, with respect to a deposit in a bank or other credits or personal property in the possession or under the control of a bank, the notice shall only be effective with respect to an amount not in excess of the amount, interest, and penalty due from the person."]
  -- CA:55204@RTC55204.19924071
  | .ca55204 =>
    ["If, during the effective period of the notice to withhold, any person so notified makes any transfer or disposition of the property or debts required to be withheld, to the extent of the value of the property or the amount of the debts thus transferred or paid, he or she shall be liable to the state for any indebtedness due under this part from the person with respect to whose obligation the notice was given, if solely by reason of that transfer or disposition, the state is unable to recover the indebtedness of the person with respect to whose obligation the notice was given."]
  -- CA:60402@RTC60402.199491217
  | .ca60402 =>
    ["If any person is delinquent in the payment of any obligation imposed under this part, or in the event a determination has been made against a person that remains unpaid, the board may, not later than three years after the payment becomes delinquent, or within 10 years after the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, give notice thereof, personally or by first-class mail to all persons, including any officer or department of the state or any political subdivision or agency of the state, having in their possession or under their control any credits or other personal property belonging to the person, or owing any debts to the person. In the case of any state officer, department or agency, the notice shall be given to the officer, department or agency prior to the time it presents the claim of the delinquent taxpayer to the Controller."]
  -- CA:60403@RTC60403.199491217
  | .ca60403 =>
    ["After receiving the notice, the persons so notified shall not transfer nor make any other disposition of the credits, other personal property, or debts in their possession or under their control at the time they receive the notice until the board consents to a transfer or disposition or until 60 days elapse after the receipt of the notice, whichever period expires earlier."]
  -- CA:60404@RTC60404.199491217
  | .ca60404 =>
    ["All persons so notified shall forthwith after receipt of the notice advise the board of all credits, other personal property, or debts in their possession, under their control, or owing by them. If the notice seeks to prevent the transfer or other disposition of a deposit in a bank or other credits or personal property in the possession or under the control of a bank, the notice to be effective shall state the amount, interest and penalty due from the person and shall be delivered or mailed to the branch or office of the bank at which the deposit is carried or at which such credits or personal property is held. Notwithstanding any other provision, with respect to a deposit in a bank or other credits or personal property in the possession or under the control of a bank, the notice shall be effective with respect to an amount not in excess of two times the amount, interest and penalty due from the person."]
  -- CA:60405@RTC60405.199491217
  | .ca60405 =>
    ["If, during the effective period of the notice to withhold, any person so notified makes any transfer or disposition of the property or debts required to be withheld, to the extent of the value of the property or the amount of the debts thus transferred or paid, he or she shall be liable to the state for any indebtedness due under this part from the person with respect to whose obligation the notice was given if solely by reason of that transfer or disposition the state is unable to recover the indebtedness of the person with respect to whose obligation the notice was given."]
  -- CA:7851@RTC7851.2000105313
  | .ca7851 =>
    ["If any supplier is delinquent in the payment of his or her tax, or in the event a determination has been made against him or her which remains unpaid, the Controller may, not later than 10 years after the payment became delinquent, or within 10 years after the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, give notice thereof personally or by first-class mail to all persons, including any officer or department of the state or any political subdivision or agency of the state, having in their possession or under their control any credits or other personal property belonging to the supplier, or owing any debts to the supplier. In the case of any state officer, department or agency, the notice shall be given to such officer, department or agency prior to the time it presents the claim of the delinquent taxpayer to the Controller."]
  -- CA:7852@RTC7852.1963780
  | .ca7852 =>
    ["After receiving the notice the persons so notified shall neither transfer nor make other disposition of the credits, other personal property, or debts in their possession or under their control at the time they receive the notice until the Controller consents to a transfer or disposition or until 60 days elapse after the receipt of the notice, whichever period expires the earlier."]
  -- CA:7853@RTC7853.1972103
  | .ca7853 =>
    ["All persons so notified shall forthwith after receipt of the notice advise the Controller of all credits, other personal property, or debts in their possession, under their control, or owing by them. If such notice seeks to prevent the transfer or other disposition of a deposit in a bank or other credits or personal property in the possession or under the control of a bank, the notice to be effective shall state the amount, interest and penalty due from the person and shall be delivered or mailed to the branch or office of such bank at which such deposit is carried or at which such credits or personal property is held. Notwithstanding any other provision, with respect to a deposit in a bank or other credits or personal property in the possession or under the control of a bank, the notice shall only be effective with respect to an amount not in excess of two times the amount, interest and penalty due from the person."]
  -- CA:7854@RTC7854.1963780
  | .ca7854 =>
    ["If, during the effective period of the notice to withhold, any person so notified makes any transfer or disposition of the property or debts required to be withheld, to the extent of the value of the property or the amount of the debts thus transferred or paid, he shall be liable to the State for any indebtedness due under this part from the person with respect to whose obligation the notice was given if solely by reason of such transfer or disposition the State is unable to recover the indebtedness of the person with respect to whose obligation the notice was given."]
  -- CA:8952@RTC8952.198060027
  | .ca8952 =>
    ["If any user is delinquent in the payment of any obligation imposed under this part, or in the event a determination has been made against such a user which remains unpaid, the board may, not later than three years after the payment becomes delinquent, or within 10 years after the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, give notice thereof, personally or by first-class mail to all persons, including any officer or department of the state or any political subdivision or agency of the state, having in their possession or under their control any credits or other personal property belonging to the user, or owing any debts to the user. In the case of any state officer, department or agency, the notice shall be given to such officer, department or agency prior to the time it presents the claim of the delinquent taxpayer to the State Controller."]
  -- CA:8953@RTC8953.1963555
  | .ca8953 =>
    ["After receiving the notice the persons so notified shall neither transfer nor make any other disposition of the credits, other personal property, or debts in their possession or under their control at the time they receive the notice until the board consents to a transfer or disposition or until 60 days elapse after the receipt of the notice, whichever period expires the earlier."]
  -- CA:8954@RTC8954.1972103
  | .ca8954 =>
    ["All persons so notified shall forthwith after receipt of the notice advise the board of all credits, other personal property, or debts in their possession, under their control, or owing by them. If such notice seeks to prevent the transfer or other disposition of a deposit in a bank or other credits or personal property in the possession or under the control of a bank, the notice to be effective shall state the amount, interest and penalty due from the person and shall be delivered or mailed to the branch or office of such bank at which such deposit is carried or at which such credits or personal property is held. Notwithstanding any other provision, with respect to a deposit in a bank or other credits or personal property in the possession or under the control of a bank, the notice shall only be effective with respect to an amount not in excess of two times the amount, interest and penalty due from the person."]
  -- CA:8955@RTC8955.1963555
  | .ca8955 =>
    ["If, during the effective period of the notice to withhold, any person so notified makes any transfer or disposition of the property or debts required to be withheld, to the extent of the value of the property or the amount of the debts thus transferred or paid, he shall be liable to the State for any indebtedness due under this part from the person with respect to whose obligation the notice was given if solely by reason of such transfer or disposition the State is unable to recover the indebtedness of the person with respect to whose obligation the notice was given."]
  -- CA:11451@RTC11451.198749814
  | .ca11451 =>
    ["(a) If any person is delinquent in the payment of the amount required to be paid by him or her or in the event a determination has been made against him or her which remains unpaid, the board may, not later than four years after the payment became delinquent, or within 10 years after the last recording of an abstract under Section 11495 or the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, give notice thereof personally or by first-class mail to all persons, including any officer or department of the state or any political subdivision or agency of the state, having in its possession or under its control any credits or other personal property belonging to the delinquent, or person against whom a determination has been made which remains unpaid, or owing any debts to the delinquent or that person. In the case of any state officer, department, or agency, the notice shall be given to the officer, department, or agency prior to the time it presents the claim of the delinquent taxpayer to the Controller. After receiving the notice, the persons so notified shall neither transfer nor make any other disposition of the credits, other personal property, or debts in their possession or under their control at the time they receive the notice until the board consents to a transfer or disposition or until 60 days elapse after the receipt of the notice, whichever period expires earlier. All persons so notified shall forthwith, after receipt of the notice, advise the board of all the credits, other personal property, or debts in their possession, under their control, or owing by them.",
    "(b) If the notice seeks to prevent the transfer or other disposition of a deposit in a bank or a state or federal savings and loan association or other credits or personal property in the possession or under the control of a bank or a state or federal savings and loan association, the notice to be mailed shall state the amount, interest, and penalty due from the person and shall be delivered or mailed to the branch or office of the bank or the state or federal savings and loan association at which the deposit is carried or at which the credits or personal property is held. A bank, a state or federal savings and loan association, or a state or federal credit union withholding any deposit or other credits or personal property required to be withheld in which the delinquent taxpayer and another person or persons have an interest, or held in the name of a third party or parties in which the delinquent taxpayer is ultimately determined to have no interest, is not liable therefor to any of the persons who have an interest in the deposit or other credits or personal property unless the deposit or other credits or personal property is released or transferred to the delinquent taxpayer.",
    "(c) In the case of a deposit or other credits or personal property for which the transfer or other disposition is prevented, the depository institution required to prevent transfer or other disposition shall send a notice by first-class mail to each person named on a deposit, other credits, or personal property included in the notice from the board, provided a current address for each person is available to the depository institution. This notice shall inform each person as to the reason for preventing transfer or disposition of the deposit or other credits or personal property, the amount thereof which is prevented from transfer or other disposition, and the date by which that amount is to be remitted to the board. An institution may assess the deposit or other credits or personal property of each person receiving this notice a reasonable service charge not to exceed three dollars ($3).",
    "(d) Notwithstanding any other provision, with respect to a deposit in a bank or a state or federal savings and loan association or other credits or personal property in the possession or under the control of a bank or a state or federal savings and loan association, the aggregate amount of deposits, credits, or personal property to be withheld shall be an amount equal to two times the amount of the tax, interest, or penalty due from the person. If, during the effective period of the notice to withhold, any person so notified makes any transfer or disposition of the property or debts required to be withheld, to the extent of the value of the property or the amount of the debts thus transferred or paid, he or she shall be liable to the state for any indebtedness due under this part from the person with respect to whose obligation the notice was given if solely by reason of that transfer or disposition the state is unable to recover the indebtedness of the person with respect to whose obligation the notice was given."]
  -- CA:38502@RTC38502.198749830
  | .ca38502 =>
    ["(a) If any person is delinquent in the payment of the amount required to be paid by him or her or in the event a determination has been made against him or her which remains unpaid, the board may, not later than three years after the payment became delinquent or within 10 years after the last recording of an abstract under Section 38523 or the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, give notice thereof personally or by first-class mail to all persons, including any officer or department of the state or any political subdivision or agency of the state, having in its possession or under its control any credits or other personal property belonging to the delinquent, or person against whom a determination has been made which remains unpaid, or owing any debts to the delinquent or that person. In the case of any state officer, department, or agency, the notice shall be given to the officer, department, or agency prior to the time it presents the claim of the delinquent taxpayer to the Controller. After receiving the notice, the persons so notified shall neither transfer nor make any other disposition of the credits, other personal property, or debts in their possession or under their control at the time they receive the notice until the board consents to a transfer or disposition or until 60 days elapse after the receipt of the notice, whichever period expires earlier. All persons so notified shall forthwith, after receipt of the notice, advise the board of all those credits, other personal property, or debts in their possession, under their control, or owing by them.",
    "(b) If the notice seeks to prevent the transfer or other disposition of a deposit in a bank or a state or federal savings and loan association or other credits or personal property in the possession or under the control of a bank or a state or federal savings and loan association, the notice to be mailed shall state the amount, interest, and penalty due from the person, and shall be delivered or mailed to the branch or office of the bank or the state or federal savings and loan association at which the deposit is carried or at which the credits or personal property is held. A bank, a state or federal savings and loan association, or a state or federal credit union withholding any deposit or other credits or personal property required to be withheld in which the delinquent taxpayer and another person or persons have an interest, or held in the name of a third party or parties in which the delinquent taxpayer is ultimately determined to have no interest, is not liable therefor to any of the persons who have an interest in the deposit or other credits or personal property unless the deposit or other credits or personal property is released or transferred to the delinquent taxpayer.",
    "(c) In the case of a deposit or other credits or personal property for which the transfer or other disposition is prevented, the depository institution required to prevent transfer or other disposition shall send a notice by first-class mail to each person named on a deposit, other credits, or personal property included in the notice from the board, provided a current address for each person is available to the depository institution. This notice shall inform each person as to the reason for preventing transfer or disposition of the deposit or other credits or personal property, the amount thereof which is prevented from transfer or other disposition, and the date by which that amount is to be remitted to the board. An institution may assess the deposit or other credits or personal property of each person receiving this notice a reasonable service charge not to exceed three dollars ($3).",
    "(d) Notwithstanding any other provision, with respect to a deposit in a bank or other credits or personal property in the possession or under the control of a bank or a state or federal savings and loan association, the aggregate amount of deposits, credits, or personal property to be withheld shall be an amount equal to two times the amount of the tax, interest, or penalty due from the person. If, during the effective period of the notice to withhold, any person so notified makes any transfer or disposition of the property or debts required to be withheld, to the extent of the value of the property or the amount of the debts thus transferred or paid, he or she shall be liable to the state for any indebtedness due under this part from the person with respect to whose obligation the notice was given if solely by reason of that transfer or disposition the state is unable to recover the indebtedness of the person with respect to whose obligation the notice was given."]
  -- CA:6702@RTC6702.19845621
  | .ca6702 =>
    ["(a) If any person is delinquent in the payment of the amount required to be paid by him or her or in the event a determination has been made against him or her which remains unpaid, the board may, not later than three years after the payment became delinquent, or within 10 years after the last recording of an abstract under Section 6738 or the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, give notice thereof personally or by first-class mail to all persons, including any officer or department of the state or any political subdivision or agency of the state, having in their possession or under their control any credits or other personal property belonging to the delinquent, or person against whom a determination has been made which remains unpaid, or owing any debts to the delinquent or that person. In the case of any state officer, department, or agency, the notice shall be given to the officer, department, or agency prior to the time it presents the claim of the delinquent taxpayer to the Controller. After receiving the notice the persons so notified shall neither transfer nor make any other disposition of the credits, other personal property, or debts in their possession or under their control at the time they receive the notice until the board consents to a transfer or disposition or until 60 days elapse after the receipt of the notice, whichever period expires the earlier. All persons so notified shall forthwith after receipt of the notice advise the board of all those credits, other personal property, or debts in their possession, under their control, or owing by them.",
    "(b) If the notice seeks to prevent the transfer or other disposition of a deposit in a bank or a state or federal savings and loan association or other credits or personal property in the possession or under the control of a bank or a state or federal savings and loan association, the notice to be effective shall state the amount, interest, and penalty due from the person, and shall be delivered or mailed to the branch or office of the bank or a state or federal savings and loan association at which the deposit is carried or at which the credits or personal property is held. A bank, state or federal savings and loan association, or a state or federal credit union withholding any deposit or other credits or personal property required to be withheld in which the delinquent taxpayer and another person or persons have an interest, or held in the name of a third party or parties in which the delinquent taxpayer is ultimately determined to have no interest, is not liable therefor to any of the persons who have an interest in the deposit or other credits or personal property unless the deposit or other credits or personal property is released or transferred to the delinquent taxpayer.",
    "(c) In the case of a deposit or other credits or personal property for which the transfer or other disposition is prevented, the depository institution required to prevent transfer or other disposition shall send a notice by first-class mail to each person named on a deposit, other credits, or personal property included in the notice from the board, provided a current address for each person is available to the institution. This notice shall inform each person as to the reason for preventing transfer or disposition of the deposit or other credits or personal property, the amount thereof which is prevented from transfer or other disposition, and the date by which that amount is to be remitted to the board. An institution may assess the deposit or other credits or personal property of each person receiving this notice a reasonable service charge not to exceed three dollars ($3).",
    "(d) Notwithstanding any other provision, with respect to a deposit in a bank or other credits or personal property in the possession or under the control of a bank or a state or federal savings and loan association, the aggregate amount of deposits, credits, or personal property to be withheld shall be an amount equal to two times the amount of the tax, interest, or penalty due from the person. If, during the effective period of the notice to withhold, any person so notified makes any transfer or disposition of the property or debts required to be withheld, to the extent of the value of the property or the amount of the debts thus transferred or paid he or she shall be liable to the state for any indebtedness due under this part from the person with respect to whose obligation the notice was given if solely by reason of that transfer or disposition the state is unable to recover the indebtedness of the person with respect to whose obligation the notice was given."]
  -- CA:30315@RTC30315.202247432
  | .ca30315 =>
    ["(a) The department may, by notice of levy, served personally, by first-class mail, or by electronic transmission or other electronic technology, require all persons having in their possession, or under their control, any payments, credits other than payments, or other personal property belonging to a distributor, dealer, or other person liable for any amount under this part to withhold from these credits or other personal property the amount of any tax, interest, or penalties due from the distributor, dealer, or other person, or the amount of any liability incurred by them under this part, and to transmit the amount withheld to the department at the time it may designate. The notice of levy shall have the same effect as a levy pursuant to a writ of execution except for the continuing effect of the levy, as provided in subdivision (b).",
    "(b) The person served shall continue to withhold pursuant to the notice of levy until the amount specified in the notice, including accrued interest, has been paid in full, until the notice is withdrawn, or until one year from the date the notice is received, whichever occurs first.",
    "(c) The amount required to be withheld is the lesser of the following:",
    "(1) The amount due stated on the notice.",
    "(2) The sum of both of the following:",
    "(A) The amount of the payments, credits other than payments, or personal property described above and under the person’s possession or control when the notice of levy is served on the person.",
    "(B) The amount of each payment that becomes due following service of the notice of levy on the person and prior to the expiration of the levy.",
    "(d) For the purposes of this section, the term “payments” does not include earnings as that term is defined in subdivision (a) of Section 706.011 of the Code of Civil Procedure or funds in a deposit account as defined in paragraph (29) of subdivision (a) of Section 9102 of the Commercial Code. The term “payments” does include any of the following:",
    "(1) Payments due for services of independent contractors, dividends, rents, royalties, residuals, patent rights, or mineral or other natural rights.",
    "(2) Payments or credits due or becoming due periodically as a result of an enforceable obligation to the distributor, dealer, or other person liable for the tax.",
    "(3) Any other payments or credits due or becoming due the distributor, dealer, or other person liable as the result of written or oral contracts for services or sales whether denominated as wages, salary, commission, bonus, or otherwise.",
    "(e) In the case of a financial institution, to be effective, the notice shall state the amount due from the taxpayer and shall be delivered, mailed, or served by electronic transmission or other electronic technology to the branch or office of the financial institution where the credits or other property is held, unless another branch or office is designated by the financial institution to receive the notice."]
  -- CA:32387@RTC32387.202449952
  | .ca32387 =>
    ["(a) The board may, by notice of levy served personally, by first-class mail, or by electronic transmission or other electronic technology, require all persons having in their possession, or under their control, any payments, credits other than payments, or other personal property belonging to a taxpayer or other person liable for any amount under this part to withhold from these credits or other personal property the amount of any tax, interest, or penalties due from the taxpayer or other person, or the amount of any liability incurred by them under this part, and to transmit the amount withheld to the board at the time it may designate. The notice of levy shall have the same effect as a levy pursuant to a writ of execution except for the continuing effect of the levy, as provided in subdivision (b).",
    "(b) The person served shall continue to withhold pursuant to the notice of levy until the amount specified in the notice, including accrued interest, has been paid in full, until the notice is withdrawn, or until one year from the date the notice is received, whichever occurs first.",
    "(c) The amount required to be withheld is the lesser of the following:",
    "(1) The amount due stated on the notice.",
    "(2) The sum of both of the following:",
    "(A) The amount of the payments, credits other than payments, or personal property described above and under the person’s possession or control when the notice of levy is served on the person.",
    "(B) The amount of each payment that becomes due following service of the notice of levy on the person and prior to the expiration of the levy.",
    "(d) For the purposes of this section, the term “payments” does not include earnings as that term is defined in subdivision (a) of Section 706.011 of the Code of Civil Procedure or funds in a deposit account as defined in paragraph (29) of subdivision (a) of Section 9102 of the Commercial Code. The term “payments” does include any of the following:",
    "(1) Payments due for services of independent contractors, dividends, rents, royalties, residuals, patent rights, or mineral or other natural rights.",
    "(2) Payments or credits due or becoming due periodically as a result of an enforceable obligation to the distributor, dealer, or other person liable for the tax.",
    "(3) Any other payments or credits due or becoming due the distributor, dealer, or other person liable as the result of written or oral contracts for services or sales whether denominated as wages, salary, commission, bonus, or otherwise.",
    "(e) In the case of a financial institution, to be effective, the notice shall state the amount due from the consumer and shall be delivered, mailed, or served by electronic transmission or other electronic technology, to the branch or office of the financial institution where the credits or other property is held, unless another branch or office is designated by the financial institution to receive the notice."]
  -- CA:40155@RTC40155.202247455
  | .ca40155 =>
    ["(a) The department may, by notice of levy, served personally, by first-class mail, or by electronic transmission or other electronic technology, require all persons having in their possession, or under their control, any payments, credits other than payments, or other personal property belonging to a consumer or other person liable for any amount under this part to withhold from these credits or other personal property the amount of any surcharge, interest, or penalties due from the consumer or other person, or the amount of any liability incurred by them under this part, and to transmit the amount withheld to the department at the time it may designate. The notice of levy shall have the same effect as a levy pursuant to a writ of execution except for the continuing effect of the levy, as provided in subdivision (b).",
    "(b) The person served shall continue to withhold pursuant to the notice of levy until the amount specified in the notice, including accrued interest, has been paid in full, until the notice is withdrawn, or until one year from the date the notice is received, whichever occurs first.",
    "(c) The amount required to be withheld is the lesser of the following:",
    "(1) The amount due stated on the notice.",
    "(2) The sum of both of the following:",
    "(A) The amount of the payments, credits other than payments, or personal property described above and under the person’s possession or control when the notice of levy is served on the person.",
    "(B) The amount of each payment that becomes due following service of the notice of levy on the person and prior to the expiration of the levy.",
    "(d) For the purposes of this section, the term “payments” does not include earnings as that term is defined in subdivision (a) of Section 706.011 of the Code of Civil Procedure or funds in a deposit account as defined in paragraph (29) of subdivision (a) of Section 9102 of the Commercial Code. The term “payments” does include any of the following:",
    "(1) Payments due for services of independent contractors, dividends, rents, royalties, residuals, patent rights, or mineral or other natural rights.",
    "(2) Payments or credits due or becoming due periodically as a result of an enforceable obligation to the consumer or other person liable for the surcharge.",
    "(3) Any other payments or credits due or becoming due the consumer or other person liable as the result of written or oral contracts for services or sales whether denominated as wages, salary, commission, bonus, or otherwise.",
    "(e) In the case of a financial institution, to be effective, the notice shall state the amount due from the consumer and shall be delivered, mailed, or served by first-class mail, or by electronic transmission or other electronic technology, to the branch or office of the financial institution where the credits or other property is held, unless another branch or office is designated by the financial institution to receive the notice."]
  -- CA:41123.5@RTC41123.5.202247463
  | .ca41123x5 =>
    ["(a) The department may, by notice of levy, served personally, by first-class mail, or by electronic transmission or other electronic technology, require all persons, other than a service supplier, having in their possession, or under their control, any payments, credits other than payments, or other personal property belonging to a service user or other person liable for any amount under this part to withhold from these credits or other personal property the amount of any surcharge, interest, or penalties due from the service user or other person, or the amount of any liability incurred by them under this part, and to transmit the amount withheld to the department at the time it may designate. The notice of levy shall have the same effect as a levy pursuant to a writ of execution except for the continuing effect of the levy, as provided in subdivision (b).",
    "(b) The person served shall continue to withhold pursuant to the notice of levy until the amount specified in the notice, including accrued interest, has been paid in full, until the notice is withdrawn, or until one year from the date the notice is received, whichever occurs first.",
    "(c) The amount required to be withheld is the lesser of the following:",
    "(1) The amount due stated on the notice.",
    "(2) The sum of both of the following:",
    "(A) The amount of the payments, credits other than payments, or personal property described above and under the person’s possession or control when the notice of levy is served on the person.",
    "(B) The amount of each payment that becomes due following service of the notice of levy on the person and prior to the expiration of the levy.",
    "(d) For the purposes of this section, the term “payments” does not include earnings as that term is defined in subdivision (a) of Section 706.011 of the Code of Civil Procedure or funds in a deposit account as defined in paragraph (29) of subdivision (a) of Section 9102 of the Commercial Code. The term “payments” does include any of the following:",
    "(1) Payments due for services of independent contractors, dividends, rents, royalties, residuals, patent rights, or mineral or other natural rights.",
    "(2) Payments or credits due or becoming due periodically as a result of an enforceable obligation to the service user or other person liable for the surcharge.",
    "(3) Any other payments or credits due or becoming due the service user or other person liable as the result of written or oral contracts for services or sales whether denominated as wages, salary, commission, bonus, or otherwise.",
    "(e) In the case of a financial institution, to be effective, the notice shall state the amount due from the service user and shall be delivered, mailed, or served by electronic transmission or other electronic technology to the branch or office of the financial institution where the credits or other property is held, unless another branch or office is designated by the financial institution to receive the notice."]
  -- CA:43444.2@RTC43444.2.202247470
  | .ca43444x2 =>
    ["(a) The California Department of Tax and Fee Administration may, by notice of levy, served personally, by first-class mail, or by electronic transmission or other electronic technology, require all persons having in their possession, or under their control, any payments, credits other than payments, or other personal property belonging to a taxpayer or other person liable for any amount under this part to withhold from these credits or other personal property the amount of any tax, interest, or penalties due from the taxpayer or other person, or the amount of any liability incurred by them under this part, and to transmit the amount withheld to the California Department of Tax and Fee Administration at the time it may designate. The notice of levy shall have the same effect as a levy pursuant to a writ of execution except for the continuing effect of the levy, as provided in subdivision (b).",
    "(b) The person served shall continue to withhold pursuant to the notice of levy until the amount specified in the notice, including accrued interest, has been paid in full, until the notice is withdrawn, or until one year from the date the notice is received, whichever occurs first.",
    "(c) The amount required to be withheld is the lesser of the following:",
    "(1) The amount due stated on the notice.",
    "(2) The sum of both of the following:",
    "(A) The amount of the payments, credits other than payments, or personal property described above and under the person’s possession or control when the notice of levy is served on the person.",
    "(B) The amount of each payment that becomes due following service of the notice of levy on the person and prior to the expiration of the levy.",
    "(d) For the purposes of this section, the term “payments” does not include earnings as that term is defined in subdivision (a) of Section 706.011 of the Code of Civil Procedure or funds in a deposit account as defined in paragraph (29) of subdivision (a) of Section 9102 of the Commercial Code. The term “payments” does include any of the following:",
    "(1) Payments due for services of independent contractors, dividends, rents, royalties, residuals, patent rights, or mineral or other natural rights.",
    "(2) Payments or credits due or becoming due periodically as a result of an enforceable obligation to the distributor, dealer, or other person liable for the tax.",
    "(3) Any other payments or credits due or becoming due the distributor, dealer, or other person liable as the result of written or oral contracts for services or sales whether denominated as wages, salary, commission, bonus, or otherwise.",
    "(e) In the case of a financial institution, to be effective, the notice shall state the amount due from the taxpayer and shall be delivered, mailed, or served by electronic transmission or other electronic technology to the branch or office of the financial institution where the credits or other property is held, unless another branch or office is designated by the financial institution to receive the notice."]
  -- CA:45605@RTC45605.202247477
  | .ca45605 =>
    ["(a) The department may, by notice of levy, served personally, by first-class mail, or by electronic transmission or other electronic technology, require all persons having in their possession, or under their control, any payments, credits other than payments, or other personal property belonging to a feepayer or other person liable for any amount under this part to withhold from these credits or other personal property the amount of any fee, interest, or penalties due from the feepayer or other person, or the amount of any liability incurred under this part, and to transmit the amount withheld to the department at the time it may designate. The notice of levy shall have the same effect as a levy pursuant to a writ of execution except for the continuing effect of the levy, as provided in subdivision (b).",
    "(b) The person served shall continue to withhold pursuant to the notice of levy until the amount specified in the notice, including accrued interest, has been paid in full, until the notice is withdrawn, or until one year from the date the notice is received, whichever occurs first.",
    "(c) The amount required to be withheld is the lesser of the following:",
    "(1) The amount due stated on the notice.",
    "(2) The sum of both of the following:",
    "(A) The amount of the payments, credits other than payments, or personal property described above and under the person’s possession or control when the notice of levy is served on the person.",
    "(B) The amount of each payment that becomes due following service of the notice of levy on the person and prior to the expiration of the levy.",
    "(d) For the purposes of this section, the term “payments” does not include earnings as that term is defined in subdivision (a) of Section 706.011 of the Code of Civil Procedure or funds in a deposit account as defined in paragraph (29) of subdivision (a) of Section 9102 of the Commercial Code. The term “payments” does include any of the following:",
    "(1) Payments due for services of independent contractors, dividends, rents, royalties, residuals, patent rights, or mineral or other natural rights.",
    "(2) Payments or credits due or becoming due periodically as a result of an enforceable obligation to the feepayer or other person liable for the fee.",
    "(3) Any other payments or credits due or becoming due the feepayer or other person liable as the result of written or oral contracts for services or sales whether denominated as wages, salary, commission, bonus, or otherwise.",
    "(e) In the case of a financial institution, to be effective, the notice shall state the amount due from the feepayer and shall be delivered, mailed, or served by electronic transmission or other electronic technology to the branch or office of the financial institution where the credits or other property is held, unless another branch or office is designated by the financial institution to receive the notice."]
  -- CA:46406@RTC46406.202247484
  | .ca46406 =>
    ["(a) The department may, by notice of levy, served personally, by first-class mail, or by electronic transmission or other electronic technology, require all persons having in their possession, or under their control, any payments, credits other than payments, or other personal property belonging to a feepayer or other person liable for any amount under this part to withhold from those credits or other personal property the amount of any fee, interest, or penalties due from that feepayer or other person, or the amount of any liability incurred by them under this part, and to transmit the amount withheld to the department at the time it may designate. The notice of levy shall have the same effect as a levy pursuant to a writ of execution except for the continuing effect of the levy, as provided in subdivision (b).",
    "(b) The person served shall continue to withhold pursuant to the notice of levy until the amount specified in the notice, including accrued interest, has been paid in full, until the notice is withdrawn, or until one year from the date the notice is received, whichever occurs first.",
    "(c) The amount required to be withheld is the lesser of the following:",
    "(1) The amount due stated on the notice.",
    "(2) The sum of both of the following:",
    "(A) The amount of the payments, credits other than payments, or personal property described above and under the person’s possession or control when the notice of levy is served on the person.",
    "(B) The amount of each payment that becomes due following service of the notice of levy on the person and prior to the expiration of the levy.",
    "(d) For the purposes of this section, the term “payments” does not include earnings as that term is defined in subdivision (a) of Section 706.011 of the Code of Civil Procedure or funds in a deposit account as defined in paragraph (29) of subdivision (a) of Section 9102 of the Commercial Code. The term “payments” does include any of the following:",
    "(1) Payments due for services of independent contractors, dividends, rents, royalties, residuals, patent rights, or mineral or other natural rights.",
    "(2) Payments or credits due or becoming due periodically as a result of an enforceable obligation to the feepayer or other person liable for the fee.",
    "(3) Any other payments or credits due or becoming due the feepayer or other person liable as the result of written or oral contracts for services or sales whether denominated as wages, salary, commission, bonus, or otherwise.",
    "(e) In the case of a financial institution, to be effective, the notice shall state the amount due from the feepayer and shall be delivered, mailed, or served by electronic transmission or other electronic technology to the branch or office of the financial institution where the credits or other property is held, unless another branch or office is designated by the financial institution to receive the notice."]
  -- CA:50136@RTC50136.202247493
  | .ca50136 =>
    ["(a) The department may, by notice of levy, served personally, by first-class mail, or by electronic transmission or other electronic technology, require all persons having in their possession, or under their control, any payments, credits other than payments, or other personal property belonging to a feepayer or other person liable for any amount under this part to withhold from these credits or other personal property the amount of any fee, interest, or penalties due from the feepayer or other person, or the amount of any liability incurred under this part, and to transmit the amount withheld to the department at the time it may designate. The notice of levy shall have the same effect as a levy pursuant to a writ of execution except for the continuing effect of the levy, as provided in subdivision (b).",
    "(b) The person served shall continue to withhold pursuant to the notice of levy until the amount specified in the notice, including accrued interest, has been paid in full, until the notice is withdrawn, or until one year from the date the notice is received, whichever occurs first.",
    "(c) The amount required to be withheld is the lesser of the following:",
    "(1) The amount due stated on the notice.",
    "(2) The sum of both of the following:",
    "(A) The amount of the payments, credits other than payments, or personal property described above and under the person’s possession or control when the notice of levy is served on the person.",
    "(B) The amount of each payment that becomes due following service of the notice of levy on the person and prior to the expiration of the levy.",
    "(d) For the purposes of this section, the term “payments” does not include earnings as that term is defined in subdivision (a) of Section 706.011 of the Code of Civil Procedure or funds in a deposit account as defined in paragraph (29) of subdivision (a) of Section 9102 of the Commercial Code. The term “payments” does include any of the following:",
    "(1) Payments due for services of independent contractors, dividends, rents, royalties, residuals, patent rights, or mineral or other natural rights.",
    "(2) Payments or credits due or becoming due periodically as a result of an enforceable obligation to the feepayer or other person liable for the fee.",
    "(3) Any other payments or credits due or becoming due the feepayer or other person liable as the result of written or oral contracts for services or sales whether denominated as wages, salary, commission, bonus, or otherwise.",
    "(e) In the case of a financial institution, to be effective, the notice shall state the amount due from the feepayer and shall be delivered, mailed, or served by electronic transmission or other electronic technology to the branch or office of the financial institution where the credits or other property is held, unless another branch or office is designated by the financial institution to receive the notice."]
  -- CA:55205@RTC55205.2022474104
  | .ca55205 =>
    ["(a) The department may, by notice of levy, served personally, by first-class mail, or by electronic transmission or other electronic technology, require all persons having in their possession, or under their control, any payments, credits other than payments, or other personal property belonging to the feepayer or other person liable for any amount under this part to withhold from these credits or other personal property the amount of the fee, interest, or penalties due from the feepayer or other person, or the amount of any liability incurred under this part, and to transmit the amount withheld to the department at the time it may designate. The notice of levy shall have the same effect as a levy pursuant to a writ of execution except for the continuing effect of the levy, as provided in subdivision (b).",
    "(b) The amount required to be withheld is the lesser of the following:",
    "(1) The amount due stated on the notice.",
    "(2) The sum of both of the following:",
    "(A) The amount of the payments, credits other than payments, or personal property described above and under the person’s possession or control when the notice of levy is served on the person.",
    "(B) The amount of each payment that becomes due following service of the notice of levy on the person and prior to the expiration of the levy.",
    "(c) For the purposes of this section, the term “payments” does not include earnings as that term is defined in subdivision (a) of Section 706.011 of the Code of Civil Procedure or funds in a deposit account as defined in paragraph (29) of subdivision (a) of Section 9102 of the Commercial Code. The term “payments” does include any of the following:",
    "(1) Payments due for services of independent contractors, dividends, rents, royalties, residuals, patent rights, or mineral or other natural rights.",
    "(2) Payments or credits due or becoming due periodically as a result of an enforceable obligation to the feepayer or other person liable for the fee.",
    "(3) Any other payments or credits due or becoming due the feepayer or other person liable as the result of written or oral contracts for services or sales whether denominated as wages, salary, commission, bonus, or otherwise.",
    "(d) In the case of a financial institution, to be effective, the notice shall state the amount due from the feepayer and shall be delivered, mailed, or served by electronic transmission or other electronic technology, to the branch office of the financial institution where the credits or other property are held, unless another branch or office is designated by the financial institution to receive the notice."]
  -- CA:60407@RTC60407.2022474113
  | .ca60407 =>
    ["(a) Subject to the limitations in subdivisions (b) and (c), the department may by notice of levy, served personally, by first-class mail, or by electronic transmission or other electronic technology, require all persons having in their possession, or under their control, any payments, credits other than payments, or other personal property belonging to a person liable for any amount under this part to withhold from those credits or other personal property the amount of any tax, interest, or penalties due from that person, or the amount of any liability incurred by the person under this part, and to transmit the amount withheld to the department at those times as it may designate. The notice of levy shall have the same effect as a levy pursuant to a writ of execution except for the continuing effect of the levy, as provided in subdivision (b).",
    "(b) The person served shall continue to withhold pursuant to the notice of levy until the amount specified in the notice, including accrued interest, has been paid in full, until the notice is withdrawn, or until one year from the date the notice is received, whichever occurs first.",
    "(c) The amount required to be withheld is the lesser of the following:",
    "(1) The amount due stated on the notice.",
    "(2) The sum of both of the following:",
    "(A) The amount of the payments, credits other than payments, or personal property described above and under the person’s possession or control when the notice of levy is served on the person.",
    "(B) The amount of each payment that becomes due following service of the notice of levy on the person and prior to the expiration of the levy.",
    "(d) For the purposes of this section, “payment” does not include earnings as that term is defined in subdivision (a) of Section 706.011 of the Code of Civil Procedure or funds in a deposit account as defined in paragraph (29) of subdivision (a) of Section 9102 of the Commercial Code. “Payment” does include any of the following:",
    "(1) Any payment due for services of an independent contractor, dividends, rents, royalties, residuals, patent rights, or mineral or other natural rights.",
    "(2) Any payment or credit due or becoming due periodically as the result of an enforceable obligation to the person liable for the tax.",
    "(3) Any other payment or credit due or becoming due the person liable as the result of a written or oral contract for services or sales whether denominated as wages, salary, commission, bonus, or otherwise.",
    "(e) In the case of a financial institution, to be effective, the notice shall state the amount due from the taxpayer and shall be delivered, mailed, or served by electronic transmission or other electronic technology to the branch or office of the financial institution where the credits or other property is held, unless another branch or office is designated by the financial institution to receive the notice."]
  -- CA:7855@RTC7855.2000105314.5
  | .ca7855 =>
    ["(a) The Controller may, by notice of levy served personally or by first-class mail, require all persons having in their possession, or under their control, any payments, credits other than payments, or personal property belonging to a supplier or other person liable for any amount under this part to withhold from these credits or other personal property the amount of any tax, interest, or penalties due from the supplier or other person, or the amount of any liability incurred by them under this part, and to transmit the amount withheld to the Controller at the time it may designate. The notice of levy shall have the same effect as a levy pursuant to a writ of execution except for the continuing effect of the levy, as provided in subdivision (b).",
    "(b) The person served shall continue to withhold pursuant to the notice of levy until the amount specified in the notice, including accrued interest, has been paid in full, until the notice is withdrawn, or until one year from the date the notice is received, whichever occurs first.",
    "(c) The amount required to be withheld is the lesser of the following:",
    "(1) The amount due stated on the notice.",
    "(2) The sum of both of the following:",
    "(A) The amount of the payments, credits other than payments, or personal property described above and under the person’s possession or control when the notice of levy is served on the person.",
    "(B) The amount of each payment that becomes due following service of the notice of levy on the person and prior to the expiration of the levy.",
    "(d) For the purposes of this section, the term “payments” does not include earnings as that term is defined in subdivision (a) of Section 706.011 of the Code of Civil Procedure or funds in a deposit account as defined in paragraph (29) of subdivision (a) of Section 9102 of the Commercial Code. The term “payments” does include any of the following:",
    "(1) Payments due for services of independent contractors, dividends, rents, royalties, residuals, patent rights, or mineral or other natural rights.",
    "(2) Payments or credits due or becoming due periodically as a result of an enforceable obligation to the supplier or other person liable for the tax.",
    "(3) Any other payments or credits due or becoming due the supplier or other person liable as the result of written or oral contracts for services or sales whether denominated as wages, salary, commission, bonus, or otherwise.",
    "(e) In the case of a financial institution, to be effective, the notice shall state the amount due from the taxpayer and shall be delivered or mailed to the branch or office of the financial institution where the credits or other property is held, unless another branch or office is designated by the financial institution to receive the notice."]
  -- CA:8957@RTC8957.202247421
  | .ca8957 =>
    ["(a) Subject to the limitations in subdivisions (b) and (c), the department may by notice of levy, served personally, by first-class mail, or by electronic transmission or other electronic technology, require all persons having in their possession, or under their control, any payments, credits other than payments, or other personal property belonging to a user, vendor, or other person liable for any amount under this part to withhold from those credits or other personal property the amount of any tax, interest, or penalties due from that user, vendor, or other person, or the amount of any liability incurred by them under this part, and to transmit the amount withheld to the department at those times as it may designate. The notice of levy shall have the same effect as a levy pursuant to a writ of execution except for the continuing effect of the levy, as provided in subdivision (b).",
    "(b) The person served shall continue to withhold pursuant to the notice of levy until the amount specified in the notice, including accrued interest, has been paid in full, until the notice is withdrawn, or until one year from the date the notice is received, whichever occurs first.",
    "(c) The amount required to be withheld is the lesser of the following:",
    "(1) The amount due stated on the notice.",
    "(2) The sum of both of the following:",
    "(A) The amount of the payments, credits other than payments, or personal property described above and under the person’s possession or control when the notice of levy is served on the person.",
    "(B) The amount of each payment that becomes due following service of the notice of levy on the person and prior to the expiration of the levy.",
    "(d) For the purposes of this section, the term “payments” does not include earnings as that term is defined in subdivision (a) of Section 706.011 of the Code of Civil Procedure or funds in a deposit account as defined in paragraph (29) of subdivision (a) of Section 9102 of the Commercial Code. The term “payments” does include any of the following:",
    "(1) Payments due for services of independent contractors, dividends, rents, royalties, residuals, patent rights, or mineral or other natural rights.",
    "(2) Payments or credits due or becoming due periodically as a result of an enforceable obligation to the user, vendor, or other person liable for the tax.",
    "(3) Any other payments or credits due or becoming due the user, vendor, or other person liable as the result of written or oral contracts for services or sales whether denominated as wages, salary, commission, bonus, or otherwise.",
    "(e) In the case of a financial institution, to be effective, the notice shall state the amount due from the taxpayer and shall be delivered, mailed, or served by electronic transmission or other electronic technology to the branch or office of the financial institution where the credits or other property is held, unless another branch or office is designated by the financial institution to receive the notice."]
  -- CA:6703@RTC6703.20224747
  | .ca6703 =>
    ["(a) Subject to the limitations in subdivisions (b) and (c), the department may by notice of levy, served personally, by first-class mail, or by electronic transmission or other electronic technology, require all persons having in their possession, or under their control, any credits or other personal property belonging to a retailer or other person liable for any amount under this part to withhold from such credits or other personal property the amount of any tax, interest, or penalties due from such retailer or other person, or the amount of any liability incurred by them under this part, and to transmit the amount withheld to the department at such times as it may designate. The notice of levy shall have the same effect as a levy pursuant to a writ of execution.",
    "(b) The person served shall continue to withhold pursuant to the notice of levy until the amount specified in the notice, including accrued interest, has been paid in full, until the notice is withdrawn, or until one year from the date the notice is received, whichever occurs first.",
    "(c) The amount required to be withheld is the lesser of the following:",
    "(1) The amount due stated on the notice.",
    "(2) The amount of each payment due or becoming due to the retailer or other person liable during the period of the levy.",
    "(d) For the purposes of this section, the term “payments” does not include earnings as that term is defined in subdivision (a) of Section 706.011 of the Code of Civil Procedure or funds in a deposit account as defined in paragraph (29) of subdivision (a) of Section 9102 of the Commercial Code. The term “payments” does include any of the following:",
    "(1) Payments due for services of independent contractors, dividends, rents, royalties, residuals, patent rights, mineral or other natural rights.",
    "(2) Payments or credits due or becoming due periodically as a result of an enforceable obligation to the retailer or other person liable for the tax.",
    "(3) Any other payments or credits due or becoming due the retailer or other person liable as the result of written or oral contracts for services or sales whether denominated as wages, salary, commission, bonus, or otherwise.",
    "(e) In the case of a financial institution, to be effective, the notice shall state the amount due from the taxpayer and shall be delivered, mailed, or served by electronic transmission or other electronic technology to the branch or office of the financial institution where the credits or other property is held, unless another branch or office is designated by the financial institution to receive the notice."]
  -- CA:11452@RTC11452.199999160
  | .ca11452 =>
    ["(a) Subject to the limitations in subdivisions (b) and (c), the board may, by notice of levy, served personally or by first-class mail, require all persons having in their possession, or under their control, any credits or other personal property belonging to a person as defined in this part who is liable for any amount under this part to withhold from those credits or other personal property the amount of any tax, interest, or penalties due from that person, or the amount of any liability incurred by him or her under this part, and to transmit the amount withheld to the board at those times as it may designate.",
    "(b) The person served shall continue to withhold pursuant to the notice of levy until the amount specified in the notice, including accrued interest, has been paid in full, until the notice is withdrawn, or until one year from the date the notice is received, whichever occurs first.",
    "(c) The amount required to be withheld is the lesser of the following:",
    "(1) The amount due stated on the notice.",
    "(2) The amount of each payment due or becoming due to the person liable during the period of the levy.",
    "(d) For the purposes of this section, “payments” does not include earnings, as defined in subdivision (a) of Section 706.001 of the Code of Civil Procedure, or funds in a deposit account, as defined in paragraph (29) of subdivision (a) of Section 9102 of the Commercial Code. “Payments” does include all of the following:",
    "(1) Payments due for services for independent contractors, dividends, rents, royalties, residuals, patent rights, and mineral or other natural rights.",
    "(2) Payments or credits due or becoming due periodically as a result of an enforceable obligation to the person liable for the tax.",
    "(3) Any other payments or credits due or becoming due the person liable as the result of written or oral contracts for services or sales whether denominated as wages, salary, commission, bonus, or otherwise.",
    "(e) In the case of a financial institution, to be effective, the notice shall state the amount due from the taxpayer and shall be delivered or mailed to the branch or office of the financial institution where the credits or other property is held, unless another branch or office is designated by the financial institution to receive the notice."]
  -- CA:38503@RTC38503.202247447
  | .ca38503 =>
    ["(a) Subject to the limitations in subdivisions (b) and (c), the department may, by notice of levy, served personally, by first-class mail, or by electronic transmission or other electronic technology, require all persons having in their possession, or under their control, any credits or other personal property belonging to a timber owner liable for any amount under this part to withhold from those credits or other personal property the amount of any tax, interest, or penalties due from that timber owner, or the amount of any liability incurred by the timber owner under this part, and to transmit the amount withheld to the department at those times as it may designate.",
    "(b) The person served shall continue to withhold pursuant to the notice of levy until the amount specified in the notice, including accrued interest, has been paid in full, until the notice is withdrawn, or until one year from the date the notice is received, whichever occurs first.",
    "(c) The amount required to be withheld is the lesser of the following:",
    "(1) The amount due stated on the notice.",
    "(2) The amount of each payment due or becoming due to the timber owner during the period of the levy.",
    "(d) For the purposes of this section, “payments” does not include earnings as that term is defined in subdivision (a) of Section 706.011 of the Code of Civil Procedure or funds in a deposit account as defined in paragraph (29) of subdivision (a) of Section 9102 of the Commercial Code. “Payments” does include all of the following:",
    "(1) Payments due for services for independent contractors, dividends, rents, royalties, residuals, patent rights, mineral or other natural rights.",
    "(2) Payments or credits due or becoming due periodically as a result of an enforceable obligation to the timber owner liable for the tax.",
    "(3) Any other payments or credits due or becoming due the timber owner as the result of written or oral contracts for services or sales whether denominated as wages, salary, commission, bonus, or otherwise.",
    "(e) In the case of a financial institution, to be effective, the notice shall state the amount due from the taxpayer and shall be delivered, mailed, or served by electronic transmission or other electronic technology to the branch or office of the financial institution where the credits or other property is held, unless another branch or office is designated by the financial institution to receive the notice."]
  -- CA:11511@RTC11511.198749819
  | .ca11511 =>
    ["At any time within four years after any person is delinquent in the payment of any amount, the board may forthwith collect the amount by its seizure of any property, real or personal, of the person and its sale of that property, or a sufficient part of it, at public auction to pay the amount due together with any interest or penalties imposed for the delinquency and any costs incurred on account of the seizure and sale."]
  -- CA:30355@RTC30355.200389011
  | .ca30355 =>
    ["Whenever any person is delinquent in the payment of the obligations imposed under this part, the board or its authorized representative may seize any property, real or personal, subject to the lien of the tax and thereafter sell the property, or a sufficient part of it, at public auction to pay the tax due together with any interest and penalties imposed for the delinquency and any costs incurred on account of the seizure and sale."]
  -- CA:32371@RTC32371.19551842
  | .ca32371 =>
    ["Whenever any taxpayer is delinquent in the payment of the tax, the board or its authorized representative may seize any property, real or personal, of the taxpayer, and sell at public auction the property seized, or a sufficient portion thereof, to pay the tax due, together with any penalties imposed for the delinquency and all costs that have been incurred on account of the seizure and sale."]
  -- CA:38551@RTC38551.1976176
  | .ca38551 =>
    ["At any time within three years after any person is delinquent in the payment of any amount, the board may forthwith collect the amount in the following manner: The board shall seize any property, real or personal, of the person and sell the property, or a sufficient part of it, at public auction to pay the amount due together with any interest or penalties imposed for the delinquency and any costs incurred on account of the seizure and sale."]
  -- CA:43431@RTC43431.19817563
  | .ca43431 =>
    ["Whenever any taxpayer is delinquent in the payment of the tax, the board, or its authorized representative, may seize any property, real or personal, of the taxpayer, and sell at public auction the property seized, or a sufficient portion thereof, to pay the tax due, together with any penalties imposed for the delinquency and all costs that have been incurred on account of the seizure and sale."]
  -- CA:45551@RTC45551.198713196
  | .ca45551 =>
    ["Whenever any fee payer is delinquent in the payment of the fee, the board, or its authorized representative, may seize any property, real or personal, of the fee payer, and sell at public auction the property seized, or a sufficient portion thereof, to pay the fee due, together with any penalties imposed for the delinquency and all costs that have been incurred on account of the seizure and sale."]
  -- CA:46441@RTC46441.19913006
  | .ca46441 =>
    ["Whenever any feepayer is delinquent in the payment of the fee, the board or its authorized representative may seize any property, real or personal, of the feepayer, and sell at public auction the property seized, or a sufficient portion thereof, to pay the fee due, together with any penalties imposed for the delinquency and all costs that have been incurred on account of the seizure and sale."]
  -- CA:50128@RTC50128.198914426
  | .ca50128 =>
    ["Whenever any fee payer is delinquent in the payment of the fee, the board, or its authorized representative, may seize any property, real or personal, of the fee payer, and sell at public auction the property seized, or a sufficient portion of the property, to pay the fee due, together with any penalties imposed for the delinquency and all costs that have been incurred on account of the seizure and sale."]
  -- CA:55181@RTC55181.19924071
  | .ca55181 =>
    ["Whenever any feepayer is delinquent in the payment of the fee, the board, or its authorized representative, may seize any property, real or personal, of the feepayer, and sell at public auction the property seized, or a sufficient portion thereof, to pay the fee due, together with any penalties imposed for the delinquency and all costs that have been incurred on account of the seizure and sale."]
  -- CA:60461@RTC60461.199491217
  | .ca60461 =>
    ["Whenever any person is delinquent in the payment of the obligations imposed under this part, the board or its authorized representative may seize any property, real or personal, subject to the lien of the tax and thereafter sell the property, or a sufficient part of it, at public auction to pay the tax due together with any interest and penalties imposed for the delinquency and any costs incurred on account of the seizure and sale."]
  -- CA:60462.5@RTC60462.5.199491217
  | .ca60462x5 =>
    ["The board may seize any qualified motor vehicle subject to the lien of the tax and thereafter sell the qualified motor vehicle at private sale to pay the tax due, together with any interest and penalties imposed for the delinquency and any costs incurred on account of the seizure and sale."]
  -- CA:7891@RTC7891.2000105318
  | .ca7891 =>
    ["Whenever any supplier is delinquent in the payment of the tax, the Controller or his or her authorized representative may forthwith collect the tax due in the following manner: The Controller shall seize any property, real or personal, of the supplier, and thereafter sell the property, or a sufficient part of it, at public auction to pay the tax due together with any penalties, interest and any costs incurred on account of the seizure and sale."]
  -- CA:9011@RTC9011.19572129
  | .ca9011 =>
    ["Whenever any user is delinquent in the payment of the obligations imposed under this part, the board or its authorized representative may collect the amount due in the following manner: The board may seize any property, real or personal, subject to the lien of the tax and thereafter sell the property, or a sufficient part of it, at public auction to pay the tax due together with any interest and penalties imposed for the delinquency and any cost incurred on account of the seizure and sale."]
  -- CA:9012.5@RTC9012.5.19572129
  | .ca9012x5 =>
    ["The board may seize any motor vehicle subject to the lien of the tax and thereafter sell the vehicle at private sale to pay the tax due, together with any interest and penalties imposed for the delinquency and any cost incurred on account of the seizure and sale."]
  -- CA:6796@RTC6796.1943889
  | .ca6796 =>
    ["At any time within three years after any person is delinquent in the payment of any amount, the board may forthwith collect the amount in the following manner: The board shall seize any property, real or personal, of the person and sell the property, or a sufficient part of it, at public auction to pay the amount due together with any interest or penalties imposed for the delinquency and any costs incurred on account of the seizure and sale.",
    "Any seizure made to collect a sales tax due shall be only of property of the retailer not exempt from execution under the provisions of the Code of Civil Procedure."]
end TaxLaw.StateProcedureFuelLienPriorityLaw
