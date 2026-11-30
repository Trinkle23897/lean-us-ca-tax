import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.StateProcedureIncomeCreditInterestLaw
open Lean

inductive Code where
  | ca19325
  | ca19340
  | ca19341
  | ca19349
  | ca19391
  | ca19043
  | ca19051
  | ca19368
  | ca19411
  | ca19031
  | ca19032
  | ca19033
  | ca19034
  | ca19035
  | ca19036
  | ca19041
  | ca19042
  | ca19043x5
  | ca19044
  | ca19045
  | ca19046
  | ca19047
  | ca19048
  | ca19049
  | ca19050
  | ca19104
  | ca7251
  | ca7251x1
  | ca7252
  | ca7253
  | ca7262x3
  | ca7285
  | ca7285x3
  | ca7285x5
  | ca7285x8
  | ca7285x9
  | ca7285x91
  | ca7285x92
  | ca7262x2
  | ca7265
  | ca7270
  | ca7270x5
  | ca7286x01
  | ca7286x03
  | ca7286x27
  | ca7287x11
  | ca7287x13
  | ca7287x15
  | ca7287x17
  | ca7287x19
  | ca7287x20
  | ca7287x24
  | ca7287x25
  | ca7287x26
  | ca7287x27
  | ca7287x29
  | ca7287x30
  | ca7287x31
  | ca7287x18
  | ca7294x7
  | ca7287x22
  | ca7287x28
  | ca7292x2
  | ca7292x4
  | ca7292x42
  | ca7292x9x1
  | ca7292x5
  | ca7292x8
  | ca7293
  | ca7294x1
  | ca7294x3
  | ca7294x5
  | ca7295
  | ca7297
  | ca7299
  | ca7300
  | ca7300x3
  | ca7300x5
  | ca7286x02
  | ca7286x28
  | ca7287x12
  | ca7287x14
  | ca7287x16
  | ca7292x3
  | ca7292x41
  | ca7292x43
  | ca7292x9x2
  | ca7292x6
  | ca7294
  | ca7294x2
  | ca7294x4
  | ca7296
  | ca7298
  | ca7300x1
  | ca7300x4
  | ca7300x6
  | ca7286x20
  | ca7286x21
  | ca7286x24
  | ca7286x25
  | ca7286x26
  | ca7286x44
  | ca7286x45
  | ca7286x48
  | ca7286x50
  | ca7286x52
  | ca7286x60
  | ca7286x70
  | ca7286x75
  | ca7286x80
  | ca7290
  | ca7286x43
  | ca7286x55
  | ca7286x59
  | ca7286x90
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .ca19325 => "19325"
  | .ca19340 => "19340"
  | .ca19341 => "19341"
  | .ca19349 => "19349"
  | .ca19391 => "19391"
  | .ca19043 => "19043"
  | .ca19051 => "19051"
  | .ca19368 => "19368"
  | .ca19411 => "19411"
  | .ca19031 => "19031"
  | .ca19032 => "19032"
  | .ca19033 => "19033"
  | .ca19034 => "19034"
  | .ca19035 => "19035"
  | .ca19036 => "19036"
  | .ca19041 => "19041"
  | .ca19042 => "19042"
  | .ca19043x5 => "19043.5"
  | .ca19044 => "19044"
  | .ca19045 => "19045"
  | .ca19046 => "19046"
  | .ca19047 => "19047"
  | .ca19048 => "19048"
  | .ca19049 => "19049"
  | .ca19050 => "19050"
  | .ca19104 => "19104"
  | .ca7251 => "7251"
  | .ca7251x1 => "7251.1"
  | .ca7252 => "7252"
  | .ca7253 => "7253"
  | .ca7262x3 => "7262.3"
  | .ca7285 => "7285"
  | .ca7285x3 => "7285.3"
  | .ca7285x5 => "7285.5"
  | .ca7285x8 => "7285.8"
  | .ca7285x9 => "7285.9"
  | .ca7285x91 => "7285.91"
  | .ca7285x92 => "7285.92"
  | .ca7262x2 => "7262.2"
  | .ca7265 => "7265"
  | .ca7270 => "7270"
  | .ca7270x5 => "7270.5"
  | .ca7286x01 => "7286.01"
  | .ca7286x03 => "7286.03"
  | .ca7286x27 => "7286.27"
  | .ca7287x11 => "7287.11"
  | .ca7287x13 => "7287.13"
  | .ca7287x15 => "7287.15"
  | .ca7287x17 => "7287.17"
  | .ca7287x19 => "7287.19"
  | .ca7287x20 => "7287.20"
  | .ca7287x24 => "7287.24"
  | .ca7287x25 => "7287.25"
  | .ca7287x26 => "7287.26"
  | .ca7287x27 => "7287.27"
  | .ca7287x29 => "7287.29"
  | .ca7287x30 => "7287.30"
  | .ca7287x31 => "7287.31"
  | .ca7287x18 => "7287.18"
  | .ca7294x7 => "7294.7"
  | .ca7287x22 => "7287.22"
  | .ca7287x28 => "7287.28"
  | .ca7292x2 => "7292.2"
  | .ca7292x4 => "7292.4"
  | .ca7292x42 => "7292.42"
  | .ca7292x9x1 => "7292.9.1"
  | .ca7292x5 => "7292.5"
  | .ca7292x8 => "7292.8"
  | .ca7293 => "7293"
  | .ca7294x1 => "7294.1"
  | .ca7294x3 => "7294.3"
  | .ca7294x5 => "7294.5"
  | .ca7295 => "7295"
  | .ca7297 => "7297"
  | .ca7299 => "7299"
  | .ca7300 => "7300"
  | .ca7300x3 => "7300.3"
  | .ca7300x5 => "7300.5"
  | .ca7286x02 => "7286.02"
  | .ca7286x28 => "7286.28"
  | .ca7287x12 => "7287.12"
  | .ca7287x14 => "7287.14"
  | .ca7287x16 => "7287.16"
  | .ca7292x3 => "7292.3"
  | .ca7292x41 => "7292.41"
  | .ca7292x43 => "7292.43"
  | .ca7292x9x2 => "7292.9.2"
  | .ca7292x6 => "7292.6"
  | .ca7294 => "7294"
  | .ca7294x2 => "7294.2"
  | .ca7294x4 => "7294.4"
  | .ca7296 => "7296"
  | .ca7298 => "7298"
  | .ca7300x1 => "7300.1"
  | .ca7300x4 => "7300.4"
  | .ca7300x6 => "7300.6"
  | .ca7286x20 => "7286.20"
  | .ca7286x21 => "7286.21"
  | .ca7286x24 => "7286.24"
  | .ca7286x25 => "7286.25"
  | .ca7286x26 => "7286.26"
  | .ca7286x44 => "7286.44"
  | .ca7286x45 => "7286.45"
  | .ca7286x48 => "7286.48"
  | .ca7286x50 => "7286.50"
  | .ca7286x52 => "7286.52"
  | .ca7286x60 => "7286.60"
  | .ca7286x70 => "7286.70"
  | .ca7286x75 => "7286.75"
  | .ca7286x80 => "7286.80"
  | .ca7290 => "7290"
  | .ca7286x43 => "7286.43"
  | .ca7286x55 => "7286.55"
  | .ca7286x59 => "7286.59"
  | .ca7286x90 => "7286.90"

def Code.words : Code → List String
  -- CA:19325@RTC19325.19933126
  | .ca19325 =>
    ["No interest shall be allowed or paid with respect to a claim for credit or refund based upon an overpayment which is the result of federal law, including treaties, which reduces taxes for taxable years prior to the enactment date of the federal law or the approval date of the treaty."]
  -- CA:19340@RTC19340.199760536
  | .ca19340 =>
    ["Interest shall be allowed and paid on any overpayment in respect of any tax, at the adjusted annual rate established pursuant to Section 19521 as follows:",
    "(a) In the case of a credit, from the date of the overpayment to the due date of the amount for which the credit is allowed. Any interest allowed on any credit shall first be credited on any amounts due from the taxpayer under Part 10 (commencing with Section 17001), this part, or Part 11 (commencing with Section 23001).",
    "(b) In the case of a refund, including a refund in excess of tax liability as prescribed in subdivision (j) of Section 17053.5, from the date of the overpayment to a date preceding the date of the refund warrant by not more than 30 days, the date to be determined by the Franchise Tax Board."]
  -- CA:19341@RTC19341.19933126
  | .ca19341 =>
    ["(a) Except as provided in subdivisions (b), (c), and (d), if any overpayment of tax is refunded or credited within 90 days after the return is filed, or within 90 days after the last day prescribed for filing the return of tax (determined without regard to any extension of time for filing the return), whichever is later, no interest shall be allowed under Section 19340 on the overpayment.",
    "For the purposes of this section, “overpayment of tax” includes a refund in excess of tax liability as prescribed in subdivision (j) of Section 17053.5.",
    "(b) In the case of returns which set forth no determination or amount of tax liability, or credits other than that allowed under Section 17053.5, and which are filed solely for the purpose of claiming the renter credit, no interest shall be allowed on refunds made within 90 days from the date on which the return is filed, or within 90 days after the last day prescribed for filing the return, whichever is later. This subdivision applies only when communication with the claimant or other verification is necessary to determine entitlement to the claimed credit.",
    "(c) In the case of an individual or fiduciary taxable under Part 10 (commencing with Section 17001), for the 1982 taxable year and each taxable year thereafter, the 90-day time periods specified in subdivision (a) shall be 45 days.",
    "(d) In the case of a return of tax which is filed after the last date prescribed for filing the return (determined with regard to extensions), no interest shall be allowed or paid for any day before the date on which the return is filed."]
  -- CA:19349@RTC19349.19933126
  | .ca19349 =>
    ["A payment not made incident to a bona fide and orderly discharge of an actual liability or one reasonably assumed to be imposed by law, is not an overpayment for the purposes of Section 19340 and interest is not payable thereon."]
  -- CA:19391@RTC19391.19933126
  | .ca19391 =>
    ["In any judgment of any court rendered for any overpayment, interest shall be allowed at the adjusted annual rate established pursuant to Section 19521 upon the amount of the overpayment, from the date of the payment or collection thereof to the date of allowance of credit on account of the judgment or to a date preceding the date of the refund warrant by not more than 30 days, the date to be determined by the Franchise Tax Board."]
  -- CA:19043@RTC19043.20011912
  | .ca19043 =>
    ["(a) For purposes of this part, “deficiency” means the amount by which the tax imposed by Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) exceeds the excess of—",
    "(1) The sum of—",
    "(A) The amount shown as the tax by the taxpayer on an original or amended return, if an original or amended return was filed, plus",
    "(B) The amounts previously assessed (or collected without assessment) as a deficiency, over—",
    "(2) The amount of rebates, as defined in paragraph (2) of subdivision (b), made.",
    "(b) For purposes of this section:",
    "(1) The tax imposed by Part 10 (commencing with Section 17001) and Part 11 (commencing with Section 23001) and the tax shown on an original or amended return shall both be determined without regard to payments on account of estimated tax, and without regard to the credit under Section 19002.",
    "(2) “Rebate” means so much of an abatement, credit, refund, or other repayment, as was made on the ground that the tax imposed by Part 10 (commencing with Section 17001) or Part 11 (commencing with Section 23001) was less than the excess of the amount specified in paragraph (1) of subdivision (a) over the rebates previously made."]
  -- CA:19051@RTC19051.19933126
  | .ca19051 =>
    ["Any amount of tax in excess of that disclosed by the return, due to a mathematical error, notice of which has been mailed to the taxpayer, is not a deficiency assessment. The taxpayer has no right of protest or appeal based on that notice; however, the amount of tax erroneously omitted in the return may be assessed and collected in the manner provided in this part as in the case of deficiency assessments."]
  -- CA:19368@RTC19368.20082343
  | .ca19368 =>
    ["(a) If the Franchise Tax Board makes or allows a refund or credit that it determines to be erroneous, in whole or in part, the amount erroneously made or allowed may be assessed and collected after notice and demand pursuant to Section 19051 (pertaining to mathematical errors), except that the rights of protest and appeal shall apply with respect to amounts assessable as deficiencies without regard to the running of any period of limitations provided elsewhere in this part. Notice and demand for repayment must be made within two years after the refund or credit was made or allowed, or during the period within which the Franchise Tax Board may mail a notice of proposed deficiency assessment, whichever period expires the later. Abatement of interest on an amount due under this section is governed by subdivision (c) of Section 19104.",
    "(b) (1) This section shall also apply to a misdirected refund. For purposes of this subdivision, a “misdirected refund” means a direct deposit refund that was deposited in the account of a person other than the taxpayer entitled to that refund. A misdirected refund does not include any refund caused by Franchise Tax Board error, which is an erroneous refund under subdivision (a).",
    "(2) This subdivision shall only apply if the Franchise Tax Board determines that all of the following conditions have been satisfied:",
    "(A) A taxpayer filed a tax return that designated one or more direct deposit refunds.",
    "(B) The taxpayer, tax preparer, or electronic return originator entered an incorrect financial institution account or routing number that resulted in all or a portion of the refund not being received, directly or indirectly, by the taxpayer due the refund.",
    "(C) The taxpayer did not receive the refund.",
    "(D) The recipient of the misdirected refund was not entitled to the refund.",
    "(3) Before any credit of the misdirected refund is allowed to the taxpayer, the taxpayer shall provide one or more of the following to the Franchise Tax Board, upon written request by the board:",
    "(A) An affidavit from the taxpayer that the taxpayer notified the financial institution that the taxpayer, tax preparer, or electronic return originator entered an incorrect financial institution account or routing number and that the state-issued refund was directly deposited into an account not owned, directly or indirectly, by the taxpayer entitled to the refund.",
    "(B) An affidavit from the taxpayer indicating that neither the taxpayer nor the taxpayer’s representative has custody or control, directly or indirectly, over the account at the financial institution that received the direct deposit refund.",
    "(C) An affidavit from the taxpayer indicating that neither the taxpayer nor the taxpayer’s representative has received reimbursement of the refund moneys from any source.",
    "(4) The Franchise Tax Board shall mail notice and demand for repayment as prescribed in subdivision (a) to the recipient of the misdirected refund at the last known address.",
    "(5) Effective on the date the notice and demand for repayment to the recipient is mailed to the recipient, the taxpayer’s account shall be credited with the amount of the misdirected refund.",
    "(6) This subdivision shall apply to any misdirected refund deposited on or after January 1, 2009."]
  -- CA:19411@RTC19411.20082344
  | .ca19411 =>
    ["(a) The Franchise Tax Board may recover any refund or credit or any portion thereof that is erroneously made or allowed to the taxpayer or any third party, including where the taxpayer or a related party caused, in any way, that erroneous refund, together with interest at the adjusted annual rate established pursuant to Section 19521, in an action brought in a court of competent jurisdiction in the County of Sacramento in the name of the people of the State of California within whichever of the following periods expires the later:",
    "(1) Two years after the refund or credit was made.",
    "(2) During the period within which the Franchise Tax Board may mail a notice of proposed deficiency assessment.",
    "(b) Abatement of interest under this section is governed by subdivision (c) of Section 19104."]
  -- CA:19031@RTC19031.19933126
  | .ca19031 =>
    ["The Franchise Tax Board may proceed under this article or Article 5 (commencing with Section 19081) whether or not it requires a return as an amended return under Section 18622."]
  -- CA:19032@RTC19032.19933126
  | .ca19032 =>
    ["As soon as practicable after the return is filed, the Franchise Tax Board shall examine it and shall determine the correct amount of the tax."]
  -- CA:19033@RTC19033.20072811
  | .ca19033 =>
    ["(a) If the Franchise Tax Board determines that the tax disclosed by the taxpayer on an original or amended return, including an amended return reporting federal adjustments pursuant to Section 18622, is less than the tax disclosed by its examination, it shall mail notice to the taxpayer of the deficiency proposed to be assessed. In no case shall the determination of the deficiency be arbitrary or without foundation.",
    "(b) (1) Except as provided in paragraph (2), the Franchise Tax Board, in connection with the determination described in subdivision (a), shall examine the original or amended return or related electronically stored return data.",
    "(2) If the return or return data described in paragraph (1) has been destroyed or cannot be located after reasonable effort, the Franchise Tax Board shall request the taxpayer to provide a paper or electronic copy of the return. If the taxpayer fails to provide a copy within 30 days, which may be extended an additional 30 days for reasonable cause, from the date of the request, paragraph (1) shall not apply.",
    "(c) As used in this section, “electronically stored return data” means an electronic record of line items from an original or amended return and accompanying schedules that is routinely created as a return is processed.",
    "(d) The amendments to this section made by Chapter 414 of the Statutes of 2000 shall apply to notices of deficiencies proposed to be assessed issued on or after January 1, 2001.",
    "(e) The notice described in subdivision (a) shall be mailed in a manner that includes a postmark. For purposes of this subdivision, postmark means a postal marking made on a letter, package, or postcard indicating the date on which the item is delivered to the United States Postal Service.",
    "(f) The amendments made to this section by the act adding this subdivision shall apply to notices of deficiencies proposed to be assessed issued on or after January 1, 2008."]
  -- CA:19034@RTC19034.199993110
  | .ca19034 =>
    ["(a) Each notice shall set forth the reasons for the proposed deficiency assessment and the computation thereof.",
    "(b) Each notice shall include the date determined by the Franchise Tax Board as the last day on which the taxpayer may file a written protest pursuant to Section 19041. Failure to include this date shall not invalidate a notice that is otherwise valid.",
    "(c) The amendments made by the act adding this subdivision shall apply to any notice mailed after December 31, 1999."]
  -- CA:19035@RTC19035.201650108
  | .ca19035 =>
    ["In the case of a joint return filed by spouses, the notice of proposed deficiency assessment may be a single joint notice, except that if the Franchise Tax Board is notified by either spouse that separate residences have been established, it shall mail to each spouse, in lieu of the single joint notice, duplicate originals of the joint notice."]
  -- CA:19036@RTC19036.19933126
  | .ca19036 =>
    ["Notwithstanding any provision to the contrary, any interest, penalty or addition to tax, imposed under Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part may be assessed and collected in the same manner as if it were a deficiency."]
  -- CA:19041@RTC19041.199993111
  | .ca19041 =>
    ["(a) Within 60 days after the mailing of each notice of proposed deficiency assessment the taxpayer may file with the Franchise Tax Board a written protest against the proposed deficiency assessment, specifying in the protest the grounds upon which it is based.",
    "(b) Any protest filed with the Franchise Tax Board on or before the last date specified for filing that protest by the Franchise Tax Board in the notice of proposed deficiency assessment (according to Section 19034) shall be treated as timely filed.",
    "(c) The amendments made by the act adding this subdivision shall apply to any notice mailed after December 31, 1999."]
  -- CA:19042@RTC19042.19933126
  | .ca19042 =>
    ["If no protest is filed, the amount of the proposed deficiency assessment becomes final upon the expiration of the 60-day period provided in Section 19041."]
  -- CA:19043.5@RTC19043.5.20011913
  | .ca19043x5 =>
    ["(a) (1) If the Franchise Tax Board determines that the amount of a carryover disclosed by the taxpayer on an original or amended return, including an amended return reporting federal adjustments pursuant to Section 18622, is more than the amount of the carryover disclosed by its own examination, it may mail a notice or notices to the taxpayer of the proposed carryover adjustment and the proposed adjusted carryover amount.",
    "(2) For purposes of this section, “carryover” means the amount of a credit, loss, deduction, or other item that is shown on an original or amended return for carry forward to a subsequent taxable year.",
    "(b) Except as otherwise provided in this section, the provisions of this article applicable to a proposed deficiency assessment shall be applicable to a proposed adjusted carryover amount, including protest and appeal rights as if that proposed adjusted carryover amount were a proposed deficiency assessment.",
    "(c) (1) A proposed adjusted carryover amount shall become a final adjusted carryover amount under this section following a determination of the board regarding that proposed adjusted carryover amount that becomes final pursuant to the provisions of Section 19048.",
    "(2) A final adjusted carryover amount shall be binding and conclusive with respect to the amount of that carryover for purposes of Part 10 (commencing with Section 17001), this part, and Part 11 (commencing with Section 23001), except in the following circumstances:",
    "(A) In the event of fraud, malfeasance, or misrepresentation of a material fact.",
    "(B) Subject to any provision of the Revenue and Taxation Code that expressly provides that effect be given to that provision notwithstanding any other law or rule of law.",
    "(C) Subject to any law that is, or becomes, operative with respect to a taxable year affected by the final adjusted carryover amount.",
    "(D) Subject to any final federal adjustment that is made with respect to the taxpayer’s federal income tax liability for a taxable year affected by the final adjusted carryover amount.",
    "(E) In an action brought pursuant to provisions of Section 19382.",
    "(d) (1) In any case where there is a final adjusted carryover amount with respect to a carryover, the taxpayer shall report that final adjusted carryover amount on an original or amended return for any subsequent year.",
    "(2) If a taxpayer fails to comply with paragraph (1), then any adjustment required to make the amount of the carryover shown on the return for any year consistent with the final adjusted carryover amount shall be treated as arising out of a mathematical error and assessed and collected under Section 19051.",
    "(e) Except as provided in subdivision (c), this section shall not affect the determination, issuance, assessment, collection, or validity of a deficiency assessment under this part."]
  -- CA:19044@RTC19044.199593887
  | .ca19044 =>
    ["(a) If a protest is filed, the Franchise Tax Board shall reconsider the assessment of the deficiency and, if the taxpayer has so requested in his or her protest, shall grant the taxpayer or his or her authorized representatives an oral hearing. Chapter 4.5 (commencing with Section 11400) of Part 1 of Division 3 of Title 2 of the Government Code does not apply to a hearing under this subdivision.",
    "(b) The Franchise Tax Board may act on the protest in whole or in part. In the event the Franchise Tax Board acts on the protest in part only, the remaining part of the protest shall continue to be under protest until the Franchise Tax Board acts on that part."]
  -- CA:19045@RTC19045.199993112
  | .ca19045 =>
    ["(a) The Franchise Tax Board’s action upon the protest, whether in whole or in part, is final upon the expiration of 30 days from the date when it mails notice of its action to the taxpayer, unless within that 30-day period the taxpayer appeals in writing from the action of the Franchise Tax Board to the board.",
    "(b) (1) The Franchise Tax Board’s notice of action upon protest shall include the date determined by the Franchise Tax Board as the last day on which the taxpayer may file an appeal with the board.",
    "(2) Any appeal to the board filed by the taxpayer on or before the date for filing an appeal specified in the notice (pursuant to paragraph (1)) shall be treated as timely filed.",
    "(c) This section shall apply to any notice mailed after December 31, 1999."]
  -- CA:19046@RTC19046.19933126
  | .ca19046 =>
    ["Two copies of the appeal and two copies of any supporting documents shall be addressed and mailed to the State Board of Equalization at Sacramento, California. Upon receipt of the appeal, the board shall provide one copy of the appeal and one copy of any supporting documents to the Franchise Tax Board at Sacramento, California."]
  -- CA:19047@RTC19047.19933126
  | .ca19047 =>
    ["The board shall hear and determine the appeal and thereafter shall forthwith notify the taxpayer and the Franchise Tax Board of its determination and the reasons therefor."]
  -- CA:19048@RTC19048.19933126
  | .ca19048 =>
    ["The board’s determination becomes final upon the expiration of 30 days from the time of the determination unless within the 30-day period the taxpayer or the Franchise Tax Board files a petition for rehearing with the board. In that event the determination becomes final upon the expiration of 30 days from the time the board issues its opinion on the petition."]
  -- CA:19049@RTC19049.20072812
  | .ca19049 =>
    ["(a) When a deficiency is determined and the assessment becomes final, the Franchise Tax Board shall mail notice and demand to the taxpayer for the payment thereof. The deficiency assessed is due and payable at the expiration of 15 days from the date of the notice and demand.",
    "(b) The amendments made by Chapter 600 of the Statutes of 1997 are operative for notices issued on or after January 1, 1998.",
    "(c) The notice described in subdivision (a) shall be mailed in a manner that includes a postmark. For purposes of this subdivision, postmark means a postal marking made on a letter, package, or postcard indicating the date on which the item is delivered to the United States Postal Service.",
    "(d) The amendments made to this section by the act adding this subdivision are operative for notices issued on or after January 1, 2008."]
  -- CA:19050@RTC19050.19933126
  | .ca19050 =>
    ["A certificate by the Franchise Tax Board or of the board, as the case may be, of the mailing of the notices specified in this article is prima facie evidence of the assessment of the deficiency and of the giving of the notices."]
  -- CA:19104@RTC19104.20034552
  | .ca19104 =>
    ["(a) The Franchise Tax Board may abate all or any part of any of the following:",
    "(1) Any interest on a deficiency or related to a proposed deficiency to the extent that interest is attributable in whole or in part to any unreasonable error or delay by an officer or employee of the Franchise Tax Board (acting in his or her official capacity) in performing a ministerial or managerial act.",
    "(2) Any interest on a payment of any tax described in Section 19033 to the extent that any delay in that payment is attributable to an officer or employee of the Franchise Tax Board (acting in his or her official capacity) being dilatory in performing a ministerial or managerial act.",
    "(3) Any interest accruing from a deficiency based on a final federal determination of tax, for the same period that interest was abated on the related federal deficiency amount under Section 6404(e) of the Internal Revenue Code, and the error or delay occurred on or before the issuance of the final federal determination. This subparagraph shall apply to any ministerial act for which the interest accrued after September 25, 1987, or for any managerial act applicable to a taxable year beginning on or after January 1, 1998, for which the Franchise Tax Board may propose an assessment or allow a claim for refund.",
    "(b) For purposes of subdivision (a):",
    "(1) Except as provided in paragraph (3), an error or delay shall be taken into account only if no significant aspect of that error or delay can be attributed to the taxpayer involved and after the Franchise Tax Board has contacted the taxpayer in writing with respect to that deficiency or payment.",
    "(2) (A) Except as provided in paragraph (4), after the Franchise Tax Board mails its notice of determination not to abate interest, a taxpayer may appeal the Franchise Tax Board’s determination to the State Board of Equalization within the following periods:",
    "(i) Thirty days in the case of any unpaid interest described under subdivision (a).",
    "(ii) Ninety days in the case of any paid interest described under subdivision (a).",
    "(B) The State Board of Equalization shall have jurisdiction over the appeal to determine whether the Franchise Tax Board’s failure to abate interest under this section was an abuse of discretion, and may order an abatement.",
    "(C) Except for clauses (i) and (ii) of subparagraph (A), the provisions of this paragraph are operative for requests for abatement of interest made on or after January 1, 1998. The provisions of clauses (i) and (ii) of subparagraph (A) shall apply to requests for abatement of interest made on or after January 1, 2001, in accordance with subdivision (d).",
    "(3) If the Franchise Tax Board fails to mail its notice of determination on a request to abate interest within six months after the request is filed, the taxpayer may consider that the Franchise Tax Board has determined not to abate interest and appeal that determination to the board. This paragraph shall not apply to requests for abatement of interest made pursuant to paragraph (4).",
    "(4) A request for abatement of interest related to a proposed deficiency may be made with the written protest of the underlying proposed deficiency filed pursuant to Section 19041 or with an appeal to the board under Section 19045 in the form and manner required by the Franchise Tax Board. The action of the Franchise Tax Board denying any portion of the request for abatement of interest relating to the proposed deficiency shall be considered as part of the appeal of the action of the Franchise Tax Board on the protest of the proposed deficiency. If the taxpayer filed an appeal from the Franchise Tax Board’s action on the protest of a proposed deficiency and the deficiency is final pursuant to Section 19048, the taxpayer may not thereafter request an abatement of interest accruing prior to the time the deficiency is final. However, the taxpayer may thereafter request an abatement pursuant to this section limited to interest accruing after the deficiency is final.",
    "(c) The Franchise Tax Board shall abate the assessment of all interest on any erroneous refund for which an action for recovery is provided under Section 19411 until 30 days after the date demand for repayment is made, unless the taxpayer (or a related party) has in any way caused that erroneous refund.",
    "(d) The amendments made to this section by Chapter 863 of the Statutes of 2000 shall apply to requests for abatement of interest and appeals made on or after January 1, 2001.",
    "(e) Except as provided in subparagraph (C) of paragraph (2) of subdivision (b), the amendments made by Chapter 600 of the Statutes of 1997 are operative with respect to taxable years beginning on or after January 1, 1998."]
  -- CA:7251@RTC7251.196924
  | .ca7251 =>
    ["This part is known and may be cited as the “Transactions and Use Tax Law.”"]
  -- CA:7251.1@RTC7251.1.20037091
  | .ca7251x1 =>
    ["The combined rate of all taxes imposed in accordance with this part in any county may not exceed 2 percent. No tax shall be considered to be in accordance with this part if, upon its adoption, the combined rate in the county will exceed 2 percent."]
  -- CA:7252@RTC7252.20073429
  | .ca7252 =>
    ["“District,” as used in this part, means any city, county, city and county, or other governmental entity authorized, to impose transaction and use taxes pursuant to this part."]
  -- CA:7253@RTC7253.196924
  | .ca7253 =>
    ["“Transaction” or “transactions” as used in this part have the same meaning respectively as the words “sale” or “sales,” and the word “transactor” as used in this part has the same meaning as “seller,” as “sale” or “sales” and “seller” are used in Part 1 (commencing with Section 6001) of this division."]
  -- CA:7262.3@RTC7262.3.20074303
  | .ca7262x3 =>
    ["Notwithstanding any other provision of law, the Santa Clara Valley Transportation Authority may adopt an ordinance imposing a transactions and use tax at a rate of 0.125 percent, provided that all other provisions of this part and Article 9 (commencing with Section 100250) of Chapter 5 of Part 12 of the Public Utilities Code are complied with by the Santa Clara Valley Transportation Authority."]
  -- CA:7285@RTC7285.20141481
  | .ca7285 =>
    ["The board of supervisors of any county may levy, increase, or extend a transactions and use tax throughout the entire county or within the unincorporated area of the county for general purposes at a rate of 0.125 percent or a multiple thereof, if the ordinance proposing that tax is approved by a two-thirds vote of all members of the board of supervisors and the tax is approved by a majority vote of the qualified voters of the entire county if levied on the entire county or the unincorporated area of the county if levied on the unincorporated area of the county, voting in an election on the issue. The board of supervisors may levy, increase, or extend more than one transaction and use tax under this section, if the adoption of each tax is in the manner prescribed in this section. The transactions and use tax shall conform to Part 1.6 (commencing with Section 7251). The revenues derived from the imposition of a tax pursuant to this section shall only be used for general purposes within the area for which the tax was approved by the qualified voters."]
  -- CA:7285.3@RTC7285.3.201376184
  | .ca7285x3 =>
    ["The combined rate of all taxes imposed in any county pursuant to this chapter and pursuant to Part 1.6 (commencing with Section 7251) shall not exceed the rate specified in Section 7251.1."]
  -- CA:7285.5@RTC7285.5.20141482
  | .ca7285x5 =>
    ["(a) As an alternative to the procedure set forth in Section 7285, the board of supervisors of any county may levy, increase, or extend a transactions and use tax throughout the entire county or within the unincorporated area of the county, as applicable, for specific purposes. The tax may be levied, increased, or extended at a rate of 0.125 percent, or a multiple thereof, for the purpose for which it is established, if all of the following requirements are met:",
    "(1) The ordinance proposing that tax is approved by a two-thirds vote of all members of the board of supervisors and is subsequently approved by a two-thirds vote of the qualified voters of the entire county if levied on the entire county or the unincorporated area of the county if levied on the unincorporated area of the county, voting in an election on the issue.",
    "(2) The transactions and use tax conforms to the Transactions and Use Tax Law Part 1.6 (commencing with Section 7251).",
    "(3) The ordinance includes an expenditure plan describing the specific projects for which the revenues from the tax may be expended.",
    "(b) A county shall be deemed to be an authority for purposes of Chapter 1 (commencing with Section 55800) of Part 3 of Division 2 of Title 5 of the Government Code.",
    "(c) The revenues derived from the imposition of a tax pursuant to this section shall only be used for specific purposes within the area for which the tax was approved by the qualified voters."]
  -- CA:7285.8@RTC7285.8.19913693
  | .ca7285x8 =>
    ["(a) In addition to any authority established pursuant to Section 7285.5, the Board of Supervisors of the County of San Mateo may establish an authority for the support of public elementary and secondary education in that county. Any authority so established may impose a transactions and use tax at a rate of 0.5 percent for the support of public elementary and secondary education in the County of San Mateo, if all of the following requirements are met:",
    "(1) The ordinance proposing that tax is approved by a two-thirds vote of the governing board of the authority, and is subject to any otherwise applicable voter approval requirement.",
    "(2) The ordinance proposing that tax requires that revenues derived from the tax be allocated only for purposes of public elementary and secondary education within the County of San Mateo. Revenues from the tax, to the extent the tax exceeds the rate authorized under Section 7251.1, shall not be expended in any manner that increases any entitlement to state funding on the part of any local educational agency.",
    "(3) The transactions and use tax conforms to Part 1.6 (commencing with Section 7251).",
    "(b) (1) Revenues from any tax imposed pursuant to this section shall not be considered “allocated local proceeds of taxes” pursuant to Section 41202 of the Education Code or paragraph (2) of subdivision (b) of Section 8 of Article XVI of the California Constitution.",
    "(2) Revenues from any tax imposed pursuant to this section shall supplement, and shall not be offset against, the allocations made pursuant to Section 2558 or 42238 of the Education Code."]
  -- CA:7285.9@RTC7285.9.20111763
  | .ca7285x9 =>
    ["The governing body of any city may levy, increase, or extend a transactions and use tax for general purposes at a rate of 0.125 percent or a multiple thereof, if the ordinance proposing that tax is approved by a two-thirds vote of all members of that governing body and the tax is approved by a majority vote of the qualified voters of the city voting in an election on the issue. The governing body may levy, increase, or extend more than one transaction and use tax under this section, if the adoption of each tax is in the manner prescribed in this section. The transactions and use tax shall conform to Part 1.6 (commencing with Section 7251)."]
  -- CA:7285.91@RTC7285.91.201892187
  | .ca7285x91 =>
    ["As an alternative to the procedure set forth in Section 7285.9, the governing body of any city may levy, increase, or extend a transactions and use tax for specific purposes. The tax may be levied, increased, or extended at a rate of 0.125 percent, or a multiple thereof, for the purpose for which it is established, if all of the following requirements are met:",
    "(a) The ordinance proposing that tax is approved by a two-thirds vote of all members of the governing body and is subsequently approved by a two-thirds vote of the qualified voters of the city voting in an election on the issue.",
    "(b) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)).",
    "(c) The ordinance includes an expenditure plan describing the specific projects for which the revenues from the tax may be expended."]
  -- CA:7285.92@RTC7285.92.20037096
  | .ca7285x92 =>
    ["The authority of a city to impose transactions and use taxes under this chapter is in addition to any authority to impose these taxes contained in Chapters 2.6 (commencing with Section 7286.20) to 2.99 (commencing with Section 7286.80), inclusive, of this part. The authority of a city to impose transactions and use taxes under any provision of law is subject to the rate limitation specified in Section 7251.1."]
  -- CA:7262.2@RTC7262.2.19855919
  | .ca7262x2 =>
    ["The transactions and use tax ordinance of a district adopted pursuant to this part, shall be deemed to adopt by reference the provisions of Sections 7261 and 7262, as now in effect or as later amended, which are required to be included in the ordinance, regardless of whether or not the ordinance was adopted or amended prior to or after the effective date of this section."]
  -- CA:7265@RTC7265.20254623
  | .ca7265 =>
    ["No ordinance adopted pursuant to this part shall be operative on other than the first day of a calendar quarter, or prior to the first day of the first calendar quarter, commencing more than 110 days after the election on the ordinance proposing the tax."]
  -- CA:7270@RTC7270.19954952
  | .ca7270 =>
    ["(a) Prior to the operative date of any ordinance imposing a transactions and use tax pursuant to this part, the district shall contract with the board to perform all functions incident to the administration and operation of the ordinance. If the district has not contracted with the board prior to the operative date of its ordinance, it shall nevertheless so contract and, in that case, the operative date shall be the first day of the first calendar quarter following the execution of the contract.",
    "(b) The contract shall contain a provision that the district shall reimburse the board for and hold the board harmless from any and all costs, losses, or refunds of any kind whatsoever.",
    "(c) The contract shall also contain a provision that, in the event that a legal action is commenced challenging the validity of the tax in its entirety, as opposed to its application to an individual taxpayer, the district shall place the tax proceeds into an interest-bearing escrow account until the legality of the tax is finally resolved by a final and nonappealable decision rendered by a court of competent jurisdiction. That provision shall be enforceable by any interested person in a proceeding for a writ of mandate.",
    "(d) The district shall be entitled to indemnity for any and all costs, losses, or refunds from any entity, except the state, that participated in the imposition of the tax. For the purposes of this part, “participated” means any involvement in procuring the legislation that authorized the tax, or in enacting or administering the ordinance imposing the tax. Any organization that is a member of the legislative body of the district imposing the tax has participated in the imposition of the tax within the meaning of this section."]
  -- CA:7270.5@RTC7270.5.19954953
  | .ca7270x5 =>
    ["Any action or proceeding filed on the basis that a tax ordinance provided for in this part or Part 1.7 (commencing with Section 7280) or the issuance of any bonds thereunder or any of the proceedings in relation thereto is contested, questioned, or denied on the basis that the tax ordinance is unconstitutional or otherwise invalid and filed for the sole purpose of contesting the validity of the district transactions and use tax, shall be commenced pursuant to Chapter 9 (commencing with Section 860) of Title 10 of Part 2 of the Code of Civil Procedure. The state shall not be made a party to the action or proceeding. That action shall not be filed more than 60 days after the approval of the enabling ordinance by the voters unless the authorizing legislation specifies a longer period. If no action is filed within that period, the tax, the bonds, and all proceedings in relation thereto, including the adoption and approval of the ordinance, shall be held to be valid and in every respect legal and uncontestable."]
  -- CA:7286.01@RTC7286.01.20237311
  | .ca7286x01 =>
    ["(a) Notwithstanding any other law, the County of Los Angeles may impose a transactions and use tax at a rate of no more than 0.50 percent that would, in combination with all taxes imposed in accordance with the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), exceed the limit established in Section 7251.1, if all of the following requirements are met:",
    "(1) The county adopts an ordinance proposing the transactions and use tax by any applicable voting approval requirement, including by citizen’s initiative.",
    "(2) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance pursuant to Section 11 of Article II or Section 2 of Article XIII C of the California Constitution, as applicable.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), other than Section 7251.1.",
    "(4) All revenues from the tax shall be dedicated to services to people experiencing homelessness or at risk of homelessness, to homelessness prevention, or to providing affordable housing.",
    "(5) Upon approval by the electorate, the ordinance would repeal the transactions and use tax established by Measure H in the County of Los Angeles, approved by the voters on the March 7, 2017, ballot.",
    "(b) Notwithstanding Section 7251.1, a transactions and use tax rate imposed pursuant to subdivision (a) shall not be considered for purposes of the combined rate limitation established by Section 7251.1.",
    "(c) It is the intent of the Legislature that any transactions and use tax adopted pursuant to the authority granted by this section include robust oversight and accountability provisions."]
  -- CA:7286.03@RTC7286.03.2026111
  | .ca7286x03 =>
    ["(a) Notwithstanding any other law, the County of Los Angeles may impose a transactions and use tax for general or specific purposes to support countywide programs at a rate of no more than 0.5 percent that would, in combination with all taxes imposed in accordance with the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), exceed the limit established in Section 7251.1, if all of the following requirements are met:",
    "(1) The county adopts an ordinance proposing the transactions and use tax by any applicable voting approval requirement.",
    "(2) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance by the applicable voting approval requirement in accordance with Article XIII C of the California Constitution.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), other than Section 7251.1.",
    "(b) Notwithstanding Section 7251.1, a transactions and use tax rate imposed pursuant to subdivision (a) shall not be considered for purposes of the combined rate limitation established by Section 7251.1.",
    "(c) If, as of December 31, 2031, an ordinance proposing a transactions and use tax has not been approved in the County of Los Angeles as authorized by subdivision (a), this chapter shall be repealed."]
  -- CA:7286.27@RTC7286.27.20176511
  | .ca7286x27 =>
    ["Notwithstanding any other law, the City of Santa Fe Springs may impose a transactions and use tax for general or specific purposes to support citywide programs at a rate of no more than 1 percent that would, in combination with all taxes imposed in accordance with the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), exceed the limit established in Section 7251.1, if all of the following requirements are met:",
    "(a) The city adopts an ordinance proposing the transactions and use tax by any applicable voting approval requirement.",
    "(b) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance pursuant to Article XIIIC of the California Constitution.",
    "(c) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), other than Section 7251.1."]
  -- CA:7287.11@RTC7287.11.20249611
  | .ca7287x11 =>
    ["(a) Notwithstanding any other law, the City of Victorville, by ordinance or by citizens’ initiative, may impose a transactions and use tax for general or specific purposes at a rate of no more than 1 percent that would, in combination with all taxes imposed in accordance with Part 1.6 (commencing with Section 7251), exceed the limit established in Section 7251.1 if all of the following requirements are met:",
    "(1) The city council of the City of Victorville adopts an ordinance proposing the transactions and use tax by the applicable voting approval requirement.",
    "(2) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance by the applicable voting approval requirement in accordance with the California Constitution.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), other than Section 7251.1.",
    "(b) Notwithstanding Section 7251.1, a transactions and use tax rate imposed pursuant to subdivision (a) shall not be considered for purposes of the combined rate limitation established by Section 7251.1."]
  -- CA:7287.13@RTC7287.13.20249612
  | .ca7287x13 =>
    ["(a) Notwithstanding any other law, the City of Lancaster, by ordinance or by citizens’ initiative, may impose a transactions and use tax for general or specific purposes at a rate of no more than 1 percent that would, in combination with all taxes imposed in accordance with Part 1.6 (commencing with Section 7251), exceed the limit established in Section 7251.1 if all of the following requirements are met:",
    "(1) The city council of the City of Lancaster adopts an ordinance proposing the transactions and use tax by the applicable voting approval requirement.",
    "(2) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance by the applicable voting approval requirement in accordance with the California Constitution.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), other than Section 7251.1.",
    "(b) Notwithstanding Section 7251.1, a transactions and use tax rate imposed pursuant to subdivision (a) shall not be considered for purposes of the combined rate limitation established by Section 7251.1."]
  -- CA:7287.15@RTC7287.15.20249613
  | .ca7287x15 =>
    ["(a) Notwithstanding any other law, the City of Palmdale, by ordinance or by citizens’ initiative, may impose a transactions and use tax for general or specific purposes at a rate of no more than 1 percent that would, in combination with all taxes imposed in accordance with Part 1.6 (commencing with Section 7251), exceed the limit established in Section 7251.1 if all of the following requirements are met:",
    "(1) The city council of the City of Palmdale adopts an ordinance proposing the transactions and use tax by the applicable voting approval requirement.",
    "(2) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance by the applicable voting approval requirement in accordance with the California Constitution.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), other than Section 7251.1.",
    "(b) Notwithstanding Section 7251.1, a transactions and use tax rate imposed pursuant to subdivision (a) shall not be considered for purposes of the combined rate limitation established by Section 7251.1."]
  -- CA:7287.17@RTC7287.17.20261091
  | .ca7287x17 =>
    ["(a) Notwithstanding any other law, the City of Hercules, by ordinance, may impose a transactions and use tax for general or specific purposes at a rate of no more than 1 percent that would, in combination with all taxes imposed in accordance with Part 1.6 (commencing with Section 7251), exceed the limit established in Section 7251.1, if all of the following requirements are met:",
    "(1) The city council of the City of Hercules adopts an ordinance proposing the transactions and use tax by the applicable voting approval requirement.",
    "(2) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance by the applicable voting approval requirement in accordance with the California Constitution.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), other than Section 7251.1.",
    "(b) Notwithstanding Section 7251.1, a transactions and use tax imposed pursuant to subdivision (a) shall not be considered for purposes of the combined rate limitation established by Section 7251.1.",
    "(c) If, as of December 31, 2031, an ordinance proposing a transactions and use tax has not been approved in the City of Hercules as authorized by subdivision (a), this chapter shall be repealed."]
  -- CA:7287.19@RTC7287.19.20261093
  | .ca7287x19 =>
    ["(a) Notwithstanding any other law, the City of Carpinteria, by ordinance, may impose a transactions and use tax for general or specific purposes at a rate of no more than 0.25 percent that would, in combination with all taxes imposed in accordance with Part 1.6 (commencing with Section 7251), exceed the limit established in Section 7251.1, if all of the following requirements are met:",
    "(1) The city council of the City of Carpinteria adopts an ordinance proposing the transactions and use tax by the applicable voting approval requirement.",
    "(2) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance by the applicable voting approval requirement in accordance with the California Constitution.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), other than Section 7251.1.",
    "(b) Notwithstanding Section 7251.1, a transactions and use tax imposed pursuant to subdivision (a) shall not be considered for purposes of the combined rate limitation established by Section 7251.1.",
    "(c) If, as of December 31, 2031, an ordinance proposing a transactions and use tax has not been approved in the City of Carpinteria as authorized by subdivision (a), this chapter shall be repealed."]
  -- CA:7287.20@RTC7287.20.20261094
  | .ca7287x20 =>
    ["(a) Notwithstanding any other law, the City of Santa Maria, by ordinance, may impose a transactions and use tax for general or specific purposes at a rate of no more than 0.5 percent that would, in combination with all taxes imposed in accordance with Part 1.6 (commencing with Section 7251), exceed the limit established in Section 7251.1, if all of the following requirements are met:",
    "(1) The city council of the City of Santa Maria adopts an ordinance proposing the transactions and use tax by the applicable voting approval requirement.",
    "(2) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance by the applicable voting approval requirement in accordance with the California Constitution.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), other than Section 7251.1.",
    "(b) Notwithstanding Section 7251.1, a transactions and use tax imposed pursuant to subdivision (a) shall not be considered for purposes of the combined rate limitation established by Section 7251.1.",
    "(c) If, as of December 31, 2031, an ordinance proposing a transactions and use tax has not been approved in the City of Santa Maria as authorized by subdivision (a), this chapter shall be repealed."]
  -- CA:7287.24@RTC7287.24.20261095
  | .ca7287x24 =>
    ["(a) Notwithstanding any other law, the City of Palo Alto, by ordinance, may impose a transactions and use tax for general or specific purposes at a rate of no more than 0.5 percent that would, in combination with all taxes imposed in accordance with Part 1.6 (commencing with Section 7251), exceed the limit established in Section 7251.1, if all of the following requirements are met:",
    "(1) The city council of the City of Palo Alto adopts an ordinance proposing the transactions and use tax by the applicable voting approval requirement.",
    "(2) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance by the applicable voting approval requirement in accordance with the California Constitution.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), other than Section 7251.1.",
    "(b) Notwithstanding Section 7251.1, a transactions and use tax imposed pursuant to subdivision (a) shall not be considered for purposes of the combined rate limitation established by Section 7251.1.",
    "(c) If, as of December 31, 2031, an ordinance proposing a transactions and use tax has not been approved in the City of Palo Alto as authorized by subdivision (a), this chapter shall be repealed."]
  -- CA:7287.25@RTC7287.25.20261096
  | .ca7287x25 =>
    ["(a) Notwithstanding any other law, the City of Los Altos, by ordinance, may impose a transactions and use tax for general or specific purposes at a rate of no more than 1 percent that would, in combination with all taxes imposed in accordance with Part 1.6 (commencing with Section 7251), exceed the limit established in Section 7251.1, if all of the following requirements are met:",
    "(1) The city council of the City of Los Altos adopts an ordinance proposing the transactions and use tax by the applicable voting approval requirement.",
    "(2) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance by the applicable voting approval requirement in accordance with the California Constitution.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), other than Section 7251.1.",
    "(b) Notwithstanding Section 7251.1, a transactions and use tax imposed pursuant to subdivision (a) shall not be considered for purposes of the combined rate limitation established by Section 7251.1.",
    "(c) If, as of December 31, 2031, an ordinance proposing a transactions and use tax has not been approved in the City of Los Altos as authorized by subdivision (a), this chapter shall be repealed."]
  -- CA:7287.26@RTC7287.26.20261097
  | .ca7287x26 =>
    ["(a) Notwithstanding any other law, the City of Santa Rosa, by ordinance, may impose a transactions and use tax for general or specific purposes at a rate of no more than 0.5 percent that would, in combination with all taxes imposed in accordance with Part 1.6 (commencing with Section 7251), exceed the limit established in Section 7251.1, if all of the following requirements are met:",
    "(1) The city council of the City of Santa Rosa adopts an ordinance proposing the transactions and use tax by the applicable voting approval requirement.",
    "(2) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance by the applicable voting approval requirement in accordance with the California Constitution.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), other than Section 7251.1.",
    "(b) Notwithstanding Section 7251.1, a transactions and use tax imposed pursuant to subdivision (a) shall not be considered for purposes of the combined rate limitation established by Section 7251.1.",
    "(c) If, as of December 31, 2031, an ordinance proposing a transactions and use tax has not been approved in the City of Santa Rosa as authorized by subdivision (a), this chapter shall be repealed."]
  -- CA:7287.27@RTC7287.27.20261098
  | .ca7287x27 =>
    ["(a) Notwithstanding any other law, the City of Rohnert Park, by ordinance, may impose a transactions and use tax for general or specific purposes at a rate of no more than 0.75 percent that would, in combination with all taxes imposed in accordance with Part 1.6 (commencing with Section 7251), exceed the limit established in Section 7251.1, if all of the following requirements are met:",
    "(1) The city council of the City of Rohnert Park adopts an ordinance proposing the transactions and use tax by the applicable voting approval requirement.",
    "(2) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance by the applicable voting approval requirement in accordance with the California Constitution.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), other than Section 7251.1.",
    "(b) Notwithstanding Section 7251.1, a transactions and use tax imposed pursuant to subdivision (a) shall not be considered for purposes of the combined rate limitation established by Section 7251.1.",
    "(c) If, as of December 31, 2031, an ordinance proposing a transactions and use tax has not been approved in the City of Rohnert Park as authorized by subdivision (a), this chapter shall be repealed."]
  -- CA:7287.29@RTC7287.29.202610910
  | .ca7287x29 =>
    ["(a) Notwithstanding any other law, the City of Pacifica, by ordinance, may impose a transactions and use tax for general or specific purposes at a rate of no more than 1 percent that would, in combination with all taxes imposed in accordance with Part 1.6 (commencing with Section 7251), exceed the limit established in Section 7251.1, if all of the following requirements are met:",
    "(1) The city council of the City of Pacifica adopts an ordinance proposing the transactions and use tax by the applicable voting approval requirement.",
    "(2) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance by the applicable voting approval requirement in accordance with the California Constitution.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), other than Section 7251.1.",
    "(b) Notwithstanding Section 7251.1, a transactions and use tax imposed pursuant to subdivision (a) shall not be considered for purposes of the combined rate limitation established by Section 7251.1.",
    "(c) If, as of December 31, 2031, an ordinance proposing a transactions and use tax has not been approved in the City of Pacifica as authorized by subdivision (a), this chapter shall be repealed."]
  -- CA:7287.30@RTC7287.30.202610911
  | .ca7287x30 =>
    ["(a) Notwithstanding any other law, the City of San Gabriel, by ordinance, may impose a transactions and use tax for general or specific purposes at a rate of no more than 1 percent that would, in combination with all taxes imposed in accordance with Part 1.6 (commencing with Section 7251), exceed the limit established in Section 7251.1, if all of the following requirements are met:",
    "(1) The city council of the City of San Gabriel adopts an ordinance proposing the transactions and use tax by the applicable voting approval requirement.",
    "(2) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance by the applicable voting approval requirement in accordance with the California Constitution.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), other than Section 7251.1.",
    "(b) Notwithstanding Section 7251.1, a transactions and use tax imposed pursuant to subdivision (a) shall not be considered for purposes of the combined rate limitation established by Section 7251.1.",
    "(c) If, as of December 31, 2031, an ordinance proposing a transactions and use tax has not been approved in the City of San Gabriel as authorized by subdivision (a), this chapter shall be repealed."]
  -- CA:7287.31@RTC7287.31.202610912
  | .ca7287x31 =>
    ["(a) Notwithstanding any other law, the City of San Pablo, by ordinance, may impose a transactions and use tax for general or specific purposes at a rate of no more than 0.5 percent that would, in combination with all taxes imposed in accordance with Part 1.6 (commencing with Section 7251), exceed the limit established in Section 7251.1, if all of the following requirements are met:",
    "(1) The city council of the City of San Pablo adopts an ordinance proposing the transactions and use tax by the applicable voting approval requirement.",
    "(2) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance by the applicable voting approval requirement in accordance with the California Constitution.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), other than Section 7251.1.",
    "(b) Notwithstanding Section 7251.1, a transactions and use tax imposed pursuant to subdivision (a) shall not be considered for purposes of the combined rate limitation established by Section 7251.1.",
    "(c) If, as of December 31, 2031, an ordinance proposing a transactions and use tax has not been approved in the City of San Pablo as authorized by subdivision (a), this chapter shall be repealed."]
  -- CA:7287.18@RTC7287.18.20261092
  | .ca7287x18 =>
    ["(a) Notwithstanding any other law, the County of Santa Barbara may impose a transactions and use tax for general or specific purposes to support countywide programs at a rate of no more than 0.5 percent that would, in combination with all taxes imposed in accordance with the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), exceed the limit established in Section 7251.1, if all of the following requirements are met:",
    "(1) The Santa Barbara County Board of Supervisors adopts an ordinance proposing the transactions and use tax by any applicable voting approval requirement.",
    "(2) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance by the applicable voting approval requirement in accordance with Article XIII C of the California Constitution.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), other than Section 7251.1.",
    "(b) Notwithstanding Section 7251.1, a transactions and use tax rate imposed pursuant to subdivision (a) shall not be considered for purposes of the combined rate limitation established by Section 7251.1.",
    "(c) If, as of December 31, 2031, an ordinance proposing a transactions and use tax has not been approved in the County of Santa Barbara as authorized by subdivision (a), this chapter shall be repealed."]
  -- CA:7294.7@RTC7294.7.202610913
  | .ca7294x7 =>
    ["(a) Notwithstanding any other law, the County of Santa Cruz may impose a transactions and use tax for general or specific purposes to support countywide programs at a rate of no more than 0.5 percent that would, in combination with all taxes imposed in accordance with the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), exceed the limit established in Section 7251.1, if all of the following requirements are met:",
    "(1) The Santa Cruz County Board of Supervisors adopts an ordinance proposing the transactions and use tax by any applicable voting approval requirement.",
    "(2) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance by the applicable voting approval requirement in accordance with Article XIII C of the California Constitution.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), other than Section 7251.1.",
    "(b) Notwithstanding Section 7251.1, a transactions and use tax rate imposed pursuant to subdivision (a) shall not be considered for purposes of the combined rate limitation established by Section 7251.1.",
    "(c) If, as of December 31, 2030, an ordinance proposing a transactions and use tax has not been approved in the County of Santa Cruz as authorized by subdivision (a), this chapter shall be repealed."]
  -- CA:7287.22@RTC7287.22.2026112
  | .ca7287x22 =>
    ["(a) Notwithstanding any other law, the County of Contra Costa, by ordinance, may impose a transactions and use tax for general or specific purposes at a rate of no more than 0.625 percent that would, in combination with all taxes imposed pursuant to Part 1.6 (commencing with Section 7251), exceed the limit established in Section 7251.1, if all of the following requirements are met:",
    "(1) The board of supervisors of the County of Contra Costa adopts an ordinance proposing the transactions and use tax by any applicable voting approval requirement.",
    "(2) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance in accordance with the California Constitution.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), other than Section 7251.1.",
    "(b) Notwithstanding Section 7251.1, a transactions and use tax rate imposed pursuant to subdivision (a) shall not be considered for purposes of the combined rate limit established by Section 7251.1.",
    "(c) If, as of December 31, 2031, an ordinance proposing a transactions and use tax has not been approved in the County of Contra Costa as authorized by subdivision (a), this chapter shall be repealed."]
  -- CA:7287.28@RTC7287.28.20261099
  | .ca7287x28 =>
    ["(a) Notwithstanding any other law, the Town of Los Gatos, by ordinance, may impose a transactions and use tax for general or specific purposes at a rate of no more than 0.5 percent that would, in combination with all taxes imposed in accordance with Part 1.6 (commencing with Section 7251), exceed the limit established in Section 7251.1, if all of the following requirements are met:",
    "(1) The town council of the Town of Los Gatos adopts an ordinance proposing the transactions and use tax by the applicable voting approval requirement.",
    "(2) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance by the applicable voting approval requirement in accordance with the California Constitution.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), other than Section 7251.1.",
    "(b) Notwithstanding Section 7251.1, a transactions and use tax imposed pursuant to subdivision (a) shall not be considered for purposes of the combined rate limitation established by Section 7251.1.",
    "(c) If, as of December 31, 2031, an ordinance proposing a transactions and use tax has not been approved in the Town of Los Gatos as authorized by subdivision (a), this chapter shall be repealed."]
  -- CA:7292.2@RTC7292.2.20197473
  | .ca7292x2 =>
    ["(a) Notwithstanding any other law, the County of Alameda may impose a transactions and use tax for general or specific purposes to support countywide programs at a rate of no more than 0.5 percent that would, in combination with all taxes imposed in accordance with the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), exceed the limit established in Section 7251.1, if all of the following requirements are met:",
    "(1) The county adopts an ordinance proposing the transactions and use tax by any applicable voting approval requirement.",
    "(2) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance pursuant to Article XIIIC of the California Constitution.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), other than Section 7251.1.",
    "(b) (1) Notwithstanding Section 7251.1, neither of the following shall be considered for purposes of the rate limit established by that section:",
    "(A) A transactions and use tax rate imposed pursuant to subdivision (a).",
    "(B) A transactions and use tax rate imposed by the County of Alameda pursuant to authority previously granted by Chapter 327 of the Statutes of 2011, as amended by Chapter 194 of the Statutes of 2013.",
    "(2) This subdivision does not constitute a change in, but is declaratory of, existing law."]
  -- CA:7292.4@RTC7292.4.20233911
  | .ca7292x4 =>
    ["(a) Notwithstanding any other law, the County of Santa Clara may impose a transactions and use tax for general or specific purposes to support countywide programs at a rate of no more than 0.625 percent that would, in combination with all taxes imposed in accordance with the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), exceed the limit established in Section 7251.1, if all of the following requirements are met:",
    "(1) The county adopts an ordinance proposing the transactions and use tax by any applicable voting approval requirement.",
    "(2) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance pursuant to Article XIIIC of the California Constitution.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), other than Section 7251.1.",
    "(b) Notwithstanding Section 7251.1, a transactions and use tax rate imposed pursuant to subdivision (a) shall not be considered for purposes of the combined rate limitation established by Section 7251.1."]
  -- CA:7292.42@RTC7292.42.20248521
  | .ca7292x42 =>
    ["(a) Notwithstanding any other law, the City of Campbell, by ordinance or by citizens’ initiative, may impose a transactions and use tax for general or specific purposes at a rate of no more than 0.5 percent that would, in combination with all taxes imposed in accordance with Part 1.6 (commencing with Section 7251), exceed the limit established in Section 7251.1 if all of the following requirements are met:",
    "(1) The City Council of the City of Campbell adopts an ordinance proposing the transactions and use tax by the applicable voting approval requirement. This paragraph shall not apply to a tax imposed by citizens’ initiative.",
    "(2) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance by the applicable voting approval requirement in accordance with the California Constitution.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), other than Section 7251.1.",
    "(b) Notwithstanding Section 7251.1, a transactions and use tax rate imposed pursuant to subdivision (a) shall not be considered for purposes of the combined rate limitation established by Section 7251.1."]
  -- CA:7292.9.1@RTC7292.9.1.20248522
  | .ca7292x9x1 =>
    ["(a) Notwithstanding any other law, the City of Pinole, by ordinance or by citizens’ initiative, may impose a transactions and use tax for general or specific purposes at a rate of no more than 0.5 percent that would, in combination with all taxes imposed in accordance with Part 1.6 (commencing with Section 7251), exceed the limit established in Section 7251.1 if all of the following requirements are met:",
    "(1) The City Council of the City of Pinole adopts an ordinance proposing the transactions and use tax by the applicable voting approval requirement. This paragraph shall not apply to a tax imposed by citizens’ initiative.",
    "(2) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance by the applicable voting approval requirement in accordance with the California Constitution.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), other than Section 7251.1.",
    "(b) Notwithstanding Section 7251.1, a transactions and use tax rate imposed pursuant to subdivision (a) shall not be considered for purposes of the combined rate limitation established by Section 7251.1."]
  -- CA:7292.5@RTC7292.5.20165021
  | .ca7292x5 =>
    ["(a) Notwithstanding any other law, the City of Alameda may impose a transactions and use tax for general purposes that, in combination with all taxes imposed pursuant to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), would not exceed the limit established in Section 7251.1 by more than 0.5 percent, if all of the following requirements are met:",
    "(1) The city adopts an ordinance proposing the transactions and use tax subject to any applicable voter approval requirement.",
    "(2) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance pursuant to Article XIIIC of the California Constitution. The election on the ordinance proposing the transactions and use tax may occur after January 1, 2017.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)) other than Section 7251.1.",
    "(b) Notwithstanding Section 7251.1, the tax rate authorized in subdivision (a) shall not be considered for purposes of the combined rate limit established by that section."]
  -- CA:7292.8@RTC7292.8.2025173
  | .ca7292x8 =>
    ["(a) (1) Notwithstanding any other law, the County of Sonoma may impose a transactions and use tax or combination of transactions and use taxes for general or specific purposes at a combined rate totaling no more than 1 percent that would, in combination with all taxes imposed in accordance with the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), exceed the limit established by Section 7251.1.",
    "(2) Notwithstanding any other law, any city within the County of Sonoma may impose a transactions and use tax or combination of transactions and use taxes for general or specific purposes, at a combined rate totaling no more than 1 percent that would, in combination with all taxes imposed in accordance with the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), exceed the limit established by Section 7251.1.",
    "(3) Notwithstanding any other law, the Sonoma County Transportation Authority may impose a transactions and use tax or combination of transactions and use taxes for specific purposes, at a combined rate totaling no more than 1 percent that would, in combination with all taxes imposed in accordance with the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), exceed the limit established by Section 7251.1.",
    "(b) An ordinance adopted pursuant to subdivision (a) shall meet all of the following requirements:",
    "(1) The County of Sonoma, a city within the county, or the Sonoma County Transportation Authority adopts an ordinance proposing the transactions and use tax by any applicable voting approval requirement.",
    "(2) The ordinance proposing the transactions and use tax is approved by the voters voting on the ordinance in accordance with Article XIII C of the California Constitution. The election on the ordinance proposing the transactions and use tax shall occur on or after November 6, 2018, and before January 1, 2026.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), other than Section 7251.1.",
    "(c) The changes made to this section by the act adding this subdivision, except for the change made to paragraph (2) of subdivision (b) requiring the ordinance to be approved by the voters prior to January 1, 2026, do not constitute a change in, but are declaratory of, existing law."]
  -- CA:7293@RTC7293.20147951
  | .ca7293 =>
    ["(a) Notwithstanding any other law, the City of El Cerrito may impose a transactions and use tax for general purposes at a rate of no more than 0.5 percent that, in combination with all taxes imposed pursuant to Part 1.6 (commencing with Section 7251), would exceed the limit established in Section 7251.1, if all of the following requirements are met:",
    "(1) The city adopts an ordinance proposing the transactions and use tax subject to any applicable voter approval requirement.",
    "(2) The city ordinance proposing the transactions and use tax is submitted to the electorate of the adopting city, as applicable, and is approved by the voters voting on the ordinance as required by Article XIIIC of the California Constitution. The election on the ordinance proposing the transactions and use tax may occur on or after November 4, 2014.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), other than Section 7251.1.",
    "(4) The transactions and use tax is imposed on or after January 1, 2015.",
    "(5) Notwithstanding paragraph (4), an ordinance proposing a transactions and use tax pursuant to this section shall become operative as provided in Section 7265.",
    "(b) Notwithstanding Section 7251.1, the tax rate authorized in subdivision (a) shall not be considered for purposes of the combined rate limit established by that section."]
  -- CA:7294.1@RTC7294.1.20248523
  | .ca7294x1 =>
    ["(a) Notwithstanding any other law, the County of Solano, by ordinance or by citizens’ initiative, may impose a transactions and use tax for general or specific purposes at a rate of no more than 0.5 percent that would, in combination with all taxes imposed in accordance with Part 1.6 (commencing with Section 7251), exceed the limit established in Section 7251.1 if all of the following requirements are met:",
    "(1) The County of Solano Board of Supervisors adopts an ordinance proposing the transactions and use tax by the applicable voting approval requirement. This paragraph shall not apply to a tax imposed by citizens’ initiative.",
    "(2) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance by the applicable voting approval requirement in accordance with the California Constitution.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), other than Section 7251.1.",
    "(b) Notwithstanding Section 7251.1, a transactions and use tax rate imposed pursuant to subdivision (a) shall not be considered for purposes of the combined rate limitation established by Section 7251.1."]
  -- CA:7294.3@RTC7294.3.20248524
  | .ca7294x3 =>
    ["(a) Notwithstanding any other law, any city within the County of Solano, by ordinance or by citizens’ initiative, may impose a transactions and use tax for general or specific purposes at a rate of no more than 0.5 percent that would, in combination with all taxes imposed in accordance with Part 1.6 (commencing with Section 7251), exceed the limit established in Section 7251.1 if all of the following requirements are met:",
    "(1) The city council of any city within the County of Solano adopts an ordinance proposing the transactions and use tax by the applicable voting approval requirement. This paragraph shall not apply to a tax imposed by citizens’ initiative.",
    "(2) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance by the applicable voting approval requirement in accordance with the California Constitution.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), other than Section 7251.1.",
    "(b) Notwithstanding Section 7251.1, a transactions and use tax rate imposed pursuant to subdivision (a) shall not be considered for purposes of the combined rate limitation established by Section 7251.1.",
    "(c) This section shall not apply to any city within the County of Solano that has not approved, on or before January 1, 2029, an ordinance or citizens’ initiative proposing a transactions and use tax pursuant to subdivision (a)."]
  -- CA:7294.5@RTC7294.5.20257501
  | .ca7294x5 =>
    ["(a) Notwithstanding any other law, the San Luis Obispo Council of Governments, established pursuant to Chapter 5 (commencing with Section 6500) of Division 7 of Title 1 of the Government Code, may impose a transactions and use tax for general or specific purposes at a rate of no more than 1 percent that would, in combination with all taxes imposed in accordance with Part 1.6 (commencing with Section 7251), exceed the limit established in Section 7251.1, if all of the following requirements are met:",
    "(1) The San Luis Obispo Council of Governments adopts an ordinance proposing the transactions and use tax by the applicable voting approval requirement.",
    "(2) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance by the applicable voting approval requirement in accordance with the California Constitution.",
    "(3) The ordinance proposing the transactions and use tax is approved by the voters on or after January 1, 2026, and before January 1, 2032.",
    "(4) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), other than Section 7251.1.",
    "(b) Notwithstanding Section 7251.1, a transactions and use tax rate imposed pursuant to subdivision (a) shall not be considered for purposes of the combined rate limitation established by Section 7251.1."]
  -- CA:7295@RTC7295.20172313
  | .ca7295 =>
    ["(a) Notwithstanding any other law, the County of San Mateo may, in accordance with the requirements of the Bay Area County Traffic and Transportation Funding Act (Division 12.5 (commencing with Section 131000) of the Public Utilities Code) relating to the imposition of transactions and use taxes, impose a transactions and use tax for the support of countywide transportation programs at a rate of no more than 0.5 percent that would, in combination with all taxes imposed in accordance with Part 1.6 (commencing with Section 7251), exceed the limit established in Section 7251.1.",
    "(b) The county shall not act pursuant to this section if a retail transactions and use tax has been imposed pursuant to subdivision (b) of Section 103350 of the Public Utilities Code."]
  -- CA:7297@RTC7297.20155792
  | .ca7297 =>
    ["Notwithstanding any other law, the Transportation Agency for Monterey County may impose a transactions and use tax for the support of countywide transportation programs at a rate of no more than 0.375 percent that would, in combination with all taxes imposed in accordance with Part 1.6 (commencing with Section 7251), exceed the limit established in Section 7251.1, if all of the following requirements are met:",
    "(a) The Transportation Agency for Monterey County adopts an ordinance proposing the transactions and use tax by any applicable voting approval requirement.",
    "(b) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance in accordance with Article XIII C of the California Constitution.",
    "(c) The transactions and use tax conforms to the Transactions and Use Tax Law, Part 1.6 (commencing with Section 7251), other than Section 7251.1."]
  -- CA:7299@RTC7299.201877110
  | .ca7299 =>
    ["Notwithstanding any other law, the City of Berkeley may impose a transactions and use tax for general or specific purposes at a rate of no more than 0.5 percent that would, in combination with all taxes imposed in accordance with the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), exceed the limit established in Section 7251.1, if all of the following requirements are met:",
    "(a) The city adopts an ordinance proposing the transactions and use tax by any applicable voting approval requirement.",
    "(b) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance pursuant to Article XIII C of the California Constitution.",
    "(c) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), other than Section 7251.1."]
  -- CA:7300@RTC7300.20233912
  | .ca7300 =>
    ["(a) Notwithstanding any other law, the County of Ventura may impose a transactions and use tax for the support of countywide transportation programs at a rate of no more than 0.5 percent that would, in combination with all taxes imposed in accordance with Part 1.6 (commencing with Section 7251), exceed the limit established in Section 7251.1 if all of the following requirements are met:",
    "(1) The County of Ventura adopts an ordinance proposing the transactions and use tax by any applicable voting approval requirement.",
    "(2) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance by the applicable voting approval requirement in accordance with the California Constitution.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law, Part 1.6 (commencing with Section 7251), other than Section 7251.1.",
    "(b) Notwithstanding Section 7251.1, a transactions and use tax rate imposed pursuant to subdivision (a) shall not be considered for purposes of the combined rate limitation established by Section 7251.1."]
  -- CA:7300.3@RTC7300.3.20235721
  | .ca7300x3 =>
    ["(a) Notwithstanding any other law, the Humboldt County Board of Supervisors may impose a transactions and use tax for the support of countywide transportation programs and general services at a rate of no more than 1 percent that would, in combination with all taxes imposed in accordance with Part 1.6 (commencing with Section 7251), exceed the limit established in Section 7251.1 if all of the following requirements are met:",
    "(1) The Humboldt County Board of Supervisors adopts an ordinance proposing the transactions and use tax by any applicable voting approval requirement.",
    "(2) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance in accordance with Article XIII C of the California Constitution.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law, Part 1.6 (commencing with Section 7251), other than Section 7251.1.",
    "(b) Notwithstanding Section 7251.1, a transactions and use tax rate imposed pursuant to subdivision (a) shall not be considered for purposes of the combined rate limitation established by Section 7251.1."]
  -- CA:7300.5@RTC7300.5.20257062
  | .ca7300x5 =>
    ["(a) Notwithstanding any other law, the Monterey-Salinas Transit District, created pursuant to Part 17 (commencing with Section 106000) of Division 10 of the Public Utilities Code, may impose a transactions and use tax for the support of its transportation services in accordance with Section 106060 of the Public Utilities Code at a rate of no more than 0.25 percent that would, in combination with all taxes imposed in accordance with Part 1.6 (commencing with Section 7251), exceed the limit established in Section 7251.1, if all of the following requirements are met:",
    "(1) The district adopts an ordinance proposing the transactions and use tax by an affirmative vote of at least two-thirds of the board of directors.",
    "(2) The ordinance proposing the transactions and use tax is submitted to the electorate and is approved by the voters voting on the ordinance pursuant to Article XIIIC of the California Constitution.",
    "(3) The transactions and use tax conforms to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)) other than Section 7251.1.",
    "(b) Notwithstanding Section 7251.1, the tax rate authorized pursuant to subdivision (a) shall not be considered for purposes of the combined rate limit established by Section 7251.1."]
  -- CA:7286.02@RTC7286.02.20237311
  | .ca7286x02 =>
    ["If, as of December 31, 2028, an ordinance proposing a transactions and use tax has not been approved in the County of Los Angeles as required by Section 7286.01, this chapter shall be repealed as of that same date."]
  -- CA:7286.28@RTC7286.28.20176511
  | .ca7286x28 =>
    ["If, as of December 31, 2022, an ordinance proposing a transactions and use tax has not been approved in the City of Santa Fe Springs as required by subdivision (b) of Section 7286.27, this chapter shall be repealed as of that same date."]
  -- CA:7287.12@RTC7287.12.20249611
  | .ca7287x12 =>
    ["If, as of January 1, 2029, an ordinance or citizens’ initiative proposing a transactions and use tax has not been approved as required by Section 7287.11, this chapter shall be repealed as of that same date."]
  -- CA:7287.14@RTC7287.14.20249612
  | .ca7287x14 =>
    ["If, as of January 1, 2029, an ordinance or citizens’ initiative proposing a transactions and use tax has not been approved as required by Section 7287.13, this chapter shall be repealed as of that same date."]
  -- CA:7287.16@RTC7287.16.20249613
  | .ca7287x16 =>
    ["If, as of January 1, 2029, an ordinance or citizens’ initiative proposing a transactions and use tax has not been approved as required by Section 7287.15, this chapter shall be repealed as of that same date."]
  -- CA:7292.3@RTC7292.3.20176513
  | .ca7292x3 =>
    ["If, as of December 31, 2022, an ordinance proposing a transactions and use tax has not been approved in the County of Alameda as required by subdivision (b) of Section 7292.2, this chapter shall be repealed as of that same date."]
  -- CA:7292.41@RTC7292.41.20233911
  | .ca7292x41 =>
    ["If, as of December 31, 2028, an ordinance proposing a transactions and use tax has not been approved in the County of Santa Clara as required by subdivision (a) of Section 7292.4, this chapter shall be repealed as of that same date."]
  -- CA:7292.43@RTC7292.43.20248521
  | .ca7292x43 =>
    ["If, as of January 1, 2029, an ordinance or citizens’ initiative proposing a transactions and use tax is not approved pursuant to Section 7292.42, this chapter shall remain in effect only until January 1, 2029, and as of that date is repealed."]
  -- CA:7292.9.2@RTC7292.9.2.20248522
  | .ca7292x9x2 =>
    ["If, as of January 1, 2029, an ordinance or citizens’ initiative proposing a transactions and use tax is not approved pursuant to Section 7292.9.1, this chapter shall remain in effect only until January 1, 2029, and as of that date is repealed."]
  -- CA:7292.6@RTC7292.6.20165021
  | .ca7292x6 =>
    ["If, as of January 1, 2025, an ordinance proposing a transactions and use tax pursuant to this chapter has not been approved as required by paragraph (2) of subdivision (a) of Section 7292.5, this chapter shall be repealed as of that same date."]
  -- CA:7294@RTC7294.20147951
  | .ca7294 =>
    ["If, as of January 1, 2022, an ordinance proposing a transactions and use tax has not been approved as required by paragraph (2) of subdivision (a) of Section 7293, this chapter shall be repealed as of that same date."]
  -- CA:7294.2@RTC7294.2.20248523
  | .ca7294x2 =>
    ["If, as of January 1, 2029, an ordinance or citizens’ initiative proposing a transactions and use tax is not approved as required by subdivision (a) of Section 7294.1, this chapter shall be repealed as of that same date."]
  -- CA:7294.4@RTC7294.4.20248524
  | .ca7294x4 =>
    ["If, as of January 1, 2029, an ordinance or citizens’ initiative proposing a transactions and use tax is not approved by any city within the County of Solano, as required by subdivision (a) of Section 7294.3, this chapter shall be repealed as of that same date."]
  -- CA:7296@RTC7296.20155791
  | .ca7296 =>
    ["If the ordinance proposing the transactions and use tax is not approved as required by Section 7295, this chapter shall be repealed as of January 1, 2026."]
  -- CA:7298@RTC7298.20155792
  | .ca7298 =>
    ["If the ordinance proposing the transactions and use tax is not approved as required by subdivision (b) of Section 7297, this chapter shall be repealed as of January 1, 2026."]
  -- CA:7300.1@RTC7300.1.20222861
  | .ca7300x1 =>
    ["If an ordinance proposing the transactions and use tax authorized by this chapter is not approved pursuant to Section 7300, this chapter shall be repealed on January 1, 2027."]
  -- CA:7300.4@RTC7300.4.20235721
  | .ca7300x4 =>
    ["If an ordinance proposing the transactions and use tax authorized by this chapter is not approved pursuant to Section 7300.3, this chapter shall be repealed on January 1, 2027."]
  -- CA:7300.6@RTC7300.6.20257062
  | .ca7300x6 =>
    ["If, as of January 1, 2035, an ordinance proposing a transactions and use tax is not approved pursuant to Section 7300.5, this chapter shall be repealed as of that same date."]
  -- CA:7286.20@RTC7286.20.19919731
  | .ca7286x20 =>
    ["(a) The City Council of Calexico may levy a transactions and use tax at a rate of 0.5 percent, if the ordinance or resolution proposing that tax is approved by a majority vote of all members of the city council and the tax is approved by a two-thirds vote of the qualified voters of the city voting in an election on the issue pursuant to Section 53722 of the Government Code. The transactions and use tax shall conform to Part 1.6 (commencing with Section 7251).",
    "(b) The transactions and use tax imposed pursuant to this chapter shall be deemed a special tax pursuant to Article 3.7 (commencing with Section 53720) of Chapter 4 of Division 2 of Title 5 of the Government Code."]
  -- CA:7286.21@RTC7286.21.19919731
  | .ca7286x21 =>
    ["The net proceeds of the tax imposed by Section 7286.20 shall be used exclusively for the Heffernan Memorial Hospital District."]
  -- CA:7286.24@RTC7286.24.200362278
  | .ca7286x24 =>
    ["(a) (1) In addition to any tax levied pursuant to Part 1.5 (commencing with Section 7200) and any other tax authorized by this part, and subject to paragraph (2), a qualified city may levy a transactions and use tax at a rate of 0.25 percent, or a multiple thereof not to exceed 1 percent, if both of the following conditions are met:",
    "(A) An ordinance proposing the transactions and use tax is approved by a majority vote of all the members of the city council.",
    "(B) The proposing ordinance is approved by a two-thirds majority of qualified voters of the city in an election on the issue.",
    "(2) (A) Any transactions and use tax levied under this section shall be levied pursuant to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)).",
    "(B) The net revenues derived from a tax levied under this section shall be exclusively expended for the maintenance, repair, replacement, construction, or reconstruction of the qualified city’s road system.",
    "(b) For purposes of this section, “qualified city” means the City of Clearlake, the City of Fort Bragg, the City of Point Arena, the City of Ukiah, and the City of Willits."]
  -- CA:7286.25@RTC7286.25.199610691
  | .ca7286x25 =>
    ["(a) The City Council of Avalon may levy a transactions and use tax at a rate of 0.5 percent, if the ordinance or resolution proposing that tax is approved by a majority vote of all members of the city council and the tax is approved by a two-thirds vote of the qualified voters of the city voting in an election on the issue pursuant to Section 53722 of the Government Code. The transactions and use tax shall conform to Part 1.6 (commencing with Section 7251).",
    "(b) The transactions and use tax imposed pursuant to this chapter shall be deemed a special tax pursuant to Article 3.7 (commencing with Section 53720) of Chapter 4 of Division 2 of Title 5 of the Government Code.",
    "(c) Notwithstanding any provision of this section or any other provision of law, no tax authorized under this section shall be submitted to the voters unless and until every tax that currently is imposed by the city that is seeking authority to impose a new tax pursuant to this section and that was not approved by the voters in a manner consistent with the holding of the California Supreme Court in the case of Santa Clara County Local Transportation Authority v. Guardino (1995), 11 Cal. 4th 220, and in accordance with the requirements of Article 3.7 (commencing with Section 53720) of Chapter 4 of Part 1 of Division 2 of Title 5 of the Government Code, has been placed before the voters for continued approval or rescission."]
  -- CA:7286.26@RTC7286.26.199610691
  | .ca7286x26 =>
    ["The net proceeds of the tax imposed by Section 7286.25 shall be used exclusively for the Avalon Municipal Hospital and Clinic."]
  -- CA:7286.44@RTC7286.44.20023461
  | .ca7286x44 =>
    ["(a) Subject to the expenditure restrictions in subdivision (b), the City of Visalia may levy a tax at a rate of 0.25 percent in accordance with the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), if both of the following conditions are met:",
    "(1) An ordinance proposing that tax is approved by a majority vote of all of the members of the city council.",
    "(2) The proposing ordinance is approved by a two-thirds vote of qualified voters of the city voting in an election on the issue.",
    "(b) The net revenues derived from a tax imposed pursuant to this section shall be exclusively expended for public safety, fire, and law enforcement purposes."]
  -- CA:7286.45@RTC7286.45.199412402
  | .ca7286x45 =>
    ["(a) Subject to subdivision (b), the City of Clearlake may levy a transactions and use tax at a rate of 0.25 or 0.5 percent, if an ordinance or resolution proposing that tax is approved by a majority vote of all the members of the city council and the tax is approved by a two-thirds vote of the qualified voters of the city voting in an election on the issue.",
    "(b) (1) Any transactions and use tax levied under this section shall be levied pursuant to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)).",
    "(2) The net revenues derived from a tax levied under this section shall be expended only for the provision of public safety services, as defined in Section 30052 of the Government Code."]
  -- CA:7286.48@RTC7286.48.19981581
  | .ca7286x48 =>
    ["(a) Subject to subdivision (b), the City of Clovis may levy a transactions and use tax at a rate not to exceed 0.3 percent, if an ordinance or resolution proposing that tax is approved by a majority vote of all of the members of the city council and the tax is approved by a two-thirds vote of the qualified voters of the city voting in an election on the issue.",
    "(b) (1) Any transactions and use tax levied under this section shall be levied pursuant to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)).",
    "(2) The net revenues derived from a tax levied under this section shall be expended only for the provision of police and fire facilities, furnishings, and equipment."]
  -- CA:7286.50@RTC7286.50.19958951
  | .ca7286x50 =>
    ["(a) Subject to subdivision (b), the City of Fort Bragg may levy a transactions and use tax at a rate of 0.25 or 0.5 percent, if an ordinance or resolution proposing that tax is approved by a majority vote of all the members of the city council and the tax is approved by a two-thirds vote of the qualified voters of the city voting in an election on the issue.",
    "(b) (1) Any transactions and use tax levied under this section shall be levied pursuant to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)).",
    "(2) The net revenues derived from a tax levied under this section shall be expended only for the repair, replacement, construction, or reconstruction of the city’s streets and roads system.",
    "(c) This section shall remain in effect only until January 1, 2002, and as of that date is repealed. In addition, any tax imposed pursuant to this section shall cease to be operative on that date. However, any net revenues derived from that tax that remain unexpended as of that date shall be expended in accordance with paragraph (2) of subdivision (b) until those net revenues are exhausted."]
  -- CA:7286.52@RTC7286.52.19977121
  | .ca7286x52 =>
    ["(a) Subject to subdivision (b), the City of Woodland may levy a transactions and use tax at a rate of 0.25 percent or 0.5 percent, if an ordinance or resolution proposing that tax is approved by a two-thirds vote of all the members of the city council and the tax is approved by a majority vote of the qualified voters of the city voting in an election on the issue.",
    "(b) Any transactions and use tax levied under this section shall be levied pursuant to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251))."]
  -- CA:7286.60@RTC7286.60.19958891
  | .ca7286x60 =>
    ["(a) Subject to subdivision (b), the Town of Truckee may levy a transactions and use tax at a rate of 0.5 percent, if an ordinance or resolution proposing that tax is approved by a majority vote of all the members of the town council and the tax is approved by a two-thirds vote of the qualified voters of the town voting in an election on the issue.",
    "(b) (1) Any transactions and use tax levied under this section shall be levied pursuant to the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)).",
    "(2) The net revenues derived from a tax levied under this section shall be expended exclusively for the repair, replacement, construction, or reconstruction of the town’s streets and roads system."]
  -- CA:7286.70@RTC7286.70.19982341
  | .ca7286x70 =>
    ["(a) Subject to subdivision (b), the City of Placerville may levy a transactions and use tax at a rate of either 0.125 or 0.25 percent, if an ordinance or resolution proposing that tax is approved by a majority vote of all of the members of the city council and the tax is approved by a two-thirds vote of qualified voters of the city voting in an election on the issue.",
    "(b) (1) Any transactions and use tax imposed pursuant to this section shall be levied pursuant to Part 1.6 (commencing with Section 7251).",
    "(2) The net revenues derived from a tax imposed pursuant to this section shall be expended only for police services, and shall be so expended in addition to, and shall not supplant, the level of funding for police services that was provided from other revenue sources by the City of Placerville for the 1997–98 fiscal year. “Police services” shall be defined in the ordinance or resolution proposing the transactions and use tax."]
  -- CA:7286.75@RTC7286.75.20012631
  | .ca7286x75 =>
    ["(a) Subject to subdivision (b), the City of West Sacramento may levy a transactions and use tax at a rate of 0.25 percent or 0.5 percent, if an ordinance proposing that tax is approved by a two-thirds vote of all of the members of the city council and the tax is approved by either a two-thirds or a majority vote of qualified voters of the city voting in an election on the issue, as determined by the ordinance proposing the tax and establishing how the revenues derived from the tax shall be expended.",
    "(b) Any transactions and use tax imposed pursuant to this section shall be levied in accordance with Part 1.6 (commencing with Section 7251)."]
  -- CA:7286.80@RTC7286.80.20012921
  | .ca7286x80 =>
    ["(a) Subject to subdivision (b), the City of Sebastopol may levy a transactions and use tax at a rate of 0.125 percent, if an ordinance or resolution proposing that tax is approved by two-thirds of all of the members of the city council and the tax is approved by a majority vote of qualified voters of the city voting in an election on the issue.",
    "(b) (1) Any transactions and use tax imposed pursuant to this section shall be levied in accordance with Part 1.6 (commencing with Section 7251).",
    "(2) The net revenues derived from a tax imposed pursuant to this section shall be expended for general revenue purposes."]
  -- CA:7290@RTC7290.20023301
  | .ca7290 =>
    ["(a) Subject to subdivision (b), the City of Davis may levy a transactions and use tax at a rate of 0.25 percent or 0.5 percent, if an ordinance proposing that tax is approved by a two-thirds vote of all of the members of the city council and the tax is approved by either a two-thirds or a majority vote of qualified voters of the city voting in an election on the issue, as determined by the ordinance proposing the tax and establishing how the revenues derived from the tax shall be expended.",
    "(b) Any transactions and use tax imposed pursuant to this section shall be levied in accordance with Part 1.6 (commencing with Section 7251)."]
  -- CA:7286.43@RTC7286.43.20012851
  | .ca7286x43 =>
    ["In addition to any other authority as provided for by law, the Board of Supervisors of the County of Fresno may establish a special purpose authority for the support of zoos, zoological facilities, and related zoological purposes in that county. Any authority that is so established may, by ordinance, impose a tax at a rate of 0.1 percent in accordance with the Transactions and Use Tax Law (Part 1.6 (commencing with Section 7251)), if all of the following conditions are met:",
    "(a) The ordinance proposing that tax is approved by two-thirds of the entire membership of the governing board of that authority.",
    "(b) The ordinance proposing that tax is approved by two-thirds of the voters of the county voting on that ordinance.",
    "(c) The ordinance proposing that tax requires all revenues, net of refunds, derived from the tax to be expended exclusively for the support of zoos, zoological facilities, and related zoological purposes within the County of Fresno."]
  -- CA:7286.55@RTC7286.55.19958952
  | .ca7286x55 =>
    ["(a) In addition to the tax levied pursuant to Part 1.5 (commencing with Section 7200), and any other tax authorized by this part, the Board of Supervisors of the County of San Joaquin may impose a transactions and use tax by adoption of an ordinance in accordance with this part if each of the following conditions are met:",
    "(1) The ordinance imposing the tax is submitted to and approved by the voters of the county in accordance with Article 3.7 (commencing with Section 53720) of Chapter 4 of Part 1 of Division 2 of Title 5 of the Government Code.",
    "(2) The tax is imposed at a rate of .125 percent for a period not to exceed 10 years.",
    "(3) The revenues collected from the tax are used only for funding countywide library programs and operations.",
    "(b) The Board of Supervisors of the County of San Joaquin may impose a transactions and use tax in any succeeding period not to exceed 10 years per period if all of the conditions specified in subdivision (a) are met for that succeeding period."]
  -- CA:7286.59@RTC7286.59.1997881
  | .ca7286x59 =>
    ["(a) In addition to the tax levied pursuant to Part 1.5 (commencing with Section 7200), and any other tax authorized by this part, a board of supervisors of a county may impose a transactions and use tax in lieu of, and not in addition to, a tax imposed under Section 7285.5 for the purposes described in paragraph (4), by the adoption of an ordinance in accordance with this part if each of the following conditions are met:",
    "(1) The ordinance imposing the tax is submitted to and approved by the voters of the county by a two-thirds vote of those voters voting on the ordinance in accordance with Article 3.7 (commencing with Section 53720) of Chapter 4 of Part 1 of Division 2 of Title 5 of the Government Code.",
    "(2) The ordinance includes an expenditure plan describing the specific purposes for which the revenues from the tax may be expended.",
    "(3) The tax is imposed at a rate of 0.125 or 0.25 percent for a period not to exceed 16 years.",
    "(4) The revenues collected from the tax are used only for funding public library construction, acquisition, programs, and operations within the county. These revenues shall be used only to supplement existing expenditures for public libraries and shall not be used to supplant existing funding for the support of public libraries.",
    "(5) The transactions and use tax conforms to Part 1.6 (commencing with Section 7251).",
    "(b) “Public library” means a library, or two or more libraries that are operated as a single entity by one or more public jurisdictions, that serve the general public and are required to report appropriations to the State Librarian under the provisions of Section 18023 of the Education Code.",
    "(c) The board of supervisors may impose a transactions and use tax in any succeeding period not to exceed 16 years per period if all of the conditions specified in subdivision (a) are met for that succeeding period."]
  -- CA:7286.90@RTC7286.90.20056821
  | .ca7286x90 =>
    ["(a) In addition to the tax levied pursuant to Part 1.5 (commencing with Section 7200) and any other tax authorized by this part, the Board of Supervisors of the County of San Mateo may impose a transactions and use tax in lieu of, and not in addition to, a tax imposed under Section 7285.5 for the purposes described in paragraph (4), by the adoption of an ordinance in accordance with this part if all of the following conditions are met:",
    "(1) The ordinance imposing the tax is approved by a two-thirds vote of all members of the board of supervisors and is subsequently submitted to and approved by the voters of the county by a two-thirds vote of those voters voting on the ordinance in accordance with Article 3.7 (commencing with Section 53720) of Chapter 4 of Part 1 of Division 2 of Title 5 of the Government Code.",
    "(2) The ordinance includes an expenditure plan describing the purposes for which the revenues from the tax may be expended, consistent with the purposes described in paragraph (4). The plan may provide for distribution of revenues to cities and special districts within the county for implementation of the plan.",
    "(3) The tax is imposed at a rate of 0.125 or 0.25 percent for a specified period of time.",
    "(4) The revenues collected from the tax are used only for park and recreation acquisition, improvements, maintenance, programs, and operations within the incorporated and unincorporated areas of the county.",
    "(5) The transactions and use tax conforms to Part 1.6 (commencing with Section 7251).",
    "(b) Notwithstanding paragraph (3) of subdivision (a), the Board of Supervisors of the County of San Mateo may impose a transactions and use tax in any succeeding period if all of the conditions specified in subdivision (a) are met for that succeeding period."]
end TaxLaw.StateProcedureIncomeCreditInterestLaw
