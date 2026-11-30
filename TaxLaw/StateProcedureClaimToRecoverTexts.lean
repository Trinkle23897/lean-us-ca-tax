import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.StateProcedureClaimToRecoverLaw
open Lean

inductive Code where
  | ca11554
  | ca60523
  | ca8129
  | ca9153
  | ca11572
  | ca32412
  | ca43472
  | ca45702
  | ca46522
  | ca55242
  | ca60542
  | ca9172
  | ca12979
  | ca13102
  | ca30402
  | ca38603
  | ca40113
  | ca41102
  | ca38612
  | ca40126
  | ca41109
  | ca50144
  | ca8147
  | ca11573
  | ca11574
  | ca32414
  | ca43474
  | ca45704
  | ca46524
  | ca55244
  | ca9173x5
  | ca30403
  | ca32413
  | ca43473
  | ca45703
  | ca46523
  | ca55243
  | ca60543
  | ca9173
  | ca38613
  | ca40127
  | ca41110
  | ca41111
  | ca50145
  | ca60544
  | ca8148
  | ca11575
  | ca13106
  | ca32416
  | ca43476
  | ca32417
  | ca40130
  | ca38615
  | ca38616
  | ca40129
  | ca41112
  | ca41113
  | ca43477
  | ca45707
  | ca46527
  | ca50148x1
  | ca45706
  | ca46526
  | ca55246
  | ca55247
  | ca60547
  | ca8151
  | ca41114
  | ca43471
  | ca45701
  | ca46521
  | ca50143
  | ca60548
  | ca19132x5
  | ca19134
  | ca19254
  | ca19138
  | ca19131x5
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .ca11554 => "11554"
  | .ca60523 => "60523"
  | .ca8129 => "8129"
  | .ca9153 => "9153"
  | .ca11572 => "11572"
  | .ca32412 => "32412"
  | .ca43472 => "43472"
  | .ca45702 => "45702"
  | .ca46522 => "46522"
  | .ca55242 => "55242"
  | .ca60542 => "60542"
  | .ca9172 => "9172"
  | .ca12979 => "12979"
  | .ca13102 => "13102"
  | .ca30402 => "30402"
  | .ca38603 => "38603"
  | .ca40113 => "40113"
  | .ca41102 => "41102"
  | .ca38612 => "38612"
  | .ca40126 => "40126"
  | .ca41109 => "41109"
  | .ca50144 => "50144"
  | .ca8147 => "8147"
  | .ca11573 => "11573"
  | .ca11574 => "11574"
  | .ca32414 => "32414"
  | .ca43474 => "43474"
  | .ca45704 => "45704"
  | .ca46524 => "46524"
  | .ca55244 => "55244"
  | .ca9173x5 => "9173.5"
  | .ca30403 => "30403"
  | .ca32413 => "32413"
  | .ca43473 => "43473"
  | .ca45703 => "45703"
  | .ca46523 => "46523"
  | .ca55243 => "55243"
  | .ca60543 => "60543"
  | .ca9173 => "9173"
  | .ca38613 => "38613"
  | .ca40127 => "40127"
  | .ca41110 => "41110"
  | .ca41111 => "41111"
  | .ca50145 => "50145"
  | .ca60544 => "60544"
  | .ca8148 => "8148"
  | .ca11575 => "11575"
  | .ca13106 => "13106"
  | .ca32416 => "32416"
  | .ca43476 => "43476"
  | .ca32417 => "32417"
  | .ca40130 => "40130"
  | .ca38615 => "38615"
  | .ca38616 => "38616"
  | .ca40129 => "40129"
  | .ca41112 => "41112"
  | .ca41113 => "41113"
  | .ca43477 => "43477"
  | .ca45707 => "45707"
  | .ca46527 => "46527"
  | .ca50148x1 => "50148.1"
  | .ca45706 => "45706"
  | .ca46526 => "46526"
  | .ca55246 => "55246"
  | .ca55247 => "55247"
  | .ca60547 => "60547"
  | .ca8151 => "8151"
  | .ca41114 => "41114"
  | .ca43471 => "43471"
  | .ca45701 => "45701"
  | .ca46521 => "46521"
  | .ca50143 => "50143"
  | .ca60548 => "60548"
  | .ca19132x5 => "19132.5"
  | .ca19134 => "19134"
  | .ca19254 => "19254"
  | .ca19138 => "19138"
  | .ca19131x5 => "19131.5"

def Code.words : Code → List String
  -- CA:11554@RTC11554.194141
  | .ca11554 =>
    ["The claim shall be in writing and shall state the specific grounds upon which it is founded."]
  -- CA:60523@RTC60523.199491217
  | .ca60523 =>
    ["The claim shall be in writing and shall state the specific grounds upon which it is founded."]
  -- CA:8129@RTC8129.194137
  | .ca8129 =>
    ["The claim shall be in writing and shall state the specific grounds upon which it is founded."]
  -- CA:9153@RTC9153.194138
  | .ca9153 =>
    ["The claim shall be in writing and shall state the specific grounds upon which it is founded."]
  -- CA:11572@RTC11572.1957808
  | .ca11572 =>
    ["No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally assessed or collected unless a claim for refund or credit has been duly filed."]
  -- CA:32412@RTC32412.19551842
  | .ca32412 =>
    ["No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally assessed or collected unless a claim for refund or credit has been duly filed."]
  -- CA:43472@RTC43472.19817563
  | .ca43472 =>
    ["No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally assessed or collected unless a claim for refund or credit has been duly filed."]
  -- CA:45702@RTC45702.198713196
  | .ca45702 =>
    ["No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally assessed or collected unless a claim for refund or credit has been duly filed."]
  -- CA:46522@RTC46522.19913006
  | .ca46522 =>
    ["No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally assessed or collected unless a claim for refund or credit has been duly filed."]
  -- CA:55242@RTC55242.19924071
  | .ca55242 =>
    ["No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally assessed or collected unless a claim for refund or credit has been duly filed."]
  -- CA:60542@RTC60542.199491217
  | .ca60542 =>
    ["No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally assessed or collected unless a claim for refund or credit has been duly filed."]
  -- CA:9172@RTC9172.19572129
  | .ca9172 =>
    ["No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally assessed or collected unless a claim for refund or credit has been duly filed."]
  -- CA:12979@RTC12979.1961740
  | .ca12979 =>
    ["Every claim for refund or credit shall be in writing and shall state the specific grounds upon which it is founded."]
  -- CA:13102@RTC13102.1961740
  | .ca13102 =>
    ["No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally assessed or collected unless a claim for refund or credit has been duly filed in accordance with Article 2 of Chapter 7 of this part."]
  -- CA:30402@RTC30402.19591040
  | .ca30402 =>
    ["No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally determined or collected unless a claim for refund or credit has been duly filed."]
  -- CA:38603@RTC38603.1976176
  | .ca38603 =>
    ["Every claim shall be in writing and shall state the specific grounds upon which the claim is founded."]
  -- CA:40113@RTC40113.1974991
  | .ca40113 =>
    ["Every claim shall be in writing and shall state the specific grounds upon which the claim is founded."]
  -- CA:41102@RTC41102.1976443
  | .ca41102 =>
    ["Every claim shall be in writing and shall state the specific grounds upon which the claim is founded."]
  -- CA:38612@RTC38612.198749834
  | .ca38612 =>
    ["No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally determined or collected unless a claim for refund or credit has been duly filed pursuant to Article 1 (commencing with Section 38601)."]
  -- CA:40126@RTC40126.1974991
  | .ca40126 =>
    ["No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally determined or collected unless a claim for refund or credit has been duly filed pursuant to Article 1 of this chapter."]
  -- CA:41109@RTC41109.1976443
  | .ca41109 =>
    ["No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally determined or collected unless a claim for refund or credit has been duly filed pursuant to Article 1 of this chapter."]
  -- CA:50144@RTC50144.198914426
  | .ca50144 =>
    ["No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally assessed or collected unless a claim for refund or credit has been filed in accordance with this chapter."]
  -- CA:8147@RTC8147.1959508
  | .ca8147 =>
    ["No suit or proceeding shall be maintained in any court for the recovery of any amount collected or paid under this part unless a claim for refund or credit has been duly filed under Article 1 or 2 of this chapter."]
  -- CA:11573@RTC11573.1957808
  | .ca11573 =>
    ["Within 90 days after the mailing of the notice of the board’s action upon a claim for refund or credit, the claimant may bring an action against the board on the grounds set forth in the claim in a court of competent jurisdiction in any city or city and county of this State in which the Attorney General has an office for the recovery of the whole or any part of the amount with respect to which the claim has been disallowed."]
  -- CA:11574@RTC11574.1957808
  | .ca11574 =>
    ["If the board fails to mail notice of action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the board, consider the claim disallowed and bring an action against the board on the grounds set forth in the claim for the recovery of the whole or any part of the amount claimed as an overpayment."]
  -- CA:32414@RTC32414.19551842
  | .ca32414 =>
    ["If the board fails to mail notice of action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the board, consider the claim disallowed and bring an action against the board on the grounds set forth in the claim for the recovery of the whole or any part of the amount claimed as an overpayment."]
  -- CA:43474@RTC43474.19817563
  | .ca43474 =>
    ["If the board fails to mail notice of action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the board, consider the claim disallowed and bring an action against the board on the grounds set forth in the claim for the recovery of the whole or any part of the amount claimed as an overpayment."]
  -- CA:45704@RTC45704.198713196
  | .ca45704 =>
    ["If the board fails to mail notice of action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the board, consider the claim disallowed and bring an action against the board on the grounds set forth in the claim for the recovery of the whole or any part of the amount claimed as an overpayment."]
  -- CA:46524@RTC46524.19913006
  | .ca46524 =>
    ["If the board fails to mail notice of action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the board, consider the claim disallowed and bring an action against the board on the grounds set forth in the claim for the recovery of the whole or any part of the amount claimed as an overpayment."]
  -- CA:55244@RTC55244.19924071
  | .ca55244 =>
    ["If the board fails to mail notice of action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the board, consider the claim disallowed and bring an action against the board on the grounds set forth in the claim for the recovery of the whole or any part of the amount claimed as an overpayment."]
  -- CA:9173.5@RTC9173.5.19572129
  | .ca9173x5 =>
    ["If the board fails to mail notice of action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the board, consider the claim disallowed and bring an action against the board on the grounds set forth in the claim for the recovery of the whole or any part of the amount claimed as an overpayment."]
  -- CA:30403@RTC30403.19591040
  | .ca30403 =>
    ["Within 90 days after the mailing of the notice of the board’s action upon a claim for refund or credit, the claimant may bring an action against the board on the grounds set forth in the claim in a court of competent jurisdiction in any city or county in the State in which the Attorney General has an office for the recovery of the whole or any part of the amount with respect to which the claim has been disallowed."]
  -- CA:32413@RTC32413.19551842
  | .ca32413 =>
    ["Within 90 days after the mailing of the notice of the board’s action upon a claim for refund or credit, the claimant may bring an action against the board on the grounds set forth in the claim in a court of competent jurisdiction in the County of Sacramento for the recovery of the whole or any part of the amount with respect to which the claim has been disallowed."]
  -- CA:43473@RTC43473.19817563
  | .ca43473 =>
    ["Within 90 days after the mailing of the notice of the board’s action upon a claim for refund or credit, the claimant may bring an action against the board on the grounds set forth in the claim in a court of competent jurisdiction in the County of Sacramento for the recovery of the whole or any part of the amount with respect to which the claim has been disallowed."]
  -- CA:45703@RTC45703.198713196
  | .ca45703 =>
    ["Within 90 days after the mailing of the notice of the board’s action upon a claim for refund or credit, the claimant may bring an action against the board on the grounds set forth in the claim in a court of competent jurisdiction in the County of Sacramento for the recovery of the whole or any part of the amount with respect to which the claim has been disallowed."]
  -- CA:46523@RTC46523.19913006
  | .ca46523 =>
    ["Within 90 days after the mailing of the notice of the board’s action upon a claim for refund or credit, the claimant may bring an action against the board on the grounds set forth in the claim in a court of competent jurisdiction in the County of Sacramento for the recovery of the whole or any part of the amount with respect to which the claim has been disallowed."]
  -- CA:55243@RTC55243.19924071
  | .ca55243 =>
    ["Within 90 days after the mailing of the notice of the board’s action upon a claim for refund or credit, the claimant may bring an action against the board on the grounds set forth in the claim in a court of competent jurisdiction in the County of Sacramento for the recovery of the whole or any part of the amount with respect to which the claim has been disallowed."]
  -- CA:60543@RTC60543.199491217
  | .ca60543 =>
    ["Within 90 days after the mailing of the notice of the board’s action upon a claim for refund or credit, the claimant may bring an action against the board on the grounds set forth in the claim in a court of competent jurisdiction in the County of Sacramento for the recovery of the whole or any part of the amount with respect to which the claim has been disallowed."]
  -- CA:9173@RTC9173.19572129
  | .ca9173 =>
    ["Within 90 days after the mailing of the notice of the board’s action upon a claim for refund or credit, the claimant may bring an action against the board on the grounds set forth in the claim in a court of competent jurisdiction in the County of Sacramento for the recovery of the whole or any part of the amount with respect to which the claim has been disallowed."]
  -- CA:38613@RTC38613.198749835
  | .ca38613 =>
    ["Within 90 days after the mailing of the notice of the board’s action upon a claim filed pursuant to Article 1 (commencing with Section 38601), the claimant may bring an action against the board on the grounds set forth in the claim in a court of competent jurisdiction in any city or city and county of this state in which the Attorney General has an office for the recovery of the whole or any part of the amount with respect to which the claim has been disallowed.",
    "Failure to bring action within the time specified constitutes a waiver of any demand against the state on account of alleged overpayments."]
  -- CA:40127@RTC40127.1974991
  | .ca40127 =>
    ["Within 90 days after the mailing of the notice of the board’s action upon a claim filed pursuant to Article 1 (commencing with Section 40111) of this chapter, the claimant may bring an action against the board on the grounds set forth in the claim in a court of competent jurisdiction in any city or city and county of this state in which the Attorney General has an office for the recovery of the whole or any part of the amount with respect to which the claim has been disallowed."]
  -- CA:41110@RTC41110.2021432108
  | .ca41110 =>
    ["Within 90 days after the mailing of the notice of the department’s action upon a claim filed pursuant to Article 1 of this chapter, the claimant may bring an action against the department on the grounds set forth in the claim in a court of competent jurisdiction in any city or city and county of this state in which the Attorney General has an office for the recovery of the whole or any part of the amount with respect to which the claim has been disallowed."]
  -- CA:41111@RTC41111.2021432109
  | .ca41111 =>
    ["If the department fails to mail notice of action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the department of its action on the claim, consider the claim disallowed and bring an action against the department on the grounds set forth in the claim for the recovery of the whole or any part of the amount claimed as an overpayment."]
  -- CA:50145@RTC50145.2006538637
  | .ca50145 =>
    ["Within 90 days after the mailing of the notice of the board’s action upon a claim for refund or credit, the claimant may bring an action against the board, on the grounds set forth in the claim, in a court of competent jurisdiction in the County of Sacramento for the recovery of the whole, or any part of, the amount with respect to which the claim has been disallowed."]
  -- CA:60544@RTC60544.199491217
  | .ca60544 =>
    ["If the board fails to mail notice of action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the board, consider the claim disallowed and bring an action against the board on the grounds set forth in the claim for recovery of the whole or any part of the amount claimed as an overpayment."]
  -- CA:8148@RTC8148.1959508
  | .ca8148 =>
    ["Within 90 days after the mailing of the notice of action upon a claim for refund or credit, the claimant may bring an action against the Controller with respect to a claim under Article 1 of this chapter, or against the board with respect to a claim filed under Article 2 of this chapter on the grounds set forth in the claim in a court of competent jurisdiction in the County of Sacramento for the recovery of the whole or any part of the amount with respect to which the claim has been disallowed."]
  -- CA:11575@RTC11575.194141
  | .ca11575 =>
    ["If judgment is rendered for the plaintiff, the amount of the judgment shall first be credited on any amounts due from the plaintiff under this part, and the balance of the judgment shall be refunded to the plaintiff."]
  -- CA:13106@RTC13106.1961740
  | .ca13106 =>
    ["If judgment is rendered for the plaintiff, the amount of the judgment shall first be credited on any taxes due and payable from the plaintiff. The balance of the judgment shall be refunded to the plaintiff."]
  -- CA:32416@RTC32416.19551842
  | .ca32416 =>
    ["If judgment is rendered for the plaintiff, the amount of the judgment shall first be credited on any taxes due from the plaintiff, and the balance shall be refunded to the plaintiff."]
  -- CA:43476@RTC43476.19817563
  | .ca43476 =>
    ["If judgment is rendered for the plaintiff, the amount of the judgment shall first be credited on any taxes due from the plaintiff, and the balance shall be refunded to the plaintiff."]
  -- CA:32417@RTC32417.1984102043
  | .ca32417 =>
    ["In any judgment, interest shall be allowed at the modified adjusted rate per annum established pursuant to Section 6591.5, upon the amount found to have been illegally collected from the date of payment of the amount to the date of allowance of credit on account of the judgment or to a date preceding the date of the refund warrant by not more than 30 days, the date to be determined by the board."]
  -- CA:40130@RTC40130.1984102049
  | .ca40130 =>
    ["In any judgment, interest shall be allowed at the modified adjusted rate per annum established pursuant to Section 6591.5, upon the amount found to have been illegally collected from the date of payment of the amount to the date of allowance of credit on account of the judgment or to a date preceding the date of the refund warrant by not more than 30 days, the date to be determined by the board."]
  -- CA:38615@RTC38615.1976176
  | .ca38615 =>
    ["If judgment is rendered for the plaintiff, the amount of the judgment shall first be credited on any timber yield tax or timber reserve fund tax due and payable from the plaintiff. The balance of the judgment shall be refunded to the plaintiff."]
  -- CA:38616@RTC38616.202143239
  | .ca38616 =>
    ["In any judgment, interest shall be allowed at the modified adjusted rate per month, or fraction thereof, as defined in Section 6591.5, upon the amount found to have been illegally collected from the date of payment of the amount to the date of allowance of credit on account of the judgment or to a date preceding the date of the refund warrant by not more than 30 days, the date to be determined by the California Department of Tax and Fee Administration."]
  -- CA:40129@RTC40129.1974991
  | .ca40129 =>
    ["If judgment is rendered for the plaintiff, the amount of the judgment shall first be credited on any surcharge due and payable from the plaintiff. The balance of the judgment shall be refunded to the plaintiff."]
  -- CA:41112@RTC41112.1976443
  | .ca41112 =>
    ["If judgment is rendered for the plaintiff, the amount of the judgment shall first be credited on any surcharge due and payable from the plaintiff. The balance of the judgment shall be refunded to the plaintiff."]
  -- CA:41113@RTC41113.2021432110
  | .ca41113 =>
    ["In any judgment, interest shall be allowed at the modified adjusted rate per annum established pursuant to Section 6591.5, upon the amount found to have been illegally collected from the date of payment of the amount to the date of allowance of credit on account of the judgment or to a date preceding the date of the refund warrant by not more than 30 days, the date to be determined by the department."]
  -- CA:43477@RTC43477.1984102059
  | .ca43477 =>
    ["In any judgment, interest shall be allowed at the modified adjusted rate per annum established pursuant to Section 6591.5, upon the amount found to have been illegally collected from the date of payment of the amount to the date of allowance of credit on account of the judgment, or to a date preceding the date of the refund warrant by not more than 30 days, the date to be determined by the board."]
  -- CA:45707@RTC45707.198713196
  | .ca45707 =>
    ["In any judgment, interest shall be allowed at the modified adjusted rate per annum established pursuant to Section 6591.5, upon the amount found to have been illegally collected from the date of payment of the amount to the date of allowance of credit on account of the judgment, or to a date preceding the date of the refund warrant by not more than 30 days, the date to be determined by the board."]
  -- CA:46527@RTC46527.19913006
  | .ca46527 =>
    ["In any judgment, interest shall be allowed at the modified adjusted rate per annum established pursuant to Section 6591.5, upon the amount found to have been illegally collected from the date of payment of the amount to the date of allowance of credit on account of the judgment, or to a date preceding the date of the refund warrant by not more than 30 days, the date to be determined by the board."]
  -- CA:50148.1@RTC50148.1.1990136670
  | .ca50148x1 =>
    ["In any judgment, interest shall be allowed at the modified adjusted rate per annum established pursuant to Section 6591.5, upon the amount found to have been illegally collected from the date of payment of the amount to the date of allowance of credit on account of the judgment, or to a date preceding the date of the refund warrant by not more than 30 days, the date to be determined by the board."]
  -- CA:45706@RTC45706.198713196
  | .ca45706 =>
    ["If judgment is rendered for the plaintiff, the amount of the judgment shall first be credited on any fees due from the plaintiff, and the balance shall be refunded to the plaintiff."]
  -- CA:46526@RTC46526.19913006
  | .ca46526 =>
    ["If judgment is rendered for the plaintiff, the amount of the judgment shall first be credited on any fees due from the plaintiff, and the balance shall be refunded to the plaintiff."]
  -- CA:55246@RTC55246.19924071
  | .ca55246 =>
    ["If judgment is rendered for the plaintiff, the amount of the judgment shall first be credited on any fee due from the plaintiff, and the balance shall be refunded to the plaintiff."]
  -- CA:55247@RTC55247.19924071
  | .ca55247 =>
    ["In any judgment, interest shall be allowed at the modified adjusted rate per annum established for overpayments pursuant to Section 6591.5, upon the amount found to have been illegally collected from the date of payment of the amount to the date of allowance of credit on account of the judgment, or to a date preceding the date of the refund warrant by not more than 30 days, the date to be determined by the board."]
  -- CA:60547@RTC60547.199491217
  | .ca60547 =>
    ["In any judgment, interest shall be allowed at the modified adjusted rate per annum established pursuant to Section 6591.5 upon the amount found to have been illegally collected from the date of payment thereof to the date of allowance of credit on account of the judgment or to a date preceding the date of the refund warrant by not more than 30 days, the date to be determined by the board."]
  -- CA:8151@RTC8151.199555513
  | .ca8151 =>
    ["In any judgment, interest shall be allowed at the modified adjusted rate per annum established pursuant to Section 6591.5 upon the amount found to have been illegally collected from the date of payment thereof to the date of allowance of credit on account of the judgment or to a date preceding the date of the refund warrant by not more than 30 days, the date to be determined by the board."]
  -- CA:41114@RTC41114.2021432111
  | .ca41114 =>
    ["A judgment shall not be rendered in favor of the plaintiff in any action brought against the department to recover any amount paid when the action is brought by or in the name of an assignee of the person paying the amount or by any person other than the person who paid the amount."]
  -- CA:43471@RTC43471.19817563
  | .ca43471 =>
    ["No injunction or writ of mandate or other legal or equitable process shall issue in any suit, action, or proceeding in any court against this state or against any office of the state to prevent or enjoin the collection of any tax sought to be collected."]
  -- CA:45701@RTC45701.198713196
  | .ca45701 =>
    ["No injunction or writ of mandate or other legal or equitable process shall issue in any suit, action, or proceeding in any court against this state or against any office of the state to prevent or enjoin the collection of any fee sought to be collected."]
  -- CA:46521@RTC46521.19913006
  | .ca46521 =>
    ["No injunction or writ of mandate or other legal or equitable process shall issue in any suit, action, or proceeding in any court against this state or against any office of the state to prevent or enjoin the collection of any fee sought to be collected."]
  -- CA:50143@RTC50143.198914426
  | .ca50143 =>
    ["No injunction or writ of mandate or other legal or equitable process shall issue in any suit, action, or proceeding in any court against this state or against any office of the state to prevent or enjoin the collection of any fee sought to be collected."]
  -- CA:60548@RTC60548.199491217
  | .ca60548 =>
    ["A judgment shall not be rendered in favor of the plaintiff in any action brought against the board to recover any amount paid when the action is brought by or in the name of an assignee of the person paying the tax or by any person other than the person who paid the tax."]
  -- CA:19132.5@RTC19132.5.20225510
  | .ca19132x5 =>
    ["(a) (1) An individual taxpayer may elect to request a one-time abatement of a timeliness penalty under this section for a timeliness penalty that has been considered and rejected for abatement pursuant to the provisions of the section under which the penalty is imposed.",
    "(2) An individual taxpayer may, in lieu of requesting consideration for abatement pursuant to the section under which the timeliness penalty is imposed, instead request a one-time abatement of a timeliness penalty under this section.",
    "(b) If a taxpayer described in subdivision (a) requests, either orally or in writing, the abatement of a timeliness penalty pursuant to this section, the timeliness penalty shall be abated if all of the following apply:",
    "(1) The taxpayer has not previously been required to file a California personal income tax return under Part 10 (commencing with Section 17001) or has not previously been granted abatement under this section.",
    "(2) The taxpayer has filed all returns required under Part 10 (commencing with Section 17001) as of the date of the taxpayer’s request for abatement under this section.",
    "(3) Excluding the timeliness penalty that is the subject of the abatement request under this section, the taxpayer has paid in full, or arranged to pay pursuant to an installment agreement, any tax, penalties, fees, and interest due for the required returns pursuant to paragraph (2) and the taxpayer is current with all installment payments.",
    "(c) For purposes of this section, “timeliness penalty” means a penalty imposed under Section 19131 or 19132 for one taxable year with respect to a return filed by an individual for that taxable year.",
    "(d) For purposes of this section:",
    "(1) A timeliness penalty imposed and subsequently abated due to a determination of reasonable cause, or reasonable cause and not willful neglect, with respect to the taxpayer or the taxpayer’s spouse shall be considered to have not been imposed for purposes of determining eligibility for timeliness penalty abatement under this section.",
    "(2) A timeliness penalty shall be considered imposed on the original due date of the return for the taxable year for which the penalty is imposed.",
    "(e) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any rule, guideline, or procedure prescribed by the Franchise Tax Board pursuant to this section.",
    "(f) This section shall apply to requests for abatement made for taxable years beginning on or after January 1, 2022."]
  -- CA:19134@RTC19134.20101445
  | .ca19134 =>
    ["(a) The provisions of Section 6657 of the Internal Revenue Code, relating to bad checks, shall apply except as otherwise provided.",
    "(b) Section 6657 of the Internal Revenue Code, relating to bad checks, is modified to apply to payments made by credit card remittance or electronic funds transfer (as provided by Section 19011) in addition to payments made by check or money order.",
    "(c) For payments received prior to January 1, 1993, this section shall be applied only to payments pertaining to taxable years beginning on or after January 1, 1990.",
    "(d) For payments received on or after January 1, 1993, this section shall be applied to all payments, without regard to taxable year.",
    "(e) The amendments made to Section 6657 of the Internal Revenue Code by Public Law 110-28 that are incorporated by reference under this section shall apply to all payments received after the effective date of the act adding this subdivision, without regard to taxable year."]
  -- CA:19254@RTC19254.20193837
  | .ca19254 =>
    ["(a) (1) If any person, other than an organization exempt from taxation under Section 23701, fails to pay any amount of tax, penalty, addition to tax, interest, or other liability imposed and delinquent under Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), Part 32 (commencing with Section 61000), Title 25 (commencing with Section 100800) of the Government Code, or this part, a collection cost recovery fee shall be imposed if the Franchise Tax Board has mailed notice to that person for payment that advises that continued failure to pay the amount due may result in collection action, including the imposition of a collection cost recovery fee. The collection cost recovery fee shall be in the amount of:",
    "(A) In the case of an individual, partnership, limited liability company classified as a partnership for California income tax purposes, or fiduciary, eighty-eight dollars ($88) or an amount as adjusted under subdivision (b).",
    "(B) In the case of a corporation or limited liability company classified as a corporation for California income tax purposes, one hundred sixty-six dollars ($166) or an amount as adjusted under subdivision (b).",
    "(2) If any person, other than an organization exempt from taxation under Section 23701, fails or refuses to make and file a tax return required by Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part, within 25 days after formal legal demand to file the tax return is mailed to that person by the Franchise Tax Board, the Franchise Tax Board shall impose a filing enforcement cost recovery fee in the amount of:",
    "(A) In the case of an individual, partnership, limited liability company classified as a partnership for California income tax purposes, or fiduciary, fifty-one dollars ($51) or an amount as adjusted under subdivision (b).",
    "(B) In the case of a corporation or limited liability company classified as a corporation for California income tax purposes, one hundred nineteen dollars ($119) or an amount as adjusted under subdivision (b).",
    "(b) For fees imposed under this section during the fiscal year 1993–94 and fiscal years thereafter, the amount of those fees shall be set to reflect actual costs and shall be specified in the annual Budget Act.",
    "(c) Interest shall not accrue with respect to the cost recovery fees provided by this section.",
    "(d) The amounts provided by this section are obligations imposed by this part and may be collected in any manner provided under this part for the collection of a tax.",
    "(e) Subdivision (a) is operative with respect to the notices for payment or formal legal demands to file, either of which is mailed on or after September 15, 1992.",
    "(f) The Franchise Tax Board shall determine the total amount of the cost recovery fees collected or accrued through June 30, 1993, and shall notify the Controller of that amount. The Controller shall transfer that amount to the Franchise Tax Board, and that amount is hereby appropriated to the board for the 1992–93 fiscal year for reimbursement of its collection and filing enforcement efforts."]
  -- CA:19138@RTC19138.201535920
  | .ca19138 =>
    ["(a) (1) A taxpayer subject to the tax imposed under Part 11 (commencing with Section 23001) with an understatement of tax for any taxable year shall be subject to the penalty imposed under this section if that understatement exceeds the greater of the following:",
    "(A) One million dollars ($1,000,000).",
    "(B) Twenty percent of the tax shown on an original return or shown on an amended return filed on or before the original or extended due date of the return for the taxable year.",
    "(2) For taxpayers that are required to be included in a combined report under Section 25101 or authorized to be included in a combined report under Section 25101.15, the threshold amount prescribed in subparagraph (A) or subparagraph (B) of paragraph (1) shall apply to the aggregate amount of tax liability under Part 11 (commencing with Section 23001) for all taxpayers that are required to be or authorized to be included in a combined report.",
    "(b) (1) The penalty under this section shall be an amount equal to 20 percent of any understatement of tax. For purposes of this section, “understatement of tax” means the amount by which the tax imposed by Part 11 (commencing with Section 23001) exceeds the amount of tax shown on an original return or shown on an amended return filed on or before the original or extended due date of the return for the taxable year.",
    "(2) For any taxable year beginning before January 1, 2008, the amount of tax paid on or before May 31, 2009, and shown on an amended return filed on or before May 31, 2009, shall be treated as the amount of tax shown on an original return for purposes of this section.",
    "(3) The amount of additional tax shown on the first amended return reflecting a proper election under Section 338 of the Internal Revenue Code, relating to certain stock purchases treated as asset acquisitions, shall be treated as if that amount was included in the amount of tax shown on an original return for purposes of this section.",
    "(c) The penalty imposed by this section shall be in addition to any other penalty imposed under Part 11 (commencing with Section 23001) or this part.",
    "(d) Article 3 (commencing with Section 19031), relating to deficiency assessments, shall not apply with respect to the assessment or collection of any penalty imposed by subdivision (a).",
    "(e) A refund or credit for any amounts paid to satisfy a penalty imposed under this section may be allowed only on the grounds that the amount of the penalty was not properly computed by the Franchise Tax Board.",
    "(f) No penalty shall be imposed under this section on any understatement to the extent that the understatement is attributable to any of the following:",
    "(1) (A) A change in law that is enacted, promulgated, issued, or becomes final after the earlier of either of the following dates:",
    "(i) The date the taxpayer files the return for the taxable year for which the change is operative.",
    "(ii) The extended due date for the return of the taxpayer for the taxable year for which the change is operative.",
    "(B) For purposes of this paragraph, a “change of law” means a statutory change or an interpretation of law or rule of law by regulation, legal ruling of counsel, within the meaning of subdivision (b) of Section 11340.9 of the Government Code, or a published federal or California court decision.",
    "(C) The Franchise Tax Board shall implement this paragraph in a reasonable manner.",
    "(2) The imposition of an alternative apportionment or allocation method by the Franchise Tax Board under the authority of Section 25137 because the standard allocation and apportionment provisions of Article 2 (commencing with Section 25120) and the regulations thereunder do not fairly represent the extent of the taxpayer’s business activity in this state.",
    "(3) A change to the taxpayer’s federal accounting method pursuant to Section 446 of the Internal Revenue Code, relating to general rule for methods of accounting, that is applicable for purposes of Part 11 (commencing with Section 23001), but only to the extent of understatements for taxable years where the due date of the return, without regard to any extension of time for filing the return, is before the date of consent of the secretary to that change of accounting method.",
    "(g) No penalty shall be imposed under this section to the extent that a taxpayer’s understatement is attributable to the taxpayer’s reasonable reliance on written advice of the Franchise Tax Board, but only if the written advice was a legal ruling by the Chief Counsel, within the meaning of paragraph (1) of subdivision (a) of Section 21012.",
    "(h) (1) This section shall apply to each taxable year beginning on or after January 1, 2003, for which the statute of limitations on assessment has not expired.",
    "(2) The amendments made to this section by Chapter 721 of the Statutes of 2010 shall apply to each taxable year beginning on or after January 1, 2010.",
    "(3) (A) Except as otherwise provided, the amendments made to this section by the act adding this paragraph shall apply to each taxable year beginning on or after January 1, 2015.",
    "(B) The provisions of paragraph (2) of subdivision (f), as added by the act adding this paragraph, shall apply to understatements for any taxable year for which the statute of limitations on assessments has not expired as of the effective date of the act adding this paragraph."]
  -- CA:19131.5@RTC19131.5.20193919
  | .ca19131x5 =>
    ["(a) Section 6164 of the Internal Revenue Code, relating to extension of time for payment of taxes by corporations expecting carrybacks, shall apply, except as otherwise provided.",
    "(b) (1) Section 6164 of the Internal Revenue Code is modified by substituting the phrase “Secretary or the Franchise Tax Board” for the word “Secretary” in each place it appears.",
    "(2) Section 6164(a) of the Internal Revenue Code is modified by substituting the phrase “Part 11 (commencing with Section 23001)” in lieu of the phrase “subtitle A.”",
    "(3) Section 6164(b) of the Internal Revenue Code, relating to contents of statement, is modified by substituting the phrase “Section 24416” in lieu of the phrase “Section 172(b).”",
    "(4) Section 6164(d)(2) of the Internal Revenue Code shall not apply.",
    "(5) Section 6164(h) of the Internal Revenue Code, relating to jeopardy, is modified as follows:",
    "(A) By substituting the phrase “he or the Franchise Tax Board” for the word “he” in each place it appears.",
    "(B) By substituting the phrase “him or the Franchise Tax Board” for the word “him” in each place it appears.",
    "(6) Section 6164(i) of the Internal Revenue Code, relating to consolidated returns, is modified by substituting the phrase “combined report” in lieu of the phrase “consolidated return” in each place it appears.",
    "(c) This section shall not apply to a carryback of a net operating loss attributable to taxable years beginning on or after January 1, 2019."]
end TaxLaw.StateProcedureClaimToRecoverLaw
