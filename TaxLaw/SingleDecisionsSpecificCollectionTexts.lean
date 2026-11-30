import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.SingleDecisionsSpecificCollectionLaw
open Lean

inductive Code where
  | byCA_60546
  | byCA_8127
  | byCA_8150
  | byCA_9174
  | byCA_11522
  | byCA_38562
  | byCA_1609_8
  | byCA_1752_1
  | byCA_1815
  | byCA_2134
  | byCA_13411
  | byCA_13502
  | byCA_13517
  | byCA_13531
  | byCA_13534
  | byCA_13560
  | byCA_13561
  | byCA_13562
  | byCA_13601
  | byCA_13615
  | byCA_13620
  | byCA_13622
  | byCA_13680
  | byCA_13810
  | byCA_13820_7
  | byCA_13820_9
  | byCA_13820
  | byCA_13830_13
  | byCA_13830_1
  | byCA_13830_3
  | byCA_13830_4
  | byCA_13830_8
  | byCA_14000
  | byCA_14001
  | byCA_14002
  | byCA_16702
  | byCA_16731
  | byCA_16750
  | byCA_16800
  | byCA_16810
  | byCA_16820
  | byCA_16830
  | byCA_16850
  | byCA_16851
  | byCA_16860
  | byCA_16861
  | byCA_16880
  | byCA_16881
  | byUS_2054
  | byUS_2208
  | byUS_2209
  | byCA_30212
  | byCA_38401
  | byCA_40051
  | byCA_40053
  | byCA_60362
  | byCA_7728
  | byCA_8751
  | byUS_4403
  | byUS_4904
  | byCA_60062
  | byCA_60103
  | byCA_60112
  | byCA_60113
  | byCA_60653
  | byCA_8620
  | byCA_8621
  | byCA_9304
  | byCA_24637
  | byCA_24675
  | byCA_24725
  | byUS_482
  | byCA_19004
  | byUS_6165
  | byUS_6657
  | byCA_23301_5
  | byCA_23301_6
  | byCA_23305_2
  | byCA_23305
  | byCA_23305a
  | byCA_23362
  | byCA_23363
  | byCA_18037
  | byCA_24309
  | byCA_24948
  | byCA_24949_3
  | byCA_24949
  | byCA_24961
  | byCA_24990_7
  | byUS_109
  | byCA_17278_5
  | byCA_24351
  | byCA_24354
  | byCA_25102
  | byCA_25103
  | byCA_25104
  | byCA_25116
  | byCA_25126
  | byCA_25129
  | byCA_25130
  | byCA_25131
  | byCA_17510
  | byCA_218_5
  | byCA_17631
  | byCA_17632
  | byCA_17636
  | byCA_17638
  | byCA_23701b
  | byCA_23701c
  | byCA_23701e
  | byCA_23701g
  | byCA_23701i
  | byCA_23701j
  | byCA_23701k
  | byCA_23701p
  | byCA_23701w
  | byCA_23701z
  | byCA_23736_2
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .byCA_60546 => "60546"
  | .byCA_8127 => "8127"
  | .byCA_8150 => "8150"
  | .byCA_9174 => "9174"
  | .byCA_11522 => "11522"
  | .byCA_38562 => "38562"
  | .byCA_1609_8 => "1609.8"
  | .byCA_1752_1 => "1752.1"
  | .byCA_1815 => "1815"
  | .byCA_2134 => "2134"
  | .byCA_13411 => "13411"
  | .byCA_13502 => "13502"
  | .byCA_13517 => "13517"
  | .byCA_13531 => "13531"
  | .byCA_13534 => "13534"
  | .byCA_13560 => "13560"
  | .byCA_13561 => "13561"
  | .byCA_13562 => "13562"
  | .byCA_13601 => "13601"
  | .byCA_13615 => "13615"
  | .byCA_13620 => "13620"
  | .byCA_13622 => "13622"
  | .byCA_13680 => "13680"
  | .byCA_13810 => "13810"
  | .byCA_13820_7 => "13820.7"
  | .byCA_13820_9 => "13820.9"
  | .byCA_13820 => "13820"
  | .byCA_13830_13 => "13830.13"
  | .byCA_13830_1 => "13830.1"
  | .byCA_13830_3 => "13830.3"
  | .byCA_13830_4 => "13830.4"
  | .byCA_13830_8 => "13830.8"
  | .byCA_14000 => "14000"
  | .byCA_14001 => "14001"
  | .byCA_14002 => "14002"
  | .byCA_16702 => "16702"
  | .byCA_16731 => "16731"
  | .byCA_16750 => "16750"
  | .byCA_16800 => "16800"
  | .byCA_16810 => "16810"
  | .byCA_16820 => "16820"
  | .byCA_16830 => "16830"
  | .byCA_16850 => "16850"
  | .byCA_16851 => "16851"
  | .byCA_16860 => "16860"
  | .byCA_16861 => "16861"
  | .byCA_16880 => "16880"
  | .byCA_16881 => "16881"
  | .byUS_2054 => "US:2054"
  | .byUS_2208 => "US:2208"
  | .byUS_2209 => "US:2209"
  | .byCA_30212 => "30212"
  | .byCA_38401 => "38401"
  | .byCA_40051 => "40051"
  | .byCA_40053 => "40053"
  | .byCA_60362 => "60362"
  | .byCA_7728 => "7728"
  | .byCA_8751 => "8751"
  | .byUS_4403 => "US:4403"
  | .byUS_4904 => "US:4904"
  | .byCA_60062 => "60062"
  | .byCA_60103 => "60103"
  | .byCA_60112 => "60112"
  | .byCA_60113 => "60113"
  | .byCA_60653 => "60653"
  | .byCA_8620 => "8620"
  | .byCA_8621 => "8621"
  | .byCA_9304 => "9304"
  | .byCA_24637 => "24637"
  | .byCA_24675 => "24675"
  | .byCA_24725 => "24725"
  | .byUS_482 => "US:482"
  | .byCA_19004 => "19004"
  | .byUS_6165 => "US:6165"
  | .byUS_6657 => "US:6657"
  | .byCA_23301_5 => "23301.5"
  | .byCA_23301_6 => "23301.6"
  | .byCA_23305_2 => "23305.2"
  | .byCA_23305 => "23305"
  | .byCA_23305a => "23305a"
  | .byCA_23362 => "23362"
  | .byCA_23363 => "23363"
  | .byCA_18037 => "18037"
  | .byCA_24309 => "24309"
  | .byCA_24948 => "24948"
  | .byCA_24949_3 => "24949.3"
  | .byCA_24949 => "24949"
  | .byCA_24961 => "24961"
  | .byCA_24990_7 => "24990.7"
  | .byUS_109 => "US:109"
  | .byCA_17278_5 => "17278.5"
  | .byCA_24351 => "24351"
  | .byCA_24354 => "24354"
  | .byCA_25102 => "25102"
  | .byCA_25103 => "25103"
  | .byCA_25104 => "25104"
  | .byCA_25116 => "25116"
  | .byCA_25126 => "25126"
  | .byCA_25129 => "25129"
  | .byCA_25130 => "25130"
  | .byCA_25131 => "25131"
  | .byCA_17510 => "17510"
  | .byCA_218_5 => "218.5"
  | .byCA_17631 => "17631"
  | .byCA_17632 => "17632"
  | .byCA_17636 => "17636"
  | .byCA_17638 => "17638"
  | .byCA_23701b => "23701b"
  | .byCA_23701c => "23701c"
  | .byCA_23701e => "23701e"
  | .byCA_23701g => "23701g"
  | .byCA_23701i => "23701i"
  | .byCA_23701j => "23701j"
  | .byCA_23701k => "23701k"
  | .byCA_23701p => "23701p"
  | .byCA_23701w => "23701w"
  | .byCA_23701z => "23701z"
  | .byCA_23736_2 => "23736.2"

def Code.words : Code → List String
  -- CA:60546@RTC60546.199491217
  | .byCA_60546 =>
    ["If judgment is rendered for the plaintiff, the amount of the judgment shall first be credited on any amounts due from the plaintiff under this part, Part 2 (commencing with Section 7301), and Part 3 (commencing with Section 8601), and the balance of the judgment shall be refunded to the plaintiff."]
  -- CA:8127@RTC8127.194137
  | .byCA_8127 =>
    ["The Controller shall thereupon credit the excess on any amounts then due from the person under this part and refund the balance to the person or his successors, administrators, executors, or assigns."]
  -- CA:8150@RTC8150.2000105337
  | .byCA_8150 =>
    ["If judgment is rendered for the plaintiff, the amount of the judgment shall first be credited on any taxes due from the plaintiff under this part, Part 3 (commencing with Section 8601), and Part 31 (commencing with Section 60001), and the balance of the judgment shall be refunded to the plaintiff."]
  -- CA:9174@RTC9174.199555532
  | .byCA_9174 =>
    ["If judgment is rendered for the plaintiff, the amount of the judgment shall first be credited on any amounts due from the plaintiff under this part, Part 2 (commencing with Section 7301), and Part 31 (commencing with Section 60001), and the balance of the judgment shall be refunded to the plaintiff. In any judgment, interest shall be allowed at the modified adjusted rate per annum established pursuant to Section 6591.5 upon the amount found to have been illegally collected from the date of payment of the amount to the date of allowance of credit on account of the judgment or to a date preceding the date of the refund warrant by not more than 30 days, the date to be determined by the board."]
  -- CA:11522@RTC11522.199123614
  | .byCA_11522 =>
    ["If the purchaser of a business fails to withhold a sufficient amount of the purchase price as required, the purchaser becomes personally liable for the payment of the amount required to be withheld by him or her to the extent of the purchase price, valued in money. Within 60 days after receiving a written request from the purchaser for a certificate, or within 60 days from the date the former owner’s records are made available for audit, whichever period expires later, but in any event not later than 90 days after receiving the request, or 90 days from the date of the sale of the business, whichever period expires later, the board shall either issue the certificate or mail notice to the purchaser, at his or her address as it appears on the records of the board, of the amount that must be paid as a condition of issuing the certificate. Failure of the board to mail the notice will release the purchaser from any further obligation to withhold from the purchase price as provided in this article. The last date upon which the obligation of the successor may be enforced shall be not later than three years after the date the board is notified of the purchase of the business."]
  -- CA:38562@RTC38562.199123617
  | .byCA_38562 =>
    ["If the purchaser of a business fails to withhold from the purchase price as required, the purchaser becomes personally liable for the payment of the amount required to be withheld by him or her to the extent of the purchase price, valued in money. Within 60 days after receiving a written request from the purchaser for a certificate, or within 60 days from the date the former owner’s records are made available for audit, whichever period expires the later, but in any event not later than 90 days after receiving the request, or 90 days from the date of the sale of the business, whichever period expires later, the board shall either issue the certificate or mail notice to the purchaser, at his or her address as it appears on the records of the board, of the amount that must be paid as a condition of issuing the certificate. Failure of the board to mail the notice will release the purchaser from any further obligation to withhold from the purchase price as above provided. The last date upon which the obligation of the successor may be enforced shall be not later than three years after the date the board is notified of the purchase of the business."]
  -- CA:1609.8@RTC1609.8.1974180
  | .byCA_1609_8 =>
    ["When valuing property, a county board shall follow the provisions set forth in Section 402.5."]
  -- CA:1752.1@RTC1752.1.20171321
  | .byCA_1752_1 =>
    ["A multijurisdictional assessment appeals board shall be established by enactment of an ordinance, which shall be operative for not less than four years, by each participating county."]
  -- CA:1815@RTC1815.1982327146
  | .byCA_1815 =>
    ["When valuing property, the board shall follow the provisions set forth in Section 402.5."]
  -- CA:2134@RTC2134.19671192
  | .byCA_2134 =>
    ["Any district levying or causing to be levied a tax in accordance with the provisions of this part may levy or cause to be levied a tax in one or more counties in excess of any maximum tax rate established by law or pursuant to law; provided that the total revenue to be received from the tax levies in all counties does not exceed the total revenue which would have been received by the district by levying the tax at the maximum rate in all counties without complying with the provisions of this part."]
  -- CA:13411@RTC13411.1982153515
  | .byCA_13411 =>
    ["“Federal credit” means the maximum amount of the credit for state death taxes allowed by Section 2011 of the United States Internal Revenue Code of 1954, as amended or renumbered in respect to a decedent’s taxable estate."]
  -- CA:13502@RTC13502.1982153515
  | .byCA_13502 =>
    ["If the personal representative has obtained an extension of time for filing the federal estate tax return, the filing required by Section 13501 shall be similarly extended until the end of the time period granted in the extension of time for the federal estate tax return. A true copy of the federal extension shall be filed with the Controller."]
  -- CA:13517@RTC13517.1982153515
  | .byCA_13517 =>
    ["In the case of a false or fraudulent return or failure to file a return, the Controller may determine the tax at any time."]
  -- CA:13531@RTC13531.1982153515
  | .byCA_13531 =>
    ["The tax imposed by this part is due and payable at the date of the decedent’s death."]
  -- CA:13534@RTC13534.19983238
  | .byCA_13534 =>
    ["In the case of any decedent dying on or after January 1, 1999, Section 6166 of the Internal Revenue Code, enacted as of January 1, 1998, shall apply to any tax due, and the interest rate on amounts due, as provided in Section 6601(j) of the Internal Revenue Code, enacted as of January 1, 1998, shall apply in lieu of the rate provided in Section 13550."]
  -- CA:13560@RTC13560.1982153515
  | .byCA_13560 =>
    ["Whenever the Controller determines that the tax due under this part has been over paid, the person making payment shall be entitled to a refund of the amount erroneously paid on presentation of proof satisfactory to the Controller that he or she is entitled to a refund."]
  -- CA:13561@RTC13561.1982153515
  | .byCA_13561 =>
    ["An application for the refund shall be made to the Controller within one year after the date the federal estate tax has been finally determined."]
  -- CA:13562@RTC13562.1982153515
  | .byCA_13562 =>
    ["On proof satisfactory that the applicant is entitled to a refund, the Controller shall draw his or her warrant upon the Treasurer in favor of the person who paid the tax in the amount erroneously paid, and the Treasurer shall refund that amount."]
  -- CA:13601@RTC13601.1982153515
  | .byCA_13601 =>
    ["The state may enforce its claim for any tax imposed by this part and enforce the lien of the tax by a civil action in any court of competent jurisdiction against any person liable for the tax or against any property subject to the lien."]
  -- CA:13615@RTC13615.1996872149
  | .byCA_13615 =>
    ["At any time within 10 years after any person is delinquent in the payment of any amount herein required to be paid, or within 10 years after the last recording or filing of a notice of state tax lien under Section 7171 of the Government Code, the Controller or his or her authorized representative may issue a warrant for the enforcement of any liens and for the collection of any amount required to be paid to the state under this part. The warrant shall be directed to any sheriff or marshal and shall have the same effect as a writ of execution. The warrant shall be levied and sale made pursuant to it in the same manner and with the same effect as a levy of and sale pursuant to a writ of execution."]
  -- CA:13620@RTC13620.1982153515
  | .byCA_13620 =>
    ["At any time after a tax imposed by this part is delinquent, the Controller may have a writ of execution issued for the enforcement of any judgment rendered pursuant to this part in respect to the tax."]
  -- CA:13622@RTC13622.1982153515
  | .byCA_13622 =>
    ["No fee shall be exacted from the Controller for the issuance of execution of the writ."]
  -- CA:13680@RTC13680.1982153515
  | .byCA_13680 =>
    ["Proceedings for the collection of any tax imposed by this part may be commenced at any time after the tax is due and within 10 years from and after the time a delinquency determination is issued pursuant to the provisions of this part."]
  -- CA:13810@RTC13810.1982153515
  | .byCA_13810 =>
    ["When the Controller claims that a decedent was domiciled in this state at the time of his or her death and the taxing authorities of another state or states make a like claim on behalf of their state or states, the Controller may make a written agreement of compromise with the other taxing authorities and the executor or administrator that a certain sum shall be accepted in full satisfaction of any and all death taxes imposed by this state, including any interest to the date of filing the agreement. The agreement shall also fix the amount to be accepted by the other states in full satisfaction of death taxes. The executor or administrator is hereby authorized to make that agreement. Either the Controller or the executor or administrator shall file the agreement, or a duplicate, with the authority that would be empowered to determine death taxes for this state if there had been no agreement; and thereupon the tax shall be deemed conclusively fixed as therein provided. Unless the tax is paid within 90 days after filing the agreement, interest shall thereafter accrue upon the amount fixed in the agreement but the time between the decedent’s death and the filing shall not be included in computing the interest."]
  -- CA:13820.7@RTC13820.7.1982153515
  | .byCA_13820_7 =>
    ["Nothing contained herein shall prevent at any time a written compromise, if otherwise lawful, by all parties to the agreement made pursuant to Section 13820, fixing the amounts to be accepted by this and any other state involved in full satisfaction of death taxes."]
  -- CA:13820.9@RTC13820.9.1982153515
  | .byCA_13820_9 =>
    ["This article shall apply only to cases in which each of the states involved has a law identical with or substantially similar to this act."]
  -- CA:13820@RTC13820.1982153515
  | .byCA_13820 =>
    ["When the Controller claims that a decedent was domiciled in this state at the time of his or her death and the taxing authorities of another state or states make a like claim on behalf of their state or states, the Controller may make a written agreement with the other taxing authorities and with the executor or administrator to submit the controversy to the decision of a board consisting of one or any uneven number of arbitrators (hereafter referred to in this article as “board”). The executor or administrator is hereby authorized to make the agreement. The parties to the agreement shall select the arbitrator or arbitrators."]
  -- CA:13830.13@RTC13830.13.1982153515
  | .byCA_13830_13 =>
    ["This article shall be applicable only to cases in which each of the states involved in the dispute has in effect therein a law substantially similar hereto. However, nothing contained in this section shall prohibit the application of this article or any part hereof where any of the other states involved in the dispute have in effect therein a law empowering the tax authority to voluntarily enter into a binding arbitration or compromise agreement and such an agreement is so entered into."]
  -- CA:13830.1@RTC13830.1.1982153515
  | .byCA_13830_1 =>
    ["In any case in which this state and one or more other states each claims that it was the domicile of a decedent at his or her death, at any time prior to the commencement of legal action for determination of domicile within this state or within 60 days thereafter, any executor, or the taxing official of any such state, may elect to invoke the provisions of this article. That executor or taxing official shall send a notice of that election by registered mail, receipt requested, to the taxing official of each such state and to each executor, ancillary administrator, and interested person. Within 40 days after the receipt of that notice of election, any executor may reject that election by sending a notice, by registered mail, receipt requested, to all persons originally required to be sent a notice of election. When an election has been rejected by an executor, no further proceedings shall be had under this article. If that election is not rejected within the 40-day period, the dispute as to death taxes shall be determined solely as provided in this article. No other proceedings to determine or assess those death taxes shall thereafter be prosecuted in any court of this state or otherwise."]
  -- CA:13830.3@RTC13830.3.1982153515
  | .byCA_13830_3 =>
    ["If in any case it appears that an agreement cannot be reached, as provided in Section 13830.2, or if one year shall have elapsed from the date of the election without an agreement having been reached, the domicile of the decedent at the time of his or her death shall be determined solely for death tax purposes as provided for in this article."]
  -- CA:13830.4@RTC13830.4.1982153515
  | .byCA_13830_4 =>
    ["Where only this state and one other state are involved, the Controller and the taxing official of the other state shall each appoint a member of a board of arbitration, and these members shall appoint the third member of the board. If this state and more than one other state are involved, the taxing officials thereof shall agree upon the authorities charged with the duty of administering death tax laws in three states not involved in the dispute and each of these authorities shall appoint a member of the board of arbitration. The board shall select one of its members as chairman."]
  -- CA:13830.8@RTC13830.8.1982153515
  | .byCA_13830_8 =>
    ["The board shall determine the domicile of the decedent at the time of his or her death. This determination is final and conclusive and binds this state, and all of its judicial and administrative officials on all questions concerning the domicile of the decedent for death tax purposes. If the board does not render a determination within one year from the time that it is fully constituted, all authority of the board shall cease and the bar to court proceedings set forth in Section 13830.1 shall no longer exist."]
  -- CA:14000@RTC14000.1982153515
  | .byCA_14000 =>
    ["The superior court which has jurisdiction in probate of the estate of any decedent shall hear and determine all questions relative to any tax imposed by this part, whether the property listed in the estate tax return, or any portion thereof, is in the estate or not."]
  -- CA:14001@RTC14001.1982153515
  | .byCA_14001 =>
    ["In a case where a deceased resident of this state leaves no estate subject to probate administration, the superior court in which the decedent resided at the date of death shall hear and determine all questions relative to any tax imposed by this part."]
  -- CA:14002@RTC14002.1982153515
  | .byCA_14002 =>
    ["In the case of a decedent who was not a resident of this state at the time of his or her death, the superior court of the county in which the decedent’s real property is situated, or, if he or she had no real property in this state, the superior court of the county in which any of his or her personal property is situated, has jurisdiction to hear and determine all questions relative to any tax imposed by this part. If the decedent leaves property in more than one county, the superior court of any such county whose jurisdiction is first invoked has exclusive jurisdiction."]
  -- CA:16702@RTC16702.198711382
  | .byCA_16702 =>
    ["“Generation-skipping transfer” includes every transfer subject to the tax imposed under Chapter 13 of Subtitle B of the Internal Revenue Code of 1986, as amended, where the original transferor is a resident of the State of California at the date of original transfer, or the property transferred is real or personal property in California."]
  -- CA:16731@RTC16731.19771079
  | .byCA_16731 =>
    ["In the case of a false or fraudulent return or failure to file a return, the Controller may determine the tax at any time."]
  -- CA:16750@RTC16750.19771079
  | .byCA_16750 =>
    ["The person liable for payment of the federal generation skipping transfer tax shall be liable for the tax imposed by this part."]
  -- CA:16800@RTC16800.19771079
  | .byCA_16800 =>
    ["The state may enforce its claim for any tax imposed by this part and enforce the lien of the tax by a civil action in any court of competent jurisdiction against any person liable for the tax or against any property subject to the lien."]
  -- CA:16810@RTC16810.19878942
  | .byCA_16810 =>
    ["The tax imposed by this part is a lien in the manner prescribed in Section 13610 upon the property transferred from the time the generation skipping transfer is made and until the expiration of 10 years from and after the time a deficiency determination is issued pursuant to the provisions of this part or until the tax is paid, whichever is earlier."]
  -- CA:16820@RTC16820.19771079
  | .byCA_16820 =>
    ["At any time after a tax imposed by this part is delinquent, the Controller may have a writ of execution issued for the enforcement of any judgment rendered pursuant to this part in respect to the tax."]
  -- CA:16830@RTC16830.19771079
  | .byCA_16830 =>
    ["Proceedings for the collection of any tax imposed by this part may be commmenced at any time after the tax is due and within 10 years from and after the time a deficiency determination is issued pursuant to the provisions of this part."]
  -- CA:16850@RTC16850.19771079
  | .byCA_16850 =>
    ["If the Controller finds that there has been an overpayment of tax by a taxpayer for any reason, the amount of the overpayment shall be refunded to the taxpayer."]
  -- CA:16851@RTC16851.19771079
  | .byCA_16851 =>
    ["No refund shall be allowed or made after four years from the last day prescribed for filing the return or after one year from the date of the overpayment, whichever period expires the later, unless before the expiration of such period a claim therefor is filed by the taxpayer, or unless before the expiration of such period the Controller makes a refund. A claim for refund may be filed in such form as the Controller may prescribe, and the Controller shall allow or deny the claim, in whole or in part, and mail a notice of such determination to the claimant at the address stated on the claim."]
  -- CA:16860@RTC16860.19771079
  | .byCA_16860 =>
    ["Within four years from the last date prescribed for filing the return or within one year from the date the tax was paid, or within 90 days after a determination under Section 16851 is issued, whichever is later, any person who has paid the tax may bring an action against the state in the superior court having jurisdiction to have the tax refunded, in whole or in part."]
  -- CA:16861@RTC16861.19771079
  | .byCA_16861 =>
    ["Process in the action directed to the state shall be served on the Controller."]
  -- CA:16880@RTC16880.19771079
  | .byCA_16880 =>
    ["The superior court of the county in which a transferor resident of this state resided at the date of any generation skipping transfer made by him has jurisdiction to hear and determine all questions relative to any tax imposed by this part on the gift."]
  -- CA:16881@RTC16881.19771079
  | .byCA_16881 =>
    ["In the case of a transferor who was not a resident of this state at the date of any generation skipping transfer made by him, the superior court of the county in which any of the transferor’s real property is situated, or, if he has no real property in this state, the superior court of the county in which any of his personal property is situated, has jurisdiction to hear and determine all questions relative to any tax imposed by this part. If the transferor has property in more than one county, the superior court of any such county whose jurisdiction is first invoked has exclusive jurisdiction."]
  -- US:2054
  | .byUS_2054 =>
    ["For purposes of the tax imposed by section 2001, the value of the taxable estate shall be determined by deducting from the value of the gross estate losses incurred during the settlement of estates arising from fires, storms, shipwrecks, or other casualties, or from theft, when such losses are not compensated for by insurance or otherwise."]
  -- US:2208
  | .byUS_2208 =>
    ["A decedent who was a citizen of the United States and a resident of a possession thereof at the time of his death shall, for purposes of the tax imposed by this chapter, be considered a “citizen” of the United States within the meaning of that term wherever used in this title unless he acquired his United States citizenship solely by reason of (1) his being a citizen of such possession of the United States, or (2) his birth or residence within such possession of the United States."]
  -- US:2209
  | .byUS_2209 =>
    ["A decedent who was a citizen of the United States and a resident of a possession thereof at the time of his death shall, for purposes of the tax imposed by this chapter, be considered a “nonresident not a citizen of the United States” within the meaning of that term wherever used in this title, but only if such person acquired his United States citizenship solely by reason of (1) his being a citizen of such possession of the United States, or (2) his birth or residence within such possession of the United States."]
  -- CA:30212@RTC30212.200389010
  | .byCA_30212 =>
    ["The board shall forthwith collect the tax, penalty, and interest due from the unlicensed person by seizure and sale of property in the manner prescribed for the collection of a delinquent monthly tax."]
  -- CA:38401@RTC38401.1976176
  | .byCA_38401 =>
    ["The taxes imposed by this part are due and payable to the board quarterly on or before the last day of the month next succeeding each quarterly period in which the scaling date for the timber harvested occurs."]
  -- CA:40051@RTC40051.1974991
  | .byCA_40051 =>
    ["The surcharges imposed by this part and the amounts thereof required to be collected by electric utilities are due quarterly on or before the last day of the month next succeeding each calendar quarter."]
  -- CA:40053@RTC40053.1974911
  | .byCA_40053 =>
    ["Any amounts of the surcharge required to be paid or collected that are not billed in the ordinary course of the billings by an electric utility may be determined by the board against the utility or the consumer, or both, in accordance with the provisions of Article 3 (commencing with Section 40071) or 4 (commencing with Section 40081) of this chapter."]
  -- CA:60362@RTC60362.199491217
  | .byCA_60362 =>
    ["The board shall forthwith collect the tax, penalty, and interest due from the unlicensed person by seizure and sale of property in the manner prescribed for the collection of a delinquent monthly tax."]
  -- CA:7728@RTC7728.2000105312
  | .byCA_7728 =>
    ["The board shall file a copy of this jeopardy determination with the Controller who shall forthwith collect the tax, penalty, and interest due from the unlicensed supplier by seizure and sale of property in the manner prescribed for the collection of a delinquent monthly tax."]
  -- CA:8751@RTC8751.199555523
  | .byCA_8751 =>
    ["The excise tax imposed by this part is due and payable quarterly on or before the last day of the calendar month next succeeding each quarterly period in which a taxable use of fuel occurs."]
  -- US:4403
  | .byUS_4403 =>
    ["Each person liable for tax under this subchapter shall keep a daily record showing the gross amount of all wagers on which he is so liable, in addition to all other records required pursuant to section 6001(a)."]
  -- US:4904
  | .byUS_4904 =>
    ["Whenever more than one of the pursuits or occupations described in this subtitle are carried on in the same place by the same person at the same time, except as otherwise provided in this subtitle, the tax shall be paid for each according to the rates severally prescribed."]
  -- CA:60062@RTC60062.199491217
  | .byCA_60062 =>
    ["The terminal operator is jointly and severally liable for the tax imposed under Section 60051 if, in connection with the removal of diesel fuel that is not dyed or marked in accordance with the United States Environmental Protection Agency or Internal Revenue Service requirements, the terminal operator provides any person with any bill of lading, shipping paper, or similar document indicating that the diesel fuel is dyed or marked in accordance with the United States Environmental Protection Agency or Internal Revenue Service requirements."]
  -- CA:60103@RTC60103.199491217
  | .byCA_60103 =>
    ["The form of notice required under subdivisions (a) and (b) of Section 60102, shall be provided by the time of the removal or sale and shall appear on shipping papers, bills of lading, and invoices accompanying the sale or removal of the dyed diesel fuel."]
  -- CA:60112@RTC60112.199555578
  | .byCA_60112 =>
    ["“Qualified motor vehicle” means a motor vehicle used, designed, or maintained for transportation of persons or property that (a) has two axles and a gross vehicle weight or registered gross vehicle weight exceeding 26,000 pounds or 11,797 kilograms, (b) has three or more axles regardless of weight, or (c) is used in combination, when the weight of that combination exceeds 26,000 pounds or 11,797 kilograms gross vehicle weight. “Qualified motor vehicle” does not include recreational vehicles."]
  -- CA:60113@RTC60113.199491217
  | .byCA_60113 =>
    ["“Recreational vehicle” means motor vehicles such as motor homes, pickup trucks with attached campers, and buses when used exclusively for personal pleasure by an individual. In order to qualify as a recreational vehicle, the motor vehicle shall not be used in connection with any business endeavor."]
  -- CA:60653@RTC60653.200734257
  | .byCA_60653 =>
    ["The Controller shall make the transfers to the Highway Users Tax Account in the Transportation Tax Fund pursuant to Section 60652 at the same time as the transfers of moneys received under the Motor Vehicle Fuel Tax Law are made."]
  -- CA:8620@RTC8620.199555517
  | .byCA_8620 =>
    ["“Qualified motor vehicle” means a motor vehicle that is used, designed, or maintained for transportation of persons or property, and that has two axles and a gross vehicle weight or registered gross vehicle weight exceeding 26,000 pounds or 11,797 kilograms, has three or more axles regardless of weight, or is used in combination, when the weight of that combination exceeds 26,000 pounds or 11,797 kilograms gross vehicle weight. “Qualified motor vehicle” does not include a recreational vehicle."]
  -- CA:8621@RTC8621.199555518
  | .byCA_8621 =>
    ["“Recreational vehicle” means a vehicle such as a motor home, pickup truck with attached camper, and bus when used exclusively for personal pleasure by an individual. In order to qualify as a recreational vehicle, the vehicle shall not be used in connection with any business endeavor."]
  -- CA:9304@RTC9304.200734236
  | .byCA_9304 =>
    ["The Controller shall make the transfers at the same time as the transfers to the Highway Users Tax Account in the Transportation Tax Fund of moneys received under the Motor Vehicle Fuel Tax Law are made."]
  -- CA:24637@RTC24637.2000862180
  | .byCA_24637 =>
    ["For taxable years beginning on or after January 1, 1987, Section 444 of the Internal Revenue Code, relating to election of taxable year other than required taxable year, shall be applicable, except that Section 444(c)(1), relating to effect of election, shall not apply."]
  -- CA:24675@RTC24675.2000862185
  | .byCA_24675 =>
    ["If an amount representing compensatory damages is received or accrued by a taxpayer during a taxable year as the result of an award in a civil action for infringement of a patent issued by the United States, then the tax attributable to the inclusion of such amount in gross income for the taxable year shall not be greater than the aggregate of the increases in taxes which would have resulted if such amount had been included in gross income in equal installments for each month during which such infringement occurred."]
  -- CA:24725@RTC24725.1992129535
  | .byCA_24725 =>
    ["The provisions of Section 482 of the Internal Revenue Code, relating to allocation of income and deductions among taxpayers, shall be applicable, except as provided in Article 1.5 (commencing with Section 25110) of Chapter 17."]
  -- US:482
  | .byUS_482 =>
    ["In any case of two or more organizations, trades, or businesses (whether or not incorporated, whether or not organized in the United States, and whether or not affiliated) owned or controlled directly or indirectly by the same interests, the Secretary may distribute, apportion, or allocate gross income, deductions, credits, or allowances between or among such organizations, trades, or businesses, if he determines that such distribution, apportionment, or allocation is necessary in order to prevent evasion of taxes or clearly to reflect the income of any of such organizations, trades, or businesses. In the case of any transfer (or license) of intangible property (within the meaning of section 367(d)(4)), the income with respect to such transfer or license shall be commensurate with the income attributable to the intangible. For purposes of this section, the Secretary shall require the valuation of transfers of intangible property (including intangible property transferred with other property or services) on an aggregate basis or the valuation of such a transfer on the basis of the realistic alternatives to such a transfer, if the Secretary determines that such basis is the most reliable means of valuation of such transfers."]
  -- CA:19004@RTC19004.19933126
  | .byCA_19004 =>
    ["A taxpayer may elect to pay the tax prior to the date prescribed for its payment."]
  -- US:6165
  | .byUS_6165 =>
    ["In the event the Secretary grants any extension of time within which to pay any tax or any deficiency therein, the Secretary may require the taxpayer to furnish a bond in such amount (not exceeding double the amount with respect to which the extension is granted) conditioned upon the payment of the amount extended in accordance with the terms of such extension."]
  -- US:6657
  | .byUS_6657 =>
    ["If any instrument in payment, by any commercially acceptable means, of any amount receivable under this title is not duly paid, in addition to any other penalties provided by law, there shall be paid as a penalty by the person who tendered such instrument, upon notice and demand by the Secretary, in the same manner as tax, an amount equal to 2 percent of the amount of such instrument, except that if the amount of such instrument is less than $1,250, the penalty under this section shall be $25 or the amount of such instrument, whichever is the lesser. This section shall not apply if the person tendered such instrument in good faith and with reasonable cause to believe that it would be duly paid."]
  -- CA:23301.5@RTC23301.5.20232093
  | .byCA_23301_5 =>
    ["Except for the purposes of filing an application for exempt status or amending the articles of incorporation or organization as necessary either to perfect that application or to set forth a new name, the powers, rights, and privileges of a domestic taxpayer may be suspended, and the exercise of the powers, rights, and privileges of a foreign taxpayer in this state may be forfeited, if a taxpayer fails to file a tax return required by this part."]
  -- CA:23301.6@RTC23301.6.20232094
  | .byCA_23301_6 =>
    ["Sections 23301, 23301.5, and 23775 shall apply to a foreign taxpayer only if the taxpayer is qualified or registered to do business in California. A taxpayer that is required under Section 2105 or 17708.02 of the Corporations Code to qualify or register to do business shall not be deemed to have qualified or registered to do business for purposes of this article unless the taxpayer has in fact qualified or registered with the Secretary of State."]
  -- CA:23305.2@RTC23305.2.199760568
  | .byCA_23305_2 =>
    ["Notwithstanding Sections 23305 and 23305.1 that require a taxpayer to pay any liability to the Franchise Tax Board as a condition to revivor or relief from voidability, the Franchise Tax Board shall issue a certificate of revivor under Section 23305, or of relief from voidability under Section 23305.1, if the taxpayer provides the Franchise Tax Board with an assumption of liability, or a bond, deposit, or other security for taxpayer’s liability, that is acceptable to the Franchise Tax Board. The Franchise Tax Board shall notify the person filing the application for revivor or relief from voidability of the amount of the bond, deposit, or other security, or of the terms of an assumption of liability, that must be furnished as a condition of the revivor or the relief from voidability. Obtaining revivor or voidability relief by securing the debt pursuant to this section shall not constitute an admission of liability by the taxpayer, nor relieve the taxpayer or any individual or corporation from liability for any taxes, additions to tax, penalties, or interest imposed by this part. A taxpayer that provides an assumption of liability or a bond, deposit, or other security to obtain revivor or relief from voidability may, notwithstanding Section 23305 or 23305.1, file any returns required under those sections within a reasonable time after relief is granted by the Franchise Tax Board."]
  -- CA:23305@RTC23305.199110826
  | .byCA_23305 =>
    ["Any taxpayer which has suffered the suspension or forfeiture provided for in Section 23301 or 23301.5 may be relieved therefrom upon making application therefor in writing to the Franchise Tax Board and upon the filing of all tax returns required under this part, and the payment of the tax, additions to tax, penalties, interest, and any other amounts for nonpayment of which the suspension or forfeiture occurred, together with all other taxes, additions to tax, penalties, interest, and any other amounts due under this part, and upon the issuance by the Franchise Tax Board of a certificate of revivor. Application for the certificate on behalf of any taxpayer which has suffered suspension or forfeiture may be made by any stockholder or creditor, by a majority of the surviving trustees or directors thereof, by an officer, or by any other person who has interest in the relief from suspension or forfeiture."]
  -- CA:23305a@RTC23305a.202480122
  | .byCA_23305a =>
    ["Before the certificate of revivor is issued by the Franchise Tax Board, it shall obtain from the Secretary of State an endorsement upon the application of the fact that the name of the taxpayer then meets the requirements of subdivision (b) of Section 201 or subdivision (b) of Section 17701.08 of the Corporations Code in the case of a domestic taxpayer or of subdivision (b) of Section 2106 or Section 17708.05 of the Corporations Code in the case of a foreign taxpayer that has qualified to do business. The reference to amendment of the articles of incorporation to set forth a new name contained in Sections 23301, 23301.5, and 23775 includes in the case of a foreign taxpayer the filing of an amended statement and designation to set forth its new name or to set forth an assumed name under subdivision (b) of Section 2106 or Section 17708.05 of the Corporations Code. Upon the issuance of the certificate by the Franchise Tax Board the taxpayer therein named shall become reinstated but the reinstatement shall be without prejudice to any action, defense, or right which has accrued by reason of the original suspension or forfeiture, except that contracts which were voidable pursuant to Section 23304.1, but which have not been rescinded pursuant to Section 23304.5, may have that voidability cured in accordance with Section 23305.1. The certificate of revivor shall be prima facie evidence of the reinstatement and the certificate may be recorded in the office of the county recorder of any county of this state."]
  -- CA:23362@RTC23362.200086263
  | .byCA_23362 =>
    ["An affiliated group, subject to the provisions of this article, shall have the privilege of making a consolidated return for the taxable year in lieu of separate returns. The making of a consolidated return shall be upon the condition that all the corporations, which have been members of the affiliated group at any time during the taxable year for which the return is made, consent to all regulations under Section 23363 prescribed prior to the making of such return and the making of a consolidated return shall be considered as such consent. In the case of a corporation, which is a member of the affiliated group for a fractional part of the taxable year, the consolidated return shall include the income of such corporation for such part of the taxable year as it is a member of the affiliated group. In the case of a common parent company which is not itself a common carrier by railroad the consolidated return shall include on a consolidated-return basis only the income received from affiliates which are common carriers by railroad."]
  -- CA:23363@RTC23363.1951374
  | .byCA_23363 =>
    ["The Franchise Tax Board shall prescribe such regulations as it may deem necessary in order that the tax liability of any affiliated group of corporations making a consolidated return and of each corporation in the group, both during and after the period of affiliation, may be determined, computed, assessed, collected, and adjusted in such manner as to reflect the proper income."]
  -- CA:18037@RTC18037.200318517
  | .byCA_18037 =>
    ["An election made by a taxpayer pursuant to Section 1033(g)(3) of the Internal Revenue Code, relating to the election to treat outdoor advertising displays as real property, may not be denied because the taxpayer has, on his or her federal return, elected to expense the asset."]
  -- CA:24309@RTC24309.1955938
  | .byCA_24309 =>
    ["Gross income does not include income (other than rent) derived by a lessor of real property on the termination of a lease, representing the value of such property attributable to buildings erected or other improvements made by the lessee."]
  -- CA:24948@RTC24948.1961846
  | .byCA_24948 =>
    ["For purposes of this part, if property lying within an irrigation project is sold or otherwise disposed of in order to conform to the acreage limitation provisions of federal reclamation laws, such sale or disposition shall be treated as an involuntary conversion to which Sections 24943 to 24949, inclusive, apply."]
  -- CA:24949.3@RTC24949.3.200569175
  | .byCA_24949_3 =>
    ["For purposes of Sections 24943 through 24946, if, because of drought, flood, other weather-related conditions, or soil contamination or other environmental contamination, it is not feasible for the taxpayer to reinvest the proceeds from compulsorily or involuntarily converted livestock in property similar or related in use to the livestock so converted, other property (including real property in the case of soil contamination or other environmental contamination) used for farming purposes shall be treated as property similar or related in service or use to the livestock so converted."]
  -- CA:24949@RTC24949.1961846
  | .byCA_24949 =>
    ["For purposes of this part, if livestock are destroyed by or on account of disease, or are sold or exchanged because of disease, such destruction or such sale or exchange shall be treated as an involuntary conversion to which Sections 24943 to 24949, inclusive, apply."]
  -- CA:24961@RTC24961.1957544
  | .byCA_24961 =>
    ["In the case of the property acquired by a corporation, during a period of affiliation, from a corporation with which it was affiliated, the basis of such property, after such period of affiliation, shall be determined, in accordance with regulations prescribed by the Franchise Tax Board without regard to intercompany transactions in respect of which gain or loss was not recognized. The basis in case of property acquired by a corporation during any period, in the income year 1929 or any subsequent income year, in respect of which a consolidated return is made by such corporation under Article 9 of Chapter 2 or Section 141 of the Federal Revenue Act of 1928 or the Federal Revenue Act of 1932 or the Federal Revenue Act of 1934 or the Federal Revenue Act of 1936, or in the case of a corporation subject to the tax imposed by Chapter 3, the Federal Revenue Act of 1938, shall be determined in accordance with regulations prescribed under Article 9 of Chapter 2 or Section 141 of the Federal Revenue Act of 1928 or the Federal Revenue Act of 1932 or the Federal Revenue Act of 1936, or in the case of a corporation subject to the tax imposed by Chapter 3, the Federal Revenue Act of 1938. The basis in the case of property held by a corporation during any period, in the income year 1929 or any subsequent income year, in respect of which a consolidated return is made by such corporation under Article 9 of Chapter 2 or Section 141 of the Federal Revenue Act of 1928 or the Federal Revenue Act of 1932 or the Federal Revenue Act of 1934 or the Federal Revenue Act of 1936, or, in the case of a corporation subject to the tax imposed by Chapter 3, or the Federal Revenue Act of 1938, shall be adjusted in respect of any items relating to such period, in accordance with regulations prescribed under Article 9 of Chapter 2 or Section 141 of the Federal Revenue Act of 1928 or the Federal Revenue Act of 1932 or the Federal Revenue Act of 1934 or the Federal Revenue Act of 1936, or in the case of a corporation subject to the tax imposed by Chapter 3, or the Federal Revenue Act of 1938, applicable to such period."]
  -- CA:24990.7@RTC24990.7.2000862212
  | .byCA_24990_7 =>
    ["The provisions of Section 1248 of the Internal Revenue Code, relating to gain from certain sales or exchanges of stock in certain foreign corporations, shall not apply to transactions occurring after August 20, 1990, in taxable years beginning on or after January 1, 1990."]
  -- US:109
  | .byUS_109 =>
    ["Gross income does not include income (other than rent) derived by a lessor of real property on the termination of a lease, representing the value of such property attributable to buildings erected or other improvements made by the lessee."]
  -- CA:17278.5@RTC17278.5.199761136
  | .byCA_17278_5 =>
    ["The deduction allowed by Section 194 of the Internal Revenue Code, relating to amortization of reforestation expenditures, shall be available only with respect to qualified timber property located in this state."]
  -- CA:24351@RTC24351.2000862134
  | .byCA_24351 =>
    ["Where, under regulations prescribed by the Franchise Tax Board, the taxpayer and the Franchise Tax Board have, after the date of enactment of this section, entered into an agreement in writing specifically dealing with the useful life and rate of depreciation of any property, the rate so agreed upon shall be binding on both the taxpayer and the Franchise Tax Board in the absence of facts or circumstances not taken into consideration in the adoption of such agreement. The responsibility of establishing the existence of such facts and circumstances shall rest with the party initiating the modification. Any change in the agreed rate and useful life specified in the agreement shall not be effective for taxable years before the taxable year in which notice in writing by certified mail or registered mail is served by the party to the agreement initiating such change."]
  -- CA:24354@RTC24354.19591127
  | .byCA_24354 =>
    ["In the case of property held by one person for life with remainder to another person, the deduction shall be computed as if the life tenant were the absolute owner of the property and shall be allowed to the life tenant. In the case of property held in trust, the allowable deduction shall be apportioned between the income beneficiaries and the trustee in accordance with the pertinent provisions of the instrument creating the trust, or, in the absence of such provisions on the basis of the trust income allocable to each."]
  -- CA:25102@RTC25102.1959273
  | .byCA_25102 =>
    ["In the case of two or more persons, as defined in Section 19 of this code, owned or controlled directly or indirectly by the same interests, the Franchise Tax Board may permit or require the filing of a combined report and such other information as it deems necessary and is authorized to impose the tax due under this part as though the combined entire net income was that of one person, or to distribute, apportion, or allocate the gross income or deductions between or among such persons, if it determines that such consolidation, distribution, apportionment, or allocation is necessary in order to reflect the proper income of any such persons."]
  -- CA:25103@RTC25103.1955938
  | .byCA_25103 =>
    ["In the case of a corporation doing business within the meaning of this part, whether under agreement or otherwise, in such manner as either directly or indirectly to benefit the members or stockholders of the corporation, or any of them, or any person or persons, directly or indirectly interested in such business, by rendering services of any nature whatsoever, or acquiring or disposing of its products or the goods or commodities in which it deals, at less than a fair price therefore, the Franchise Tax Board, in order to prevent evasion of taxes or clearly to reflect the income of such corporation, may require a report of such facts as it deems necessary, and may determine the amount which shall be deemed to be the entire net income allocable to this State of the business of such corporation for the calendar or fiscal year, and compute the tax upon such net income. In determining the entire net income the Franchise Tax Board shall have regard to the fair profits which, but for any agreement, arrangement, or understanding, might be or could have been obtained from dealing in such products, goods or commodities."]
  -- CA:25104@RTC25104.1955938
  | .byCA_25104 =>
    ["In the case of a corporation liable to report under this part owning or controlling, either directly or indirectly, another corporation, or other corporations, and in the case of a corporation liable to report under this part and owned or controlled, either directly or indirectly, by another corporation, the Franchise Tax Board may require a consolidated report showing the combined net income or such other facts as it deems necessary. The Franchise Tax Board is authorized and empowered, in such manner as it may determine, to assess the tax against either of the corporations whose net income is involved in the report upon the basis of the combined entire net income and such other information as it may possess, or it may adjust the tax in such other manner as it shall determine to be equitable if it determines it to be necessary in order to prevent evasion of taxes or to clearly reflect the net income earned by said corporation or corporations from business done in this State."]
  -- CA:25116@RTC25116.200363311
  | .byCA_25116 =>
    ["Notwithstanding paragraph (1) of subdivision (a) of Section 23051.5, when provisions of this article refer to provisions of the Internal Revenue Code that do not otherwise apply for purposes of Part 10.2 (commencing with Section 18401) or this part, the term “Internal Revenue Code” means Title 26 of the United States Code, including all amendments thereto, as in effect for federal purposes for the taxable period, except as otherwise specifically provided in this article."]
  -- CA:25126@RTC25126.19662
  | .byCA_25126 =>
    ["Interest and dividends are allocable to this state if the taxpayer’s commercial domicile is in this state."]
  -- CA:25129@RTC25129.2000862222
  | .byCA_25129 =>
    ["The property factor is a fraction, the numerator of which is the average value of the taxpayer’s real and tangible personal property owned or rented and used in this state during the taxable year and the denominator of which is the average value of all the taxpayer’s real and tangible personal property owned or rented and used during the taxable year."]
  -- CA:25130@RTC25130.19662
  | .byCA_25130 =>
    ["Property owned by the taxpayer is valued at its original cost. Property rented by the taxpayer is valued at eight times the net annual rental rate. Net annual rental rate is the annual rental rate paid by the taxpayer less any annual rental rate received by the taxpayer from subrentals."]
  -- CA:25131@RTC25131.2000862223
  | .byCA_25131 =>
    ["The average value of property shall be determined by averaging the values at the beginning and ending of the taxable year but the Franchise Tax Board may require the averaging of monthly values during the taxable year if reasonably required to reflect properly the average value of the taxpayer’s property."]
  -- CA:17510@RTC17510.200318513
  | .byCA_17510 =>
    ["Section 7701(j) of the Internal Revenue Code, relating to Federal Thrift Savings Funds, applies, except as otherwise provided."]
  -- CA:218.5@RTC218.5.1973208
  | .byCA_218_5 =>
    ["In order to assure the accuracy of the state’s reimbursements for the homeowners’ property tax exemption and to prevent duplications of the exemptions within the state and improper overlapping with other benefits provided by law, county assessors shall supply information from homeowners’ property tax exemption claims and county records as is specified by written request of the board, and with the concurrence of the Controller, necessary to fully identify all homeowners’ property tax exemption claims allowed by the assessors. The board may specify that the information include all or a part of the names and social security numbers of claimants and spouses and the identity and location of the dwelling to which the exemption applies. The information may be required in the form of data processing media or other media and in such format as is compatible with the recordkeeping processes of the counties and the auditing procedures of the state."]
  -- CA:17631@RTC17631.198348839
  | .byCA_17631 =>
    ["An organization described in Section 401(a) of the Internal Revenue Code shall be exempt from taxation under this part unless such exemption is denied under Sections 17635 to 17639, inclusive."]
  -- CA:17632@RTC17632.1961847
  | .byCA_17632 =>
    ["An organization exempt from taxation under Section 17631 shall be subject to tax to the extent provided in Article 2 (commencing at Section 17651) of this chapter (relating to tax on unrelated income), but, notwithstanding Article 2, shall be considered an organization exempt from income taxes for the purpose of any law which refers to organizations exempt from income taxes."]
  -- CA:17636@RTC17636.198348841
  | .byCA_17636 =>
    ["Sections 17635 to 17639, inclusive, apply to any organization described in Section 401(a) of the Internal Revenue Code."]
  -- CA:17638@RTC17638.198348843
  | .byCA_17638 =>
    ["Any organization described in Section 401(a) of the Internal Revenue Code or a trust which is denied exemption under Section 17631 by reason of Section 17635, with respect to any taxable year following the taxable year in which notice of denial of exemption was received, may, under regulations prescribed by the Franchise Tax Board, file claim for exemption, and if the Franchise Tax Board, pursuant to such regulations, is satisfied that such organization will not knowingly again engage in a prohibited transaction, such organization shall be exempt with respect to taxable years after the year in which such claim is filed."]
  -- CA:23701b@RTC23701b.20002522
  | .byCA_23701b =>
    ["A fraternal order described in Section 501(c)(8) of the Internal Revenue Code."]
  -- CA:23701c@RTC23701c.20002524
  | .byCA_23701c =>
    ["A cemetery company described in Section 501(c)(13) of the Internal Revenue Code."]
  -- CA:23701e@RTC23701e.20002526
  | .byCA_23701e =>
    ["A business league, chamber of commerce, real estate board, or a board of trade described in Section 501(c)(6) of the Internal Revenue Code, except that the phrase “or professional football leagues (whether or not administering a pension fund for football players)” shall not apply."]
  -- CA:23701g@RTC23701g.200025210
  | .byCA_23701g =>
    ["A social organization described in Section 501(c)(7) of the Internal Revenue Code."]
  -- CA:23701i@RTC23701i.201535929
  | .byCA_23701i =>
    ["A voluntary employees’ beneficiary association described in Section 501(c)(9) of the Internal Revenue Code."]
  -- CA:23701j@RTC23701j.200025214
  | .byCA_23701j =>
    ["A teacher’s retirement fund association described in Section 501(c)(11) of the Internal Revenue Code."]
  -- CA:23701k@RTC23701k.1951343
  | .byCA_23701k =>
    ["Religious or apostolic corporations, if such corporations have a common treasury or community treasury even if such corporations engaged in business for the common benefit of the members, but only if the members thereof include (at the time of filing their returns) in their gross income their entire pro rata shares, whether distributed or not, of the net income of the corporation for such year. Any amount so included in the gross income of a member shall be treated as a dividend received."]
  -- CA:23701p@RTC23701p.19671709
  | .byCA_23701p =>
    ["A trust or plan which meets the requirements of Public Law 87-792, 76 U.S. Stats. 809, approved October 10, 1962 (the Self-Employed Individuals Tax Retirement Bill of 1962), but only if such trust or plan is not exempt from taxation under Section 17631."]
  -- CA:23701w@RTC23701w.200569154
  | .byCA_23701w =>
    ["A veteran’s organization, as defined by Section 501(c)(19) of the Internal Revenue Code."]
  -- CA:23701z@RTC23701z.199695441.1
  | .byCA_23701z =>
    ["An organization established pursuant to Section 5005.1 of the Corporations Code by three or more corporations as an arrangement for the pooling of self-insured claims or losses of those corporations."]
  -- CA:23736.2@RTC23736.2.1961857
  | .byCA_23736_2 =>
    ["An organization described in Section 23701d which is subject to the provisions of this article, except those specified in Sections 23736, shall not be exempt from taxation under Article 1 of this chapter if it has engaged in a prohibited transaction after January 1, 1951; and an organization described in Section 23701n which is subject to the provisions of this article shall not be exempt from taxation under Article 1 of this chapter if it has engaged in a prohibited transaction after December 31, 1960."]
end TaxLaw.SingleDecisionsSpecificCollectionLaw
