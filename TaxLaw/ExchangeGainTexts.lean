import TaxLaw.HousingAmounts
namespace TaxLaw.ExchangeGainLaw
open Lean
-- Compare complete normalized bodies. Only the listed questions have semantics here.
inductive Code where
  | land
  | companyLand
  | personalLimit
  | corpLimit
  | annualStatus
  | companyReport
  | portion
  | total
  | taxable
  | limited
  | fraction
  | ftb
  | credit
  | support
  | pensions
  | liability
  | treasury
  | issuer
  | policy
  | noCare
  | corpPolicy
  | corpCare
  | shares
  | sameShares
  | bills
  | retaken
  | retained
  | legacy
  | executor
  | divorce
  | employees
  | stateEmployee
  | coPlan
  | noFarm
  | before
  | act
  | bank
  | value
  | corpValue
  | fannie
  | firstOwner
  | controlled
  | group
  | earlierStock
  | changes
  | fees
  | advertising
  | home
  | homeCorp
  deriving DecidableEq,Repr,ToJson,FromJson
def Code.words : Code → List String
  -- US:1031
  | .land =>
    ["No gain or loss shall be recognized on the exchange of real property held for productive use in a trade or business or for investment if such real property is exchanged solely for real property of like kind which is to be held either for productive use in a trade or business or for investment.",
     "This subsection shall not apply to any exchange of real property held primarily for sale.",
     "For purposes of this subsection, any property received by the taxpayer shall be treated as property which is not like-kind property if—",
     "such property is not identified as property to be received in the exchange on or before the day which is 45 days after the date on which the taxpayer transfers the property relinquished in the exchange, or",
     "such property is received after the earlier of—",
     "the day which is 180 days after the date on which the taxpayer transfers the property relinquished in the exchange, or",
     "the due date (determined with regard to extension) for the transferor’s return of the tax imposed by this chapter for the taxable year in which the transfer of the relinquished property occurs.",
     "If an exchange would be within the provisions of subsection (a), of section 1035(a), of section 1036(a), or of section 1037(a), if it were not for the fact that the property received in exchange consists not only of property permitted by such provisions to be received without the recognition of gain, but also of other property or money, then the gain, if any, to the recipient shall be recognized, but in an amount not in excess of the sum of such money and the fair market value of such other property.",
     "If an exchange would be within the provisions of subsection (a), of section 1035(a), of section 1036(a), or of section 1037(a), if it were not for the fact that the property received in exchange consists not only of property permitted by such provisions to be received without the recognition of gain or loss, but also of other property or money, then no loss from the exchange shall be recognized.",
     "If property was acquired on an exchange described in this section, section 1035(a), section 1036(a), or section 1037(a), then the basis shall be the same as that of the property exchanged, decreased in the amount of any money received by the taxpayer and increased in the amount of gain or decreased in the amount of loss to the taxpayer that was recognized on such exchange. If the property so acquired consisted in part of the type of property permitted by this section, section 1035(a), section 1036(a), or section 1037(a), to be received without the recognition of gain or loss, and in part of other property, the basis provided in this subsection shall be allocated between the properties (other than money) received, and for the purpose of the allocation there shall be assigned to such other property an amount equivalent to its fair market value at the date of the exchange. For purposes of this section, section 1035(a), and section 1036(a), where as part of the consideration to the taxpayer another party to the exchange assumed (as determined under section 357(d)) a liability of the taxpayer, such assumption shall be considered as money received by the taxpayer on the exchange.",
     "For purposes of this section, an interest in a partnership which has in effect a valid election under section 761(a) to be excluded from the application of all of subchapter K shall be treated as an interest in each of the assets of such partnership and not as an interest in a partnership.",
     "If—",
     "a taxpayer exchanges property with a related person,",
     "there is nonrecognition of gain or loss to the taxpayer under this section with respect to the exchange of such property (determined without regard to this subsection), and",
     "before the date 2 years after the date of the last transfer which was part of such exchange—",
     "the related person disposes of such property, or",
     "the taxpayer disposes of the property received in the exchange from the related person which was of like kind to the property transferred by the taxpayer,",
     "there shall be no nonrecognition of gain or loss under this section to the taxpayer with respect to such exchange; except that any gain or loss recognized by the taxpayer by reason of this subsection shall be taken into account as of the date on which the disposition referred to in subparagraph (C) occurs.",
     "For purposes of paragraph (1)(C), there shall not be taken into account any disposition—",
     "after the earlier of the death of the taxpayer or the death of the related person,",
     "in a compulsory or involuntary conversion (within the meaning of section 1033) if the exchange occurred before the threat or imminence of such conversion, or",
     "with respect to which it is established to the satisfaction of the Secretary that neither the exchange nor such disposition had as one of its principal purposes the avoidance of Federal income tax.",
     "For purposes of this subsection, the term “related person” means any person bearing a relationship to the taxpayer described in section 267(b) or 707(b)(1).",
     "This section shall not apply to any exchange which is part of a transaction (or series of transactions) structured to avoid the purposes of this subsection.",
     "If paragraph (2) applies to any property for any period, the running of the period set forth in subsection (f)(1)(C) with respect to such property shall be suspended during such period.",
     "This paragraph shall apply to any property for any period during which the holder’s risk of loss with respect to the property is substantially diminished by—",
     "the holding of a put with respect to such property,",
     "the holding by another person of a right to acquire such property, or",
     "a short sale or any other transaction.",
     "Real property located in the United States and real property located outside the United States are not property of a like kind."]
  -- CA:24941@RTC24941.199387781
  | .companyLand =>
    ["Section 1031 of the Internal Revenue Code, relating to exchange of property held for productive use or investment, shall apply, except as otherwise provided."]
  -- CA:18031.5@RTC18031.5.202523158
  | .personalLimit =>
    ["(a) The amendments made by Section 13303(a) and (b) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) to Section 1031 of the Internal Revenue Code, relating to exchange of real property held for productive use or investment, shall apply, except as otherwise provided in this section.",
     "(b) (1) (A) In the case of a taxpayer who is a head of household, a surviving spouse, or spouses filing a joint return, this section shall only apply to those taxpayers with adjusted gross income, as defined in Section 17072, of five hundred thousand dollars ($500,000) or more for the taxable year in which the exchange begins.",
     "(B) In the case of a taxpayer filing an individual return, this section shall only apply to those taxpayers with adjusted gross income, as defined in Section 17072, of two hundred fifty thousand dollars ($250,000) or more for the taxable year in which the exchange begins.",
     "(2) This subdivision shall not apply for taxable years beginning on or after January 1, 2025.",
     "(c) (1) This section shall apply to exchanges completed after January 10, 2019.",
     "(2) This section shall not apply to an exchange where the property to be disposed of by the taxpayer in the exchange is disposed of by that taxpayer on or before January 10, 2019, or where the property to be received by the taxpayer in the exchange is received by that taxpayer on or before January 10, 2019."]
  -- CA:24941.5@RTC24941.5.20193935
  | .corpLimit =>
    ["(a) The amendments made by Section 13303(a) and (b) of the Tax Cuts and Jobs Act (Public Law 115-97) to Section 1031 of the Internal Revenue Code, relating to Exchange of real property held for productive use or investment, shall apply, subject to subdivision (b).",
     "(b) (1) This section shall apply to exchanges completed after January 10, 2019.",
     "(2) This section shall not apply to an exchange where the property to be disposed of by the taxpayer in the exchange is disposed of by that taxpayer on or before January 10, 2019, or where the property to be received by the taxpayer in the exchange is received by that taxpayer on or before January 10, 2019."]
  -- CA:18032@RTC18032.2013264
  | .annualStatus =>
    ["(a) If gain or loss from the exchange of property in this state of a taxpayer is not recognized under this part because of Section 1031 of the Internal Revenue Code, relating to exchange of property held for productive use or investment, for a taxable year and the property acquired in that exchange is located outside of this state, the taxpayer shall file an information return with the Franchise Tax Board for the taxable year of the exchange and for each subsequent taxable year in which the gain or loss from that exchange has not been recognized, in the form and manner prescribed by the Franchise Tax Board.",
     "(b) If a taxpayer fails to file an information return required pursuant to subdivision (a), and fails to file a return required under Part 10.2 (commencing with Section 18401), the Franchise Tax Board may make an estimate of the net income, from any available information, including the amount of gain described in subdivision (a), and may propose to assess the amount of tax, interest, and penalties due in the same manner as Section 19087.",
     "(c) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any standard, criterion, procedure, determination, rule, notice, or guideline established or issued by the Franchise Tax Board pursuant to this section.",
     "(d) This section shall apply to exchanges of property that occur in taxable years beginning on or after January 1, 2014."]
  -- CA:24953@RTC24953.2013265
  | .companyReport =>
    ["(a) If gain or loss from the exchange of property in this state of a taxpayer is not recognized under this part because of Section 1031 of the Internal Revenue Code, relating to exchange of property held for productive use or investment, for a taxable year and the property acquired in that exchange is located outside of this state, the taxpayer shall file an information return with the Franchise Tax Board for the taxable year of the exchange and for each subsequent taxable year in which the gain or loss from that exchange has not been recognized, in the form and manner prescribed by the Franchise Tax Board.",
     "(b) If a taxpayer fails to file an information return required pursuant to subdivision (a), and fails to file a return required under Part 10.2 (commencing with Section 18401), the Franchise Tax Board may make an estimate of the net income, from any available information, including the amount of gain described in subdivision (a), and may propose to assess the amount of tax, interest, and penalties due in the same manner as Section 19087.",
     "(c) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any standard, criterion, procedure, determination, rule, notice, or guideline established or issued by the Franchise Tax Board pursuant to this section.",
     "(d) This section shall apply to exchanges of property that occur in taxable years beginning on or after January 1, 2014."]
  -- CA:17301.3@RTC17301.3.2004133
  | .portion =>
    ["For purposes of this part, in the case of a nonresident or part-year resident, the term “California adjusted gross income” includes each of the following:",
     "(a) For any part of the taxable year during which the taxpayer was a resident of this state (as defined by Section 17014), all items of adjusted gross income, regardless of source.",
     "(b) For any part of the taxable year during which the taxpayer was not a resident of this state, adjusted gross income derived from sources within this state, determined in accordance with Article 9 (commencing with Section 17301) of Chapter 3 and Chapter 11 (commencing with Section 17951)."]
  -- CA:17301.4@RTC17301.4.20019207
  | .total =>
    ["For purposes of this part, in the case of a nonresident or part-year resident, the term “total adjusted gross income” means adjusted gross income for the entire year determined under Section 17072 regardless of source, taking into account paragraph (2) of subdivision (h) of Section 17024.5 and Section 17203."]
  -- CA:17301.5@RTC17301.5.20019208
  | .taxable =>
    ["For purposes of this part, in the case of a nonresident or part-year resident, the term “total taxable income” means taxable income for the entire year determined under Section 17073 regardless of source."]
  -- CA:17306@RTC17306.200192012
  | .limited =>
    ["In the case of a nonresident or part-year resident, in computing “taxable income of a nonresident or part-year resident” under paragraph (1) of subdivision (i) of Section 17041, references to “adjusted gross income” for purposes of computing limitations based upon adjusted gross income, shall mean “California adjusted gross income” (as defined in Section 17301.3) for the same taxable year without regard to the limitation used pursuant to paragraph (2) of subdivision (h) of Section 17024.5 in computing “total adjusted gross income” (as defined in Section 17301.4) for that taxable year."]
  -- CA:17304@RTC17304.200192011
  | .fraction =>
    ["In the case of a nonresident or part-year resident, itemized deductions allowed as a deduction for the taxable year under Section 63 of the Internal Revenue Code, as modified by Section 17073, or the standard deduction (as provided in Section 17073.5), shall be allowed in computing “taxable income of a nonresident or part-year resident” in the ratio (not to exceed 1.00) that California adjusted gross income (as defined in Section 17301.3) bears to total adjusted gross income (as defined in Section 17301.4)."]
  -- CA:17301@RTC17301.20019205
  | .ftb =>
    ["For purposes of this part, in the case of a nonresident or part-year resident, the proper apportionment and allocation of the deductions in computing “taxable income of a nonresident or part-year resident” computed under paragraph (1) of subdivision (i) of Section 17041 with respect to sources of income within and without the state shall be determined under rules and regulations prescribed by the Franchise Tax Board."]
  -- CA:17055@RTC17055.20251711
  | .credit =>
    ["(a) An individual who is a nonresident or a part-year resident shall be allowed all credits provided under this part against the “net tax,” as defined by Section 17039, except those described in subdivision (b) and in Section 17053.5, relating to the renter’s credit, and Section 18002, relating to taxes paid to another state, in the same proportion as the ratio that “taxable income of a nonresident or part-year resident” computed under paragraph (1) of subdivision (i) of Section 17041 bears to “total taxable income,” as defined in Section 17301.5.",
     "(b) Credits allowed under this part that are conditional upon a transaction occurring wholly within California and the credit allowed under Section 17052.10 or 17052.11 shall be allowed in their entirety."]
  -- CA:17302@RTC17302.202623623
  | .support =>
    ["(a) In the case of a nonresident or part-year resident, the deduction provided by Section 215 of the Internal Revenue Code, relating to alimony, etc., payments, as it read on January 1, 2015, shall be allowed in computing “taxable income of a nonresident or part-year resident” in the same ratio (not to exceed 1.00) that California adjusted gross income (as defined in Section 17301.3), computed without regard to the alimony deduction, bears to total adjusted gross income (as defined in Section 17301.4), computed without regard to the alimony deduction.",
     "(b) Subdivision (a) shall not apply for any divorce or separation instrument executed after December 31, 2025, or for any divorce or separation instrument executed on or before December 31, 2025, and modified after that date, if the modification expressly provides that the amendments made by this subdivision apply to such modification."]
  -- CA:17307@RTC17307.200192013
  | .pensions =>
    ["In the case of a nonresident or part-year resident, in computing “taxable income of a nonresident or part-year resident” under paragraph (1) of subdivision (i) of Section 17041, for purposes of computing limitations on the deductions described in this section, any reference to “compensation” or “earned income” shall be a reference to the amount of “compensation” or “earned income” required to be included in computing “California adjusted gross income” (as defined in Section 17301.3) for the same taxable year without regard to the limitation used pursuant to Section 17203 in computing “total adjusted gross income” (as defined in Section 17301.4) for that taxable year.",
     "(a) The deduction allowed by Section 219 of the Internal Revenue Code.",
     "(b) The deductions allowed by Sections 162(1) and 404 of the Internal Revenue Code in the case of an individual who is an employee within the meaning of Section 401(c)(1) of the Internal Revenue Code."]
  -- US:357
  | .liability =>
    ["Except as provided in subsections (b) and (c), if—",
     "the taxpayer receives property which would be permitted to be received under section 351 or 361 without the recognition of gain if it were the sole consideration, and",
     "as part of the consideration, another party to the exchange assumes a liability of the taxpayer,",
     "then such assumption shall not be treated as money or other property, and shall not prevent the exchange from being within the provisions of section 351 or 361, as the case may be.",
     "If, taking into consideration the nature of the liability and the circumstances in the light of which the arrangement for the assumption was made, it appears that the principal purpose of the taxpayer with respect to the assumption described in subsection (a)—",
     "was a purpose to avoid Federal income tax on the exchange, or",
     "if not such purpose, was not a bona fide business purpose,",
     "then such assumption (in the total amount of the liability assumed pursuant to such exchange) shall, for purposes of section 351 or 361 (as the case may be), be considered as money received by the taxpayer on the exchange.",
     "In any suit or proceeding where the burden is on the taxpayer to prove such assumption is not to be treated as money received by the taxpayer, such burden shall not be considered as sustained unless the taxpayer sustains such burden by the clear preponderance of the evidence.",
     "In the case of an exchange—",
     "to which section 351 applies, or",
     "to which section 361 applies by reason of a plan of reorganization within the meaning of section 368(a)(1)(D) with respect to which stock or securities of the corporation to which the assets are transferred are distributed in a transaction which qualifies under section 355,",
     "if the sum of the amount of the liabilities assumed exceeds the total of the adjusted basis of the property transferred pursuant to such exchange, then such excess shall be considered as a gain from the sale or exchange of a capital asset or of property which is not a capital asset, as the case may be.",
     "Paragraph (1) shall not apply to any exchange—",
     "to which subsection (b)(1) of this section applies, or",
     "which is pursuant to a plan of reorganization within the meaning of section 368(a)(1)(G) where no former shareholder of the transferor corporation receives any consideration for his stock.",
     "If a taxpayer transfers, in an exchange to which section 351 applies, a liability the payment of which either—",
     "would give rise to a deduction, or",
     "would be described in section 736(a),",
     "then, for purposes of paragraph (1), the amount of such liability shall be excluded in determining the amount of liabilities assumed.",
     "Subparagraph (A) shall not apply to any liability to the extent that the incurrence of the liability resulted in the creation of, or an increase in, the basis of any property.",
     "For purposes of this section, section 358(d), section 358(h), section 361(b)(3), section 362(d), section 368(a)(1)(C), and section 368(a)(2)(B), except as provided in regulations—",
     "a recourse liability (or portion thereof) shall be treated as having been assumed if, as determined on the basis of all facts and circumstances, the transferee has agreed to, and is expected to, satisfy such liability (or portion), whether or not the transferor has been relieved of such liability; and",
     "except to the extent provided in paragraph (2), a nonrecourse liability shall be treated as having been assumed by the transferee of any asset subject to such liability.",
     "The amount of the nonrecourse liability treated as described in paragraph (1)(B) shall be reduced by the lesser of—",
     "the amount of such liability which an owner of other assets not transferred to the transferee and also subject to such liability has agreed with the transferee to, and is expected to, satisfy; or",
     "the fair market value of such other assets (determined without regard to section 7701(g)).",
     "The Secretary shall prescribe such regulations as may be necessary to carry out the purposes of this subsection and section 362(d). The Secretary may also prescribe regulations which provide that the manner in which a liability is treated as assumed under this subsection is applied, where appropriate, elsewhere in this title."]
  -- US:1032
  | .treasury =>
    ["No gain or loss shall be recognized to a corporation on the receipt of money or other property in exchange for stock (including treasury stock) of such corporation. No gain or loss shall be recognized by a corporation with respect to any lapse or acquisition of an option, or with respect to a securities futures contract (as defined in section 1234B), to buy or sell its stock (including treasury stock).",
     "For basis of property acquired by a corporation in certain exchanges for its stock, see section 362."]
  -- CA:24942@RTC24942.20023558
  | .issuer =>
    ["(a) No gain or loss shall be recognized to a corporation on the receipt of money or other property in exchange for stock (including treasury stock) of that corporation. No gain or loss shall be recognized by a corporation with respect to any lapse or acquisition of an option, or with respect to a securities futures contract (as defined in Section 1234B of the Internal Revenue Code, to buy or sell its stock (including treasury stock).",
     "(b) For basis of property acquired by a corporation in certain exchanges for its stock, see Sections 24552 to 24554, inclusive."]
  -- US:1035
  | .policy =>
    ["No gain or loss shall be recognized on the exchange of—",
     "a contract of life insurance for another contract of life insurance or for an endowment or annuity contract or for a qualified long-term care insurance contract;",
     "a contract of endowment insurance (A) for another contract of endowment insurance which provides for regular payments beginning at a date not later than the date payments would have begun under the contract exchanged, or (B) for an annuity contract, or (C) for a qualified long-term care insurance contract;",
     "an annuity contract for an annuity contract or for a qualified long-term care insurance contract; or",
     "a qualified long-term care insurance contract for a qualified long-term care insurance contract.",
     "For the purpose of this section—",
     "A contract of endowment insurance is a contract with an insurance company which depends in part on the life expectancy of the insured, but which may be payable in full in a single payment during his life.",
     "An annuity contract is a contract to which paragraph (1) applies but which may be payable during the life of the annuitant only in installments. For purposes of the preceding sentence, a contract shall not fail to be treated as an annuity contract solely because a qualified long-term care insurance contract is a part of or a rider on such contract.",
     "A contract of life insurance is a contract to which paragraph (1) applies but which is not ordinarily payable in full during the life of the insured. For purposes of the preceding sentence, a contract shall not fail to be treated as a life insurance contract solely because a qualified long-term care insurance contract is a part of or a rider on such contract.",
     "To the extent provided in regulations, subsection (a) shall not apply to any exchange having the effect of transferring property to any person other than a United States person.",
     "For rules relating to recognition of gain or loss where an exchange is not solely in kind, see subsections (b) and (c) of section 1031.",
     "For rules relating to the basis of property acquired in an exchange described in subsection (a), see subsection (d) of section 1031."]
  -- CA:18037.5@RTC18037.5.20101437
  | .noCare =>
    ["The amendments made by Section 844 of the Pension Protection Act of 2006 (Public Law 109-280) to Section 1035 of the Internal Revenue Code, shall not apply."]
  -- CA:24950@RTC24950.199387782
  | .corpPolicy =>
    ["Section 1035 of the Internal Revenue Code, relating to certain exchanges of insurance policies, shall apply, except as otherwise provided."]
  -- CA:24950.5@RTC24950.5.20101479
  | .corpCare =>
    ["The amendments made by Section 844 of the Pension Protection Act of 2006 (Public Law 109-280) to Section 1035 of the Internal Revenue Code shall not apply."]
  -- US:1036
  | .shares =>
    ["No gain or loss shall be recognized if common stock in a corporation is exchanged solely for common stock in the same corporation, or if preferred stock in a corporation is exchanged solely for preferred stock in the same corporation.",
     "For purposes of this section, nonqualified preferred stock (as defined in section 351(g)(2)) shall be treated as property other than stock.",
     "For rules relating to recognition of gain or loss where an exchange is not solely in kind, see subsections (b) and (c) of section 1031.",
     "For rules relating to the basis of property acquired in an exchange described in subsection (a), see subsection (d) of section 1031."]
  -- CA:24951@RTC24951.199387783
  | .sameShares =>
    ["Section 1036 of the Internal Revenue Code, relating to stock for stock of same corporation, shall apply, except as otherwise provided."]
  -- US:1037
  | .bills =>
    ["When so provided by regulations promulgated by the Secretary in connection with the issue of obligations of the United States, no gain or loss shall be recognized on the surrender to the United States of obligations of the United States issued under chapter 31 of title 31 in exchange solely for other obligations issued under such chapter.",
     "In any case in which gain has been realized but not recognized because of the provisions of subsection (a) (or so much of section 1031(b) as relates to subsection (a) of this section), to the extent such gain is later recognized by reason of a disposition or redemption of an obligation received in an exchange subject to such provisions, the first sentence of section 1271(c)(2) 1 1 See References in Text note below. shall apply to such gain as though the obligation disposed of or redeemed were the obligation surrendered to the Government in the exchange rather than the obligation actually disposed of or redeemed. For purposes of this paragraph and subpart A of part V of subchapter P, if the obligation surrendered in the exchange is a nontransferable obligation described in subsection (a) or (c) of section 454—",
     "the aggregate amount considered, with respect to the obligation surrendered, as ordinary income shall not exceed the difference between the issue price and the stated redemption price which applies at the time of the exchange, and",
     "the issue price of the obligation received in the exchange shall be considered to be the stated redemption price of the obligation surrendered in the exchange, increased by the amount of other consideration (if any) paid to the United States as a part of the exchange.",
     "In any case in which subsection (a) (or so much of section 1031(b) or (c) as relates to subsection (a) of this section) has applied to the exchange of a transferable obligation which was issued at not less than par for another transferable obligation, the issue price of the obligation received from the Government in the exchange shall be considered for purposes of applying subpart A of part V of subchapter P to be the same as the issue price of the obligation surrendered to the Government in the exchange, increased by the amount of other consideration (if any) paid to the United States as a part of the exchange.",
     "For rules relating to the recognition of gain or loss in a case where subsection (a) would apply except for the fact that the exchange was not made solely for other obligations of the United States, see subsections (b) and (c) of section 1031.",
     "For rules relating to the basis of obligations of the United States acquired in an exchange for other obligations described in subsection (a), see subsection (d) of section 1031."]
  -- US:1038
  | .retaken =>
    ["If—",
     "a sale of real property gives rise to indebtedness to the seller which is secured by the real property sold, and",
     "the seller of such property reacquires such property in partial or full satisfaction of such indebtedness,",
     "then, except as provided in subsections (b) and (d), no gain or loss shall result to the seller from such reacquisition, and no debt shall become worthless or partially worthless as a result of such reacquisition.",
     "In the case of a reacquisition of real property to which subsection (a) applies, gain shall result from such reacquisition to the extent that—",
     "the amount of money and the fair market value of other property (other than obligations of the purchaser) received, prior to such reacquisition, with respect to the sale of such property, exceeds",
     "the amount of the gain on the sale of such property returned as income for periods prior to such reacquisition.",
     "The amount of gain determined under paragraph (1) resulting from a reacquisition during any taxable year beginning after the date of the enactment of this section shall not exceed the amount by which the price at which the real property was sold exceeded its adjusted basis, reduced by the sum of—",
     "the amount of the gain on the sale of such property returned as income for periods prior to the reacquisition of such property, and",
     "the amount of money and the fair market value of other property (other than obligations of the purchaser received with respect to the sale of such property) paid or transferred by the seller in connection with the reacquisition of such property.",
     "For purposes of this paragraph, the price at which real property is sold is the gross sales price reduced by the selling commissions, legal fees, and other expenses incident to the sale of such property which are properly taken into account in determining gain or loss on such sale.",
     "Except as provided in this section, the gain determined under this subsection resulting from a reacquisition to which subsection (a) applies shall be recognized, notwithstanding any other provision of this subtitle.",
     "If subsection (a) applies to the reacquisition of any real property, the basis of such property upon such reacquisition shall be the adjusted basis of the indebtedness to the seller secured by such property (determined as of the date of reacquisition), increased by the sum of—",
     "the amount of the gain determined under subsection (b) resulting from such reacquisition, and",
     "the amount described in subsection (b)(2)(B).",
     "If any indebtedness to the seller secured by such property is not discharged upon the reacquisition of such property, the basis of such indebtedness shall be zero.",
     "If, prior to a reacquisition of real property to which subsection (a) applies, the seller has treated indebtedness secured by such property as having become worthless or partially worthless—",
     "such seller shall be considered as receiving, upon the reacquisition of such property, an amount equal to the amount of such indebtedness treated by him as having become worthless, and",
     "the adjusted basis of such indebtedness shall be increased (as of the date of reacquisition) by an amount equal to the amount so considered as received by such seller.",
     "If—",
     "subsection (a) applies to a reacquisition of real property with respect to the sale of which gain was not recognized under section 121 (relating to gain on sale of principal residence); and",
     "within 1 year after the date of the reacquisition of such property by the seller, such property is resold by him,",
     "then, under regulations prescribed by the Secretary, subsections (b), (c), and (d) of this section shall not apply to the reacquisition of such property and, for purposes of applying section 121, the resale of such property shall be treated as a part of the transaction constituting the original sale of such property.",
     "",
     "Under regulations prescribed by the Secretary, if an installment obligation is indebtedness to the seller which is described in subsection (a), and if such obligation is, in the hands of the taxpayer, an obligation with respect to which section 691(a)(4)(B) applies, then—",
     "for purposes of subsection (a), acquisition of real property by the taxpayer shall be treated as reacquisition by the seller, and",
     "the basis of the real property acquired by the taxpayer shall be increased by an amount equal to the deduction under section 691(c) which would (but for this subsection) have been allowable to the taxpayer with respect to the gain on the exchange of the obligation for the real property."]
  -- CA:24952@RTC24952.2000862207
  | .retained =>
    ["(a) If—",
     "(1) A sale of real property gives rise to indebtedness to the seller which is secured by the real property sold, and",
     "(2) The seller of such property reacquires such property in partial or full satisfaction of such indebtedness,",
     "then, except as provided in subdivisions (b) and (d), no gain or loss shall result to the seller from such reacquisition, and no debt shall become worthless or partially worthless as a result of such reacquisition.",
     "(b) (1) In the case of a reacquisition of real property to which subdivision (a) applies, gain shall result from such reacquisition to the extent that—",
     "(A) The amount of money and the fair market value of other property (other than obligations of the purchaser) received, prior to such reacquisition, with respect to the sale of such property, exceeds",
     "(B) The amount of the gain on the sale of such property included in the measure of tax or returned as income for periods prior to such reacquisition.",
     "(2) The amount of gain determined under paragraph (1) resulting from a reacquisition during any taxable year beginning after December 31, 1964, shall not exceed the amount by which the price at which the real property was sold exceeded its adjusted basis, reduced by the sum of—",
     "(A) The amount of the gain on the sale of such property included in the measure of tax or returned as income for periods prior to the reacquisition of such property, and",
     "(B) The amount of money and the fair market value of other property (other than obligations of the purchaser received with respect to the sale of such property) paid or transferred by the seller in connection with the reacquisition of such property.",
     "For purposes of this paragraph, the price at which real property is sold is the gross sales price reduced by the selling commissions, legal fees, and other expenses incident to the sale of such property which are properly taken into account in determining gain or loss on such sale.",
     "(3) Except as provided in this section, the gain determined under this subdivision resulting from a reacquisition to which subdivision (a) applies shall be recognized, notwithstanding any other provision of this part.",
     "(c) If subdivision (a) applies to the reacquisition of any real property, the basis of such property upon such reacquisition shall be the adjusted basis of the indebtedness to the seller secured by such property (determined as of the date of reacquisition), increased by the sum of—",
     "(1) The amount of the gain determined under subdivision (b) resulting from such reacquisition, and",
     "(2) The amount described in subparagraph (B) of paragraph (2) of subdivision (b).",
     "If any indebtedness to the seller secured by such property is not discharged upon the reacquisition of such property, the basis of such indebtedness shall be zero.",
     "(d) If, prior to a reacquisition of real property to which subdivision (a) applies, the seller has treated indebtedness secured by such property as having become worthless or partially worthless—",
     "(1) Such seller shall be considered as receiving, upon the reacquisition of such property, an amount equal to the amount of such indebtedness treated by him as having become worthless, and",
     "(2) The adjusted basis of such indebtedness shall be increased (as of the date of reacquisition) by an amount equal to the amount so considered as received by such seller."]
  -- US:1040
  | .legacy =>
    ["If the executor of the estate of any decedent transfers to a qualified heir (within the meaning of section 2032A(e)(1)) any property with respect to which an election was made under section 2032A, then gain on such transfer shall be recognized to the estate only to the extent that, on the date of such transfer, the fair market value of such property exceeds the value of such property for purposes of chapter 11 (determined without regard to section 2032A).",
     "To the extent provided in regulations prescribed by the Secretary, a rule similar to the rule provided in subsection (a) shall apply where the trustee of a trust (any portion of which is included in the gross estate of the decedent) transfers property with respect to which an election was made under section 2032A.",
     "The basis of property acquired in a transfer with respect to which gain realized is not recognized by reason of subsection (a) or (b) shall be the basis of such property immediately before the transfer increased by the amount of the gain recognized to the estate or trust on the transfer."]
  -- CA:18038@RTC18038.200318520
  | .executor =>
    ["Section 1040 of the Internal Revenue Code, relating to transfer of certain real property, does not apply."]
  -- US:1041
  | .divorce =>
    ["No gain or loss shall be recognized on a transfer of property from an individual to (or in trust for the benefit of)—",
     "a spouse, or",
     "a former spouse, but only if the transfer is incident to the divorce.",
     "In the case of any transfer of property described in subsection (a)—",
     "for purposes of this subtitle, the property shall be treated as acquired by the transferee by gift, and",
     "the basis of the transferee in the property shall be the adjusted basis of the transferor.",
     "For purposes of subsection (a)(2), a transfer of property is incident to the divorce if such transfer—",
     "occurs within 1 year after the date on which the marriage ceases, or",
     "is related to the cessation of the marriage.",
     "Subsection (a) shall not apply if the spouse (or former spouse) of the individual making the transfer is a nonresident alien.",
     "Subsection (a) shall not apply to the transfer of property in trust to the extent that—",
     "the sum of the amount of the liabilities assumed, plus the amount of the liabilities to which the property is subject, exceeds",
     "the total of the adjusted basis of the property transferred.",
     "Proper adjustment shall be made under subsection (b) in the basis of the transferee in such property to take into account gain recognized by reason of the preceding sentence."]
  -- US:1042
  | .employees =>
    ["If—",
     "the taxpayer or executor elects in such form as the Secretary may prescribe the application of this section with respect to any sale of qualified securities,",
     "the taxpayer purchases qualified replacement property within the replacement period, and",
     "the requirements of subsection (b) are met with respect to such sale,",
     "then the gain (if any) on such sale which would be recognized as long-term capital gain shall be recognized only to the extent that the amount realized on such sale exceeds the cost to the taxpayer of such qualified replacement property.",
     "A sale of qualified securities meets the requirements of this subsection if—",
     "The qualified securities are sold to—",
     "an employee stock ownership plan (as defined in section 4975(e)(7)), or",
     "an eligible worker-owned cooperative.",
     "The plan or cooperative referred to in paragraph (1) owns (after application of section 318(a)(4)), immediately after the sale, at least 30 percent of—",
     "each class of outstanding stock of the corporation (other than stock described in section 1504(a)(4)) which issued the qualified securities, or",
     "the total value of all outstanding stock of the corporation (other than stock described in section 1504(a)(4)).",
     "The taxpayer files with the Secretary the written statement described in subparagraph (B).",
     "A statement is described in this subparagraph if it is a verified written statement of—",
     "the employer whose employees are covered by the plan described in paragraph (1), or",
     "any authorized officer of the cooperative described in paragraph ( l ), 1 1 So in original. Probably should be “paragraph (1),”.",
     "consenting to the application of sections 4978 and 4979A with respect to such employer or cooperative.",
     "The taxpayer’s holding period with respect to the qualified securities is at least 3 years (determined as of the time of the sale).",
     "For purposes of this section—",
     "The term “qualified securities” means employer securities (as defined in section 409( l )) which—",
     "are issued by a domestic C corporation that has no stock outstanding that is readily tradable on an established securities market, and",
     "were not received by the taxpayer in—",
     "a distribution from a plan described in section 401(a), or",
     "a transfer pursuant to an option or other right to acquire stock to which section 83, 422, or 423 applied (or to which section 422 or 424 (as in effect on the day before the date of the enactment of the Revenue Reconciliation Act of 1990) applied).",
     "The term “eligible worker-owned cooperative” means any organization—",
     "to which part I of subchapter T applies,",
     "a majority of the membership of which is composed of employees of such organization,",
     "a majority of the voting stock of which is owned by members,",
     "a majority of the board of directors of which is elected by the members on the basis of 1 person 1 vote, and",
     "a majority of the allocated earnings and losses of which are allocated to members on the basis of—",
     "patronage,",
     "capital contributions, or",
     "some combination of clauses (i) and (ii).",
     "The term “replacement period” means the period which begins 3 months before the date on which the sale of qualified securities occurs and which ends 12 months after the date of such sale.",
     "The term “qualified replacement property” means any security issued by a domestic operating corporation which—",
     "did not, for the taxable year preceding the taxable year in which such security was purchased, have passive investment income (as defined in section 1362(d)(3)(C)) in excess of 25 percent of the gross receipts of such corporation for such preceding taxable year, and",
     "is not the corporation which issued the qualified securities which such security is replacing or a member of the same controlled group of corporations (within the meaning of section 1563(a)(1)) as such corporation.",
     "For purposes of clause (i), income which is described in section 954(c)(3) (as in effect immediately before the Tax Reform Act of 1986) shall not be treated as passive investment income.",
     "For purposes of this paragraph—",
     "The term “operating corporation” means a corporation more than 50 percent of the assets of which were, at the time the security was purchased or before the close of the replacement period, used in the active conduct of the trade or business.",
     "The term “operating corporation” shall include—",
     "any financial institution described in section 581, and",
     "an insurance company subject to tax under subchapter L.",
     "For purposes of applying this paragraph, if—",
     "the corporation issuing the security owns stock representing control of 1 or more other corporations,",
     "1 or more other corporations own stock representing control of the corporation issuing the security, or",
     "both,",
     "then all such corporations shall be treated as 1 corporation.",
     "For purposes of clause (i), the term “control” has the meaning given such term by section 304(c). In determining control, there shall be disregarded any qualified replacement property of the taxpayer with respect to the section 1042 sale being tested.",
     "For purposes of this paragraph, the term “security” has the meaning given such term by section 165(g)(2), except that such term shall not include any security issued by a government or political subdivision thereof.",
     "No sale of securities by an underwriter to an employee stock ownership plan or eligible worker-owned cooperative in the ordinary course of his trade or business as an underwriter, whether or not guaranteed, shall be treated as a sale for purposes of subsection (a).",
     "An election under subsection (a) shall be filed not later than the last day prescribed by law (including extensions thereof) for filing the return of tax imposed by this chapter for the taxable year in which the sale occurs.",
     "Subsection (a) shall not apply to any gain on the sale of any qualified securities which is includible in the gross income of any C corporation.",
     "The basis of the taxpayer in qualified replacement property purchased by the taxpayer during the replacement period shall be reduced by the amount of gain not recognized by reason of such purchase and the application of subsection (a). If more than one item of qualified replacement property is purchased, the basis of each of such items shall be reduced by an amount determined by multiplying the total gain not recognized by reason of such purchase and the application of subsection (a) by a fraction—",
     "the numerator of which is the cost of such item of property, and",
     "the denominator of which is the total cost of all such items of property.",
     "Any reduction in basis under this subsection shall not be taken into account for purposes of section 1278(a)(2)(A)(ii) (relating to definition of market discount).",
     "If a taxpayer disposes of any qualified replacement property, then, notwithstanding any other provision of this title, gain (if any) shall be recognized to the extent of the gain which was not recognized under subsection (a) by reason of the acquisition by such taxpayer of such qualified replacement property.",
     "If—",
     "a corporation issuing qualified replacement property disposes of a substantial portion of its assets other than in the ordinary course of its trade or business, and",
     "any taxpayer owning stock representing control (within the meaning of section 304(c)) of such corporation at the time of such disposition holds any qualified replacement property of such corporation at such time,",
     "then the taxpayer shall be treated as having disposed of such qualified replacement property at such time.",
     "Paragraph (1) shall not apply to any transfer of qualified replacement property—",
     "in any reorganization (within the meaning of section 368) unless the person making the election under subsection (a)(1) owns stock representing control in the acquiring or acquired corporation and such property is substituted basis property in the hands of the transferee,",
     "by reason of the death of the person making such election,",
     "by gift, or",
     "in any transaction to which section 1042(a) applies.",
     "If any gain is realized by the taxpayer on the sale or exchange of any qualified securities and there is in effect an election under subsection (a) with respect to such gain, then—",
     "the statutory period for the assessment of any deficiency with respect to such gain shall not expire before the expiration of 3 years from the date the Secretary is notified by the taxpayer (in such manner as the Secretary may by regulations prescribe) of—",
     "the taxpayer’s cost of purchasing qualified replacement property which the taxpayer claims results in nonrecognition of any part of such gain,",
     "the taxpayer’s intention not to purchase qualified replacement property within the replacement period, or",
     "a failure to make such purchase within the replacement period, and",
     "such deficiency may be assessed before the expiration of such 3-year period notwithstanding the provisions of any other law or rule of law which would otherwise prevent such assessment.",
     "This section shall apply to the sale of stock of a qualified refiner or processor to an eligible farmers’ cooperative.",
     "For purposes of this subsection, the term “qualified refiner or processor” means a domestic corporation—",
     "substantially all of the activities of which consist of the active conduct of the trade or business of refining or processing agricultural or horticultural products, and",
     "which, during the 1-year period ending on the date of the sale, purchases more than one-half of such products to be refined or processed from—",
     "farmers who make up the eligible farmers’ cooperative which is purchasing stock in the corporation in a transaction to which this subsection is to apply, or",
     "such cooperative.",
     "For purposes of this section, the term “eligible farmers’ cooperative” means an organization to which part I of subchapter T applies and which is engaged in the marketing of agricultural or horticultural products.",
     "In applying this section to a sale to which paragraph (1) applies—",
     "the eligible farmers’ cooperative shall be treated in the same manner as a cooperative described in subsection (b)(1)(B),",
     "subsection (b)(2) shall be applied by substituting “100 percent” for “30 percent” each place it appears,",
     "the determination as to whether any stock in the domestic corporation is a qualified security shall be made without regard to whether the stock is an employer security or to subsection (c)(1)(A), and",
     "paragraphs (2)(D) and (7) of subsection (c) shall not apply."]
  -- CA:18042@RTC18042.202523160
  | .stateEmployee =>
    ["(a) Section 1042 of the Internal Revenue Code, relating to sales of stock to employee stock ownership plans or certain cooperatives, shall apply to taxable years beginning on or after January 1, 1995.",
     "(b) For taxable years beginning on or after January 1, 1998, and before January 1, 2028, Section 1042 of the Internal Revenue Code, relating to sales of stock to employee stock ownership plans or certain cooperatives, is modified to provide that the term “domestic corporation” shall instead mean “domestic C corporation.”",
     "(c) For taxable years beginning on or after January 1, 2028, Section 1042(h) of the Internal Revenue Code, relating to application of section to sale of stock in S corporation, shall apply.",
     "(d) Section 1042(g) of the Internal Revenue Code, relating to application of section to sales of stock in agricultural refiners and processors to eligible farm cooperatives, shall not apply."]
  -- CA:24954@RTC24954.2000862208
  | .coPlan =>
    ["For taxable years beginning on or after January 1, 1995, Section 1042 of the Internal Revenue Code, relating to sales of stock to employee stock ownership plans or certain cooperatives, shall apply, except as otherwise provided."]
  -- CA:24954.1@RTC24954.1.1998322101
  | .noFarm =>
    ["Section 1042(g) of the Internal Revenue Code, relating to application of section to sales of stock in agricultural refiners and processors to eligible farm cooperatives, shall not apply."]
  -- US:1052
  | .before =>
    ["If the property was acquired, after February 28, 1913 , in any taxable year beginning before January 1, 1934 , and the basis thereof, for purposes of the Revenue Act of 1932 was prescribed by section 113(a)(6), (7), or (9) of such Act ( 47 Stat. 199 ), then for purposes of this subtitle the basis shall be the same as the basis therein prescribed in the Revenue Act of 1932.",
     "If the property was acquired, after February 28, 1913 , in any taxable year beginning before January 1, 1936 , and the basis thereof, for purposes of the Revenue Act of 1934, was prescribed by section 113(a)(6), (7), or (8) of such Act ( 48 Stat. 706 ), then for purposes of this subtitle the basis shall be the same as the basis therein prescribed in the Revenue Act of 1934.",
     "If the property was acquired, after February 28, 1913 , in a transaction to which the Internal Revenue Code of 1939 applied, and the basis thereof, for purposes of the Internal Revenue Code of 1939, was prescribed by section 113(a)(6), (7), (8), (13), (15), (18), (19), or (23) of such code, then for purposes of this subtitle the basis shall be the same as the basis therein prescribed in the Internal Revenue Code of 1939."]
  -- CA:18039@RTC18039.200318521
  | .act =>
    ["Section 1052 of the Internal Revenue Code, relating to basis established by prior revenue acts, is modified as follows:",
     "(a) Section 1052(c) of the Internal Revenue Code does not apply.",
     "(b) If the property was acquired, after February 28, 1913, in a transaction to which the Personal Income Tax Law of 1954 applied, and the basis thereof, for purposes of the Personal Income Tax Law of 1954, was prescribed by Section 17747, 17751, 17755, 17756, 17757, 17758, or 17788 of that law, then for purposes of this part the basis shall be the same as the basis therein prescribed in the Personal Income Tax Law of 1954."]
  -- CA:24962@RTC24962.1957544
  | .bank =>
    ["(a) If the property was acquired, after February 28, 1913, in any income year beginning before January 1, 1934, and the basis thereof, for purposes of the Revenue Act of 1932 was prescribed by Section 113(a) (6), (7), or (9) of such act (47 Stat. 199), then for purposes of this part the basis shall be the same as the basis therein prescribed in the Revenue Act of 1932.",
     "(b) If the property was acquired, after February 28, 1913, in any income year beginning before January 1, 1937, and the basis thereof, for purposes of the Revenue Act of 1934, was prescribed by Section 113(a) (6), (7), or (8) of such act (48 Stat. 706), then for purposes of this part the basis shall be the same as the basis therein prescribed in the Revenue Act of 1934.",
     "(c) If the property was acquired after February 28, 1913, in a transaction to which the Bank and Corporation Tax Law of 1954 applied, and the basis thereof, for purposes of the Bank and Corporation Tax Law of 1954, was prescribed by Section 25071(d), 25071(e), or 25071(f) of such law, then for purposes of this part the basis shall be the same as the basis therein prescribed in the Bank and Corporation Tax Law of 1954.",
     "(d) Stock rights acquired after February 28, 1913, and before January 1, 1955, shall have the basis assigned to such property under Section 25071m of the Bank and Corporation Tax Law of 1954."]
  -- US:1053
  | .value =>
    ["In the case of property acquired before March 1, 1913 , if the basis otherwise determined under this subtitle, adjusted (for the period before March 1, 1913 ) as provided in section 1016, is less than the fair market value of the property as of March 1, 1913 , then the basis for determining gain shall be such fair market value. In determining the fair market value of stock in a corporation as of March 1, 1913 , due regard shall be given to the fair market value of the assets of the corporation as of that date."]
  -- CA:24963@RTC24963.1955938
  | .corpValue =>
    ["In the case of property acquired before March 1, 1913, if the basis otherwise determined under this part, adjusted (for the period before March 1, 1913) as provided in Section 24916, is less than the fair market value of the property as of March 1, 1913, then the basis for determining gain shall be such fair market value. In determining the fair market value of stock in a corporation as of March 1, 1913, due regard shall be given to the fair market value of the assets of the corporation as of that date."]
  -- US:1054
  | .fannie =>
    ["In the case of a share of stock issued pursuant to section 303(c) of the Federal National Mortgage Association Charter Act (12 U.S.C., sec. 1718), the basis of such share in the hands of the initial holder shall be an amount equal to the capital contributions evidenced by such share reduced by the amount (if any) required by section 162(d) to be treated (with respect to such share) as ordinary and necessary expenses paid or incurred in carrying on a trade or business."]
  -- CA:24965@RTC24965.1961846
  | .firstOwner =>
    ["In the case of a share of stock issued pursuant to Section 303(c) of the Federal National Mortgage Association Charter Act (12 U.S.C., Sec. 1718), the basis of such share in the hands of the initial holder shall be an amount equal to the capital contributions evidenced by such share reduced by the amount (if any) required by Section 24343(d) to be treated (with respect to such share) as ordinary and necessary expenses paid or incurred in carrying on a trade or business."]
  -- CA:24964@RTC24964.1955938
  | .controlled =>
    ["Whenever a taxpayer has realized gain or loss upon the receipt after January 1, 1928, at a time when it was subject to a tax under this part, of all or substantially all of the business or property of a taxpayer over which it exercised control within the meaning of Section 24564, and such gain or loss actually was not taken into account in the computation of taxes imposed by this part, the basis of the property or business acquired shall be the same as it was in the hands of the transferor."]
  -- CA:24961@RTC24961.1957544
  | .group =>
    ["In the case of the property acquired by a corporation, during a period of affiliation, from a corporation with which it was affiliated, the basis of such property, after such period of affiliation, shall be determined, in accordance with regulations prescribed by the Franchise Tax Board without regard to intercompany transactions in respect of which gain or loss was not recognized. The basis in case of property acquired by a corporation during any period, in the income year 1929 or any subsequent income year, in respect of which a consolidated return is made by such corporation under Article 9 of Chapter 2 or Section 141 of the Federal Revenue Act of 1928 or the Federal Revenue Act of 1932 or the Federal Revenue Act of 1934 or the Federal Revenue Act of 1936, or in the case of a corporation subject to the tax imposed by Chapter 3, the Federal Revenue Act of 1938, shall be determined in accordance with regulations prescribed under Article 9 of Chapter 2 or Section 141 of the Federal Revenue Act of 1928 or the Federal Revenue Act of 1932 or the Federal Revenue Act of 1936, or in the case of a corporation subject to the tax imposed by Chapter 3, the Federal Revenue Act of 1938. The basis in the case of property held by a corporation during any period, in the income year 1929 or any subsequent income year, in respect of which a consolidated return is made by such corporation under Article 9 of Chapter 2 or Section 141 of the Federal Revenue Act of 1928 or the Federal Revenue Act of 1932 or the Federal Revenue Act of 1934 or the Federal Revenue Act of 1936, or, in the case of a corporation subject to the tax imposed by Chapter 3, or the Federal Revenue Act of 1938, shall be adjusted in respect of any items relating to such period, in accordance with regulations prescribed under Article 9 of Chapter 2 or Section 141 of the Federal Revenue Act of 1928 or the Federal Revenue Act of 1932 or the Federal Revenue Act of 1934 or the Federal Revenue Act of 1936, or in the case of a corporation subject to the tax imposed by Chapter 3, or the Federal Revenue Act of 1938, applicable to such period."]
  -- CA:18036.5@RTC18036.5.200318516
  | .earlierStock =>
    ["In addition to the adjustments to basis provided by Section 1016(a) of the Internal Revenue Code, a proper adjustment shall also be made in the case of property the acquisition of which resulted under Section 18038.5 in the nonrecognition of any part of the gain realized on the sale of other property, to the extent provided in paragraph (4) of subdivision (b) of Section 18038.5."]
  -- CA:18036@RTC18036.202523159
  | .changes =>
    ["(a) In addition to the adjustments to basis provided by Section 1016(a) of the Internal Revenue Code, a proper adjustment shall also be made for amounts allowed as deductions as deferred expenses under subdivision (b) of former Section 17689 or former Section 17689.5 (relating to certain exploration expenditures) and resulting in a reduction of the taxpayer’s taxes under this part, but not less than the amounts allowable under those sections for the taxable year and prior years. A proper adjustment shall also be made for amounts deducted under Section 17252.5, 17265, or 17266.",
     "(b) Notwithstanding the provisions of Sections 164(a) and 1016(a) of the Internal Revenue Code, no adjustment to basis shall be made for any of the following:",
     "(1) Abandonment fees paid in respect of property on which the open-space easement is terminated under Section 51061 or 51093 of the Government Code.",
     "(2) Tax recoupment fees paid under Section 51142 of the Government Code.",
     "(3) Sales or use tax which is paid or incurred by the taxpayer in connection with the acquisition of property for which a tax credit is claimed pursuant to Section 17052.13.",
     "(c) The provisions of Section 1016(c) of the Internal Revenue Code, relating to increase in basis of property on which additional estate tax is imposed, shall be applicable.",
     "(d) The amendments made to Section 1016 of the Internal Revenue Code by Section 1913(a) of Public Law 102-486, relating to deduction for clean-fuel vehicles and certain refueling property, shall apply to property placed in service after June 30, 1993, without respect to taxable year.",
     "(e) The provisions of Section 1016(a)(38) of the Internal Revenue Code, relating to basis adjustments for capital gains invested in opportunity zones, shall not apply."]
  -- CA:24916.2@RTC24916.2.1977853
  | .fees =>
    ["Notwithstanding the provisions of Section 24916 no adjustment shall be made for (a) abandonment fees paid in respect of property on which the open-space easement is terminated under Section 51061 or 51093 of the Government Code or (b) tax recoupment fees paid under Section 51142 of the Government Code."]
  -- CA:18037@RTC18037.200318517
  | .advertising =>
    ["An election made by a taxpayer pursuant to Section 1033(g)(3) of the Internal Revenue Code, relating to the election to treat outdoor advertising displays as real property, may not be denied because the taxpayer has, on his or her federal return, elected to expense the asset."]
  -- CA:18041.5@RTC18041.5.199014363
  | .home =>
    ["(a) No gain shall be recognized with respect to a sale of an assisted housing development to a tenant association, nonprofit organization, profit-motivated organization or individual, or public agency which obligates itself and any successors in interest to maintain the assisted housing development affordable to persons or families of lower income or very low income for either a period of 30 years from the date of sale or the remaining term of existing federal government assistance as listed in subdivision (a) of Section 65863.10 of the Government Code, whichever is greater, provided that all of the proceeds from the sale are reinvested in residential real property, other than a personal residence, in this state within two years after the sale. This obligation shall be recorded at the time of sale in the office of the county recorder of the county in which the development is located.",
     "(b) No gain shall be recognized with respect to a sale of a majority or more of units in an assisted housing development converted to condominium interests, to a tenant association, nonprofit organization, profit-motivated organization or individual, or public agency which obligates itself and any successors in interest to maintain the condominiums affordable to persons or families of lower income or very low income for either a period of 30 years from the date of sale or the remaining term of existing federal government assistance as listed in subdivision (a) of Section 65863.10 of the Government Code, provided that all of the proceeds from the sale are reinvested in residential real property, other than a personal residence, in this state within two years after the sale. This obligation shall be recorded at the time of sale in the office of the county recorder of the county in which the development is located.",
     "(c) No gain shall be recognized with respect to a sale of real property to a majority or more of existing lower income and very low income residents of that property, provided that all of the proceeds from the sale are reinvested in residential real property, other than a personal residence, in this state within two years after the sale.",
     "(d) No gain shall be recognized with respect to a sale of a majority or more of units converted to condominium interests to the existing lower income or very low income residents of that property, provided that all of the proceeds from the sale are reinvested in residential real property, other than a personal residence, in this state within two years after the sale.",
     "(e) For purposes of this section:",
     "(1) “Assisted housing development” means a multifamily rental housing development that receives federal government assistance, appearing of record and containing a legal description of the property, as defined in subdivision (a) of Section 65863.10 of the Government Code.",
     "(2) “Tenant association” means a group of tenants who have formed a nonprofit corporation, cooperative corporation, or other entity or organization; or a local nonprofit, regional, or national organization whose purpose includes the acquisition of an assisted housing development, real property, or condominium and which represents the interests of at least a majority of the tenants in the assisted housing development, real property, or condominium.",
     "(3) “Nonprofit organization” means a not-for-profit corporation organized pursuant to Division 2 (commencing with Section 5000) of Title 1 of the Corporations Code, which has as its principal purpose the ownership, development, or management of housing or community development projects for persons and families of lower income and very low income, and which has a broadly representative board, a majority of whose members are community-based and has a proven track record of community service.",
     "(4) “Public agency” means a housing authority, redevelopment agency, or any other agency of a city, county, or city and county, whether general law or chartered, which is authorized to own, develop, or manage housing or community development projects for persons and families of lower income and very low income.",
     "(5) “Regional or national organization” means a not-for-profit, charitable corporation organized on a multicounty, state, or multistate basis which has as its principal purpose the ownership, development, or management of housing or community development projects for persons and families of lower income and very low income.",
     "(6) “Regional or national agency” means a multicounty, state, or multistate agency which is authorized to own, develop, or manage housing or community development projects for persons and families of lower income and very low income.",
     "(7) “Profit-motivated organization or individual” means an individual or two or more persons organized pursuant to Division 1 (commencing with Section 100) of Title 1 of, Division 3 (commencing with Section 1200) of Title 1 of, or Division 1 (commencing with Section 15001) of Title 2 of, the Corporations Code, which carries on as a business for profit.",
     "(8) “Lower income” means those residents having an income as defined by Section 50079.5 of the Health and Safety Code.",
     "(9) “Very low income” means those residents having an income as defined by Section 50105 of the Health and Safety Code.",
     "(10) “Resident” means a tenant or other person who lawfully occupies a unit located in a qualified low-income housing project as defined under Section 17058, and whose income qualifies as lower income or very low income.",
     "(11) “Condominium” means the interest in real property defined in Section 783 of the Civil Code.",
     "(f) If the purchase of residential real property results in the nonrecognition of gain on the sale of an assisted housing development, real property, or condominium under subdivision (a), (b), (c), or (d), in determining the adjusted basis of the purchased residential real property as of any time following the sale of the assisted housing development, real property, or condominium, the adjustments to the basis shall include a reduction by an amount equal to the amount of the gain not so recognized on the sale of the assisted housing development, real property, or condominium. If more than one parcel of residential real property has been purchased, the nonrecognized gain from the sale of the assisted housing development, real property, or condominium shall be attributed to the parcels of residential real property on a pro rata basis based upon the purchase prices of those parcels.",
     "(g) In accordance with subdivision (a), (b), (c), or (d), if the sale of an assisted housing development, real property, or condominium results in a gain during the taxable year, then all of the following shall apply:",
     "(1) The statutory period for the assessment of any deficiency attributable to any part of the gain shall not expire before the expiration of four years from the date the Franchise Tax Board is notified (on the form as the Franchise Tax Board may provide) of one of the following:",
     "(A) The cost of purchasing the residential real property which satisfies the requirement of subdivision (a), (b), (c), or (d), and results in the nonrecognition of gain.",
     "(B) The intention not to reinvest all of the proceeds from the sale in residential real property within the period specified in subdivision (a), (b), (c), or (d).",
     "(C) The failure to reinvest all of the proceeds from the sale in residential real property within the period specified in subdivision (a), (b), (c), or (d).",
     "(2) The deficiency may be assessed before the expiration of the period specified in paragraph (1), notwithstanding the provisions of any other law or rule of law which would otherwise prevent the assessment.",
     "(3) All information regarding the sale of an assisted housing development, real property, or condominium, at a gain in accordance with subdivision (a), (b), (c), or (d), shall be disclosed in the return for the taxable year in which the sale took place in order to determine if the sale qualifies and the amount of nonrecognition of gain qualifies under subdivision (a), (b), (c), or (d).",
     "(h) The Department of Housing and Community Development shall do all of the following:",
     "(1) Certify that the lower income or very low income resident meets the definitions provided in paragraphs (8) and (9) of subdivision (e).",
     "(2) Provide an annual listing to the Franchise Tax Board, in a form and manner agreed upon by the Franchise Tax Board and the Department of Housing and Community Development, of the names and identification numbers of the persons who are members of the group of purchasers who are lower income or very low income residents that were issued a certification, and the names and identification numbers of the sellers of the property.",
     "(3) Provide the group of purchasers who are lower income or very low income residents a copy of the certification.",
     "(i) The group of purchasers who are lower income or very low income residents shall do all of the following:",
     "(1) Provide the Department of Housing and Community Development with documents, as deemed necessary by the department, verifying the income of each member of the group.",
     "(2) Provide a copy of the certification to the seller of the assisted housing development, real property, or condominium.",
     "(3) Retain a copy of the certification.",
     "(j) The seller of the assisted housing development, real property, or condominium shall do all of the following:",
     "(1) Obtain a copy of the certification from the group of purchasers who are lower income or very low income residents of the assisted housing development, real property, or condominium.",
     "(2) Retain a copy of the group’s lower income or very low income certification for tax purposes."]
  -- CA:24955@RTC24955.2000862209
  | .homeCorp =>
    ["(a) No gain shall be recognized with respect to a sale of an assisted housing development to a tenant association, nonprofit organization, profit-motivated organization or individual, or public agency which obligates itself and any successors in interest to maintain the assisted housing development affordable to persons or families of lower income or very low income for either a period of 30 years from the date of sale or the remaining term of existing federal government assistance as listed in subdivision (a) of Section 65863.10 of the Government Code, whichever is greater, provided that all of the proceeds from the sale are reinvested in residential real property, other than a personal residence, in this state within two years after the sale. This obligation shall be recorded at the time of sale in the office of the county recorder of the county in which the development is located.",
     "(b) No gain shall be recognized with respect to a sale of a majority or more of units in an assisted housing development converted to condominium interests, to a tenant association, nonprofit organization, profit-motivated organization or individual, or public agency which obligates itself and any successors in interest to maintain the condominiums affordable to persons or families of lower income or very low income for either a period of 30 years from the date of sale or the remaining term of existing federal government assistance as listed in subdivision (a) of Section 65863.10 of the Government Code, provided that all of the proceeds from the sale are reinvested in residential real property, other than a personal residence, in this state within two years after the sale. This obligation shall be recorded at the time of sale in the office of the county recorder of the county in which the development is located.",
     "(c) No gain shall be recognized with respect to a sale of real property to a majority or more of existing lower income and very low income residents of that property, provided that all of the proceeds from the sale are reinvested in residential real property, other than a personal residence, in this state within two years after the sale.",
     "(d) No gain shall be recognized with respect to a sale of a majority or more of units converted to condominium interests to the existing lower income or very low income residents of that property, provided that all of the proceeds from the sale are reinvested in residential real property, other than a personal residence, in this state within two years after the sale.",
     "(e) For purposes of this section:",
     "(1) “Assisted housing development” means a multifamily rental housing development that receives federal government assistance, appearing of record and containing a legal description of the property, as defined in subdivision (a) of Section 65863.10 of the Government Code.",
     "(2) “Tenant association” means a group of tenants who have formed a nonprofit corporation, cooperative corporation, or other entity or organization; or a local nonprofit, regional, or national organization whose purpose includes the acquisition of an assisted housing development, real property, or condominium and which represents the interests of at least a majority of the tenants in the assisted housing development, real property, or condominium.",
     "(3) “Nonprofit organization” means a not-for-profit corporation organized pursuant to Division 2 (commencing with Section 5000) of Title 1 of the Corporations Code, which has as its principal purpose the ownership, development, or management of housing or community development projects for persons and families of lower income and very low income, and which has a broadly representative board, a majority of whose members are community-based and has a proven track record of community service.",
     "(4) “Public agency” means a housing authority, redevelopment agency, or any other agency of a city, county, or city and county, whether general law or chartered, which is authorized to own, develop, or manage housing or community development projects for persons and families of lower income and very low income.",
     "(5) “Regional or national organization” means a not-for-profit, charitable corporation organized on a multicounty, state, or multistate basis which has as its principal purpose the ownership, development, or management of housing or community development projects for persons and families of lower income and very low income.",
     "(6) “Regional or national agency” means a multicounty, state, or multistate agency which is authorized to own, develop, or manage housing or community development projects for persons and families of lower income and very low income.",
     "(7) “Profit-motivated organization or individual” means an individual or two or more persons organized pursuant to Division 1 (commencing with Section 100) of Title 1 of, Division 3 (commencing with Section 1200) of Title 1 of, or Division 1 (commencing with Section 15001) of Title 2 of, the Corporations Code, which carries on as a business for profit.",
     "(8) “Lower income” means those residents having an income as defined by Section 50079.5 of the Health and Safety Code.",
     "(9) “Very low income” means those residents having an income as defined by Section 50105 of the Health and Safety Code.",
     "(10) “Resident” means a tenant or other person who lawfully occupies a unit located in a qualified low-income housing project as defined under Section 23610.5, and whose income qualifies as lower income or very low income.",
     "(11) “Condominium” means the interest in real property defined in Section 783 of the Civil Code.",
     "(f) If the purchase of residential real property results in the nonrecognition of gain on the sale of an assisted housing development, real property, or condominium under subdivision (a), (b), (c), or (d), in determining the adjusted basis of the purchased residential real property as of any time following the sale of the assisted housing development, real property, or condominium, the adjustments to the basis shall include a reduction by an amount equal to the amount of the gain not so recognized on the sale of the assisted housing development, real property, or condominium. If more than one parcel of residential real property has been purchased, the nonrecognized gain from the sale of the assisted housing development, real property, or condominium shall be attributed to the parcels of residential real property on a pro rata basis based upon the purchase prices of those parcels.",
     "(g) In accordance with subdivision (a), (b), (c), or (d), if the sale of an assisted housing development, real property, or condominium results in a gain during the taxable year, then all of the following shall apply:",
     "(1) The statutory period for the assessment of any deficiency attributable to any part of the gain shall not expire before the expiration of four years from the date the Franchise Tax Board is notified (on the form as the Franchise Tax Board may provide) of one of the following:",
     "(A) The cost of purchasing the residential real property which satisfies the requirement of subdivision (a), (b), (c), or (d), and results in the nonrecognition of gain.",
     "(B) The intention not to reinvest all of the proceeds from the sale in residential real property within the period specified in subdivision (a), (b), (c), or (d).",
     "(C) The failure to reinvest all of the proceeds from the sale in residential real property within the period specified in subdivision (a), (b), (c), or (d).",
     "(2) The deficiency may be assessed before the expiration of the period specified in paragraph (1), notwithstanding the provisions of any other law or rule of law which would otherwise prevent the assessment.",
     "(3) All information regarding the sale of an assisted housing development, real property, or condominium, at a gain in accordance with subdivision (a), (b), (c), or (d), shall be disclosed in the return for the taxable year in which the sale took place in order to determine if the sale qualifies and the amount of nonrecognition of gain qualifies under subdivision (a), (b), (c), or (d).",
     "(h) The Department of Housing and Community Development shall do all of the following:",
     "(1) Certify that the lower income or very low income resident meets the definitions provided in paragraphs (8) and (9) of subdivision (e).",
     "(2) Provide an annual listing to the Franchise Tax Board, in a form and manner agreed upon by the Franchise Tax Board and the Department of Housing and Community Development, of the names and identification numbers of the persons who are members of the group of purchasers who are lower income or very low income residents that were issued a certification, and the names and identification numbers of the sellers of the property.",
     "(3) Provide the group of purchasers who are lower income or very low income residents a copy of the certification.",
     "(i) The group of purchasers who are lower income or very low income residents shall do all of the following:",
     "(1) Provide the Department of Housing and Community Development with documents, as deemed necessary by the department, verifying the income of each member of the group.",
     "(2) Provide a copy of the certification to the seller of the assisted housing development, real property, or condominium.",
     "(3) Retain a copy of the certification.",
     "(j) The seller of the assisted housing development, real property, or condominium shall do all of the following:",
     "(1) Obtain a copy of the certification from the group of purchasers who are lower income or very low income residents of the assisted housing development, real property, or condominium.",
     "(2) Retain a copy of the group’s lower income or very low income certification for tax purposes."]
end TaxLaw.ExchangeGainLaw
