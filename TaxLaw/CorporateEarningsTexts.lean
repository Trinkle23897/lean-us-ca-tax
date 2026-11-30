import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.CorporateEarningsLaw
open Lean

inductive Code where
  | accumulatedCharge
  | within532
  | purposeEvidence
  | burden534
  | shortAccumulation
  | needs537
  | holdingCharge
  | shortHolding
  | total561
  | permitted562
  | following563
  | carry564
  | consent565
  | relief547
  | taxable535
  | taxable545
  | character543
  | source245
  | abroad245a
  | allowed246
  | funded246a
  | trust247
  | export250
  | offsets24344
  | receipts24411
  | stock305
  | preferred306
  | rights307
  | source24456
  | asset311
  | profits312
  | character316
  | green24457
  | individual17321
  | company24451
  | debt385
  | foreign367
  | individual173211
  | corporation244541
  | issue351
  | owner358
  | issuer362
  | shareholder354
  | extra356
  | corporation361
  | divide355
  | deemed24455
  | transfer24465
  | grouped542
  | traced544
  | nexus23101
  | purchasing231015
  | shares23102
  | convention23104
  | duration23113
  | dormant23114
  | minimum23153
  | relief23156
  | rate11
  | company23151
  | start231511
  | leave231512
  | bank23181
  | financing23183
  | start231831
  | leave231832
  | rate23186
  | source23501
  | move23504
  | levy23154
  | posting23155
  | retained23182
  | receipt23187
  | posting23188
  | offset23503
  | filed23331
  | final23332
  | finance233325
  | pending23333
  | help23335
  | early6425
  | bank19021
  | amount19023
  | dates19025
  | revise19026
  | initial19027
  | penalty19150
  | underpaid6655
  | addition19142
  | measured19144
  | cutoff19145
  | safe19147
  | seasonal19148
  | limited19149
  | revoked19151
  | liens357
  | forms368
  | borrowed23251
  | predecessor381
  | transferYear23253
  | substituted24471
  | blocked244715
  | blocked173225
  | limited382
  | california24459
  | california17323
  | bank24458
  | discharge24472
  | excess383
  | crossed384
  | local24481
  | organizationUS
  | conversionUS
  | organizationCA
  | definitionCA
  | electionCA
  | conversionCA
  | constructive
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .accumulatedCharge => "US:531"
  | .within532 => "US:532"
  | .purposeEvidence => "US:533"
  | .burden534 => "US:534"
  | .shortAccumulation => "US:536"
  | .needs537 => "US:537"
  | .holdingCharge => "US:541"
  | .shortHolding => "US:546"
  | .total561 => "US:561"
  | .permitted562 => "US:562"
  | .following563 => "US:563"
  | .carry564 => "US:564"
  | .consent565 => "US:565"
  | .relief547 => "US:547"
  | .taxable535 => "US:535"
  | .taxable545 => "US:545"
  | .character543 => "US:543"
  | .source245 => "US:245"
  | .abroad245a => "US:245A"
  | .allowed246 => "US:246"
  | .funded246a => "US:246A"
  | .trust247 => "US:247"
  | .export250 => "US:250"
  | .offsets24344 => "24344"
  | .receipts24411 => "24411"
  | .stock305 => "US:305"
  | .preferred306 => "US:306"
  | .rights307 => "US:307"
  | .source24456 => "24456"
  | .asset311 => "US:311"
  | .profits312 => "US:312"
  | .character316 => "US:316"
  | .green24457 => "24457"
  | .individual17321 => "17321"
  | .company24451 => "24451"
  | .debt385 => "US:385"
  | .foreign367 => "US:367"
  | .individual173211 => "17321.1"
  | .corporation244541 => "24454.1"
  | .issue351 => "US:351"
  | .owner358 => "US:358"
  | .issuer362 => "US:362"
  | .shareholder354 => "US:354"
  | .extra356 => "US:356"
  | .corporation361 => "US:361"
  | .divide355 => "US:355"
  | .deemed24455 => "24455"
  | .transfer24465 => "24465"
  | .grouped542 => "US:542"
  | .traced544 => "US:544"
  | .nexus23101 => "23101"
  | .purchasing231015 => "23101.5"
  | .shares23102 => "23102"
  | .convention23104 => "23104"
  | .duration23113 => "23113"
  | .dormant23114 => "23114"
  | .minimum23153 => "23153"
  | .relief23156 => "23156"
  | .rate11 => "US:11"
  | .company23151 => "23151"
  | .start231511 => "23151.1"
  | .leave231512 => "23151.2"
  | .bank23181 => "23181"
  | .financing23183 => "23183"
  | .start231831 => "23183.1"
  | .leave231832 => "23183.2"
  | .rate23186 => "23186"
  | .source23501 => "23501"
  | .move23504 => "23504"
  | .levy23154 => "23154"
  | .posting23155 => "23155"
  | .retained23182 => "23182"
  | .receipt23187 => "23187"
  | .posting23188 => "23188"
  | .offset23503 => "23503"
  | .filed23331 => "23331"
  | .final23332 => "23332"
  | .finance233325 => "23332.5"
  | .pending23333 => "23333"
  | .help23335 => "23335"
  | .early6425 => "US:6425"
  | .bank19021 => "19021"
  | .amount19023 => "19023"
  | .dates19025 => "19025"
  | .revise19026 => "19026"
  | .initial19027 => "19027"
  | .penalty19150 => "19150"
  | .underpaid6655 => "US:6655"
  | .addition19142 => "19142"
  | .measured19144 => "19144"
  | .cutoff19145 => "19145"
  | .safe19147 => "19147"
  | .seasonal19148 => "19148"
  | .limited19149 => "19149"
  | .revoked19151 => "19151"
  | .liens357 => "US:357"
  | .forms368 => "US:368"
  | .borrowed23251 => "23251"
  | .predecessor381 => "US:381"
  | .transferYear23253 => "23253"
  | .substituted24471 => "24471"
  | .blocked244715 => "24471.5"
  | .blocked173225 => "17322.5"
  | .limited382 => "US:382"
  | .california24459 => "24459"
  | .california17323 => "17323"
  | .bank24458 => "24458"
  | .discharge24472 => "24472"
  | .excess383 => "US:383"
  | .crossed384 => "US:384"
  | .local24481 => "24481"
  | .organizationUS => "US:248"
  | .conversionUS => "US:249"
  | .organizationCA => "24407"
  | .definitionCA => "24408"
  | .electionCA => "24409"
  | .conversionCA => "24439"
  | .constructive => "US:318"

def Code.words : Code → List String
  -- US:531
  | .accumulatedCharge =>
    ["In addition to other taxes imposed by this chapter, there is hereby imposed for each taxable year on the accumulated taxable income (as defined in section 535) of each corporation described in section 532, an accumulated earnings tax equal to 20 percent of the accumulated taxable income."]
  -- US:532
  | .within532 =>
    ["The accumulated earnings tax imposed by section 531 shall apply to every corporation (other than those described in subsection (b)) formed or availed of for the purpose of avoiding the income tax with respect to its shareholders or the shareholders of any other corporation, by permitting earnings and profits to accumulate instead of being divided or distributed.",
    "The accumulated earnings tax imposed by section 531 shall not apply to—",
    "a personal holding company (as defined in section 542),",
    "a corporation exempt from tax under subchapter F (section 501 and following), or",
    "a passive foreign investment company (as defined in section 1297).",
    "The application of this part to a corporation shall be determined without regard to the number of shareholders of such corporation."]
  -- US:533
  | .purposeEvidence =>
    ["For purposes of section 532, the fact that the earnings and profits of a corporation are permitted to accumulate beyond the reasonable needs of the business shall be determinative of the purpose to avoid the income tax with respect to shareholders, unless the corporation by the preponderance of the evidence shall prove to the contrary.",
    "The fact that any corporation is a mere holding or investment company shall be prima facie evidence of the purpose to avoid the income tax with respect to shareholders."]
  -- US:534
  | .burden534 =>
    ["In any proceeding before the Tax Court involving a notice of deficiency based in whole or in part on the allegation that all or any part of the earnings and profits have been permitted to accumulate beyond the reasonable needs of the business, the burden of proof with respect to such allegation shall—",
    "if notification has not been sent in accordance with subsection (b), be on the Secretary, or",
    "if the taxpayer has submitted the statement described in subsection (c), be on the Secretary with respect to the grounds set forth in such statement in accordance with the provisions of such subsection.",
    "Before mailing the notice of deficiency referred to in subsection (a), the Secretary may send by certified mail or registered mail a notification informing the taxpayer that the proposed notice of deficiency includes an amount with respect to the accumulated earnings tax imposed by section 531.",
    "Within such time (but not less than 30 days) after the mailing of the notification described in subsection (b) as the Secretary may prescribe by regulations, the taxpayer may submit a statement of the grounds (together with facts sufficient to show the basis thereof) on which the taxpayer relies to establish that all or any part of the earnings and profits have not been permitted to accumulate beyond the reasonable needs of the business.",
    "If pursuant to section 6861(a) a jeopardy assessment is made before the mailing of the notice of deficiency referred to in subsection (a), for purposes of this section such notice of deficiency shall, to the extent that it informs the taxpayer that such deficiency includes the accumulated earnings tax imposed by section 531, constitute the notification described in subsection (b), and in that event the statement described in subsection (c) may be included in the taxpayer’s petition to the Tax Court."]
  -- US:536
  | .shortAccumulation =>
    ["Section 443(b) (relating to computation of tax on change of annual accounting period) shall not apply in the computation of the accumulated earnings tax imposed by section 531."]
  -- US:537
  | .needs537 =>
    ["For purposes of this part, the term “reasonable needs of the business” includes—",
    "the reasonably anticipated needs of the business,",
    "the section 303 redemption needs of the business, and",
    "the excess business holdings redemption needs of the business.",
    "For purposes of subsection (a)—",
    "The term “section 303 redemption needs” means, with respect to the taxable year of the corporation in which a shareholder of the corporation died or any taxable year thereafter, the amount needed (or reasonably anticipated to be needed) to make a redemption of stock included in the gross estate of the decedent (but not in excess of the maximum amount of stock to which section 303(a) may apply).",
    "The term “excess business holdings redemption needs” means the amount needed (or reasonably anticipated to be needed) to redeem from a private foundation stock which—",
    "such foundation held on May 26, 1969 (or which was received by such foundation pursuant to a will or irrevocable trust to which section 4943(c)(5) applies), and",
    "constituted excess business holdings on May 26, 1969 , or would have constituted excess business holdings as of such date if there were taken into account (i) stock received pursuant to a will or trust described in subparagraph (A), and (ii) the reduction in the total outstanding stock of the corporation which would have resulted solely from the redemption of stock held by the private foundation.",
    "In applying paragraphs (1) and (2), the discharge of any obligation incurred to make a redemption described in such paragraphs shall be treated as the making of such redemption.",
    "The accumulation of reasonable amounts for the payment of reasonably anticipated product liability losses (as defined in section 172(f) (as in effect before the date of enactment of the Tax Cuts and Jobs Act)), as determined under regulations prescribed by the Secretary, shall be treated as accumulated for the reasonably anticipated needs of the business.",
    "The application of this part to any taxable year before the first taxable year specified in paragraph (1) shall be made without regard to the fact that distributions in redemption coming within the terms of such paragraphs were subsequently made."]
  -- US:541
  | .holdingCharge =>
    ["In addition to other taxes imposed by this chapter, there is hereby imposed for each taxable year on the undistributed personal holding company income (as defined in section 545) of every personal holding company (as defined in section 542) a personal holding company tax equal to 20 percent of the undistributed personal holding company income."]
  -- US:546
  | .shortHolding =>
    ["Section 443(b) (relating to computation of tax on change of annual accounting period) shall not apply in the computation of the personal holding company tax imposed by section 541."]
  -- US:561
  | .total561 =>
    ["The deduction for dividends paid shall be the sum of—",
    "the dividends paid during the taxable year,",
    "the consent dividends for the taxable year (determined under section 565), and",
    "in the case of a personal holding company, the dividend carryover described in section 564.",
    "In determining the deduction for dividends paid, the rules provided in section 562 (relating to rules applicable in determining dividends eligible for dividends paid deduction) and section 563 (relating to dividends paid after the close of the taxable year) shall be applicable."]
  -- US:562
  | .permitted562 =>
    ["For purposes of this part, the term “dividend” shall, except as otherwise provided in this section, include only dividends described in section 316 (relating to definition of dividends for purposes of corporate distributions).",
    "Except in the case of a personal holding company described in section 542—",
    "in the case of amounts distributed in liquidation, the part of such distribution which is properly chargeable to earnings and profits accumulated after February 28, 1913 , shall be treated as a dividend for purposes of computing the dividends paid deduction, and",
    "in the case of a complete liquidation occurring within 24 months after the adoption of a plan of liquidation, any distribution within such period pursuant to such plan shall, to the extent of the earnings and profits (computed without regard to capital losses) of the corporation for the taxable year in which such distribution is made, be treated as a dividend for purposes of computing the dividends paid deduction.",
    "For purposes of subparagraph (A), a liquidation includes a redemption of stock to which section 302 applies. Except to the extent provided in regulations, the preceding sentence shall not apply in the case of any mere holding or investment company which is not a regulated investment company.",
    "In the case of a complete liquidation of a personal holding company, occurring within 24 months after the adoption of a plan of liquidation, the amount of any distribution within such period pursuant to such plan shall be treated as a dividend for purposes of computing the dividends paid deduction, to the extent that such amount is distributed to corporate distributees and represents such corporate distributees’ allocable share of the undistributed personal holding company income for the taxable year of such distribution computed without regard to this paragraph and without regard to subparagraph (B) of section 316(b)(2).",
    "Except in the case of a publicly offered regulated investment company (as defined in section 67(c)(2)(B)) or a publicly offered REIT, the amount of any distribution shall not be considered as a dividend for purposes of computing the dividends paid deduction, unless such distribution is pro rata, with no preference to any share of stock as compared with other shares of the same class, and with no preference to one class of stock as compared with another class except to the extent that the former is entitled (without reference to waivers of their rights by shareholders) to such preference. In the case of a distribution by a regulated investment company (other than a publicly offered regulated investment company (as so defined)) to a shareholder who made an initial investment of at least $10,000,000 in such company, such distribution shall not be treated as not being pro rata or as being preferential solely by reason of an increase in the distribution by reason of reductions in administrative expenses of the company.",
    "For purposes of this subsection, the term “publicly offered REIT” means a real estate investment trust which is required to file annual and periodic reports with the Securities and Exchange Commission under the Securities Exchange Act of 1934.",
    "In the case where a corporation which is a member of an affiliated group of corporations filing or required to file a consolidated return for a taxable year is required to file a separate personal holding company schedule for such taxable year, a distribution by such corporation to another member of the affiliated group shall be considered as a dividend for purposes of computing the dividends paid deduction if such distribution would constitute a dividend under the other provisions of this section to a recipient which is not a member of an affiliated group.",
    "In the case of a real estate investment trust, in determining the amount of dividends under section 316 for purposes of computing the dividends paid deduction—",
    "the earnings and profits of such trust for any taxable year (but not its accumulated earnings) shall be increased by the amount of gain (if any) on the sale or exchange of real property which is taken into account in determining the taxable income of such trust for such taxable year (and not otherwise taken into account in determining such earnings and profits), and",
    "section 857(d)(1) shall be applied without regard to subparagraph (B) thereof.",
    "In the case of a failure of a distribution by a real estate investment trust to comply with the requirements of subsection (c), the Secretary may provide an appropriate remedy to cure such failure in lieu of not considering the distribution to be a dividend for purposes of computing the dividends paid deduction if—",
    "the Secretary determines that such failure is inadvertent or is due to reasonable cause and not due to willful neglect, or",
    "such failure is of a type of failure which the Secretary has identified for purposes of this paragraph as being described in subparagraph (A)."]
  -- US:563
  | .following563 =>
    ["In the determination of the dividends paid deduction for purposes of the accumulated earnings tax imposed by section 531, a dividend paid after the close of any taxable year and on or before the 15th day of the fourth month following the close of such taxable year shall be considered as paid during such taxable year.",
    "In the determination of the dividends paid deduction for purposes of the personal holding company tax imposed by section 541, a dividend paid after the close of any taxable year and on or before the 15th day of the fourth month following the close of such taxable year shall, to the extent the taxpayer elects in its return for the taxable year, be considered as paid during such taxable year. The amount allowed as a dividend by reason of the application of this subsection with respect to any taxable year shall not exceed either—",
    "The undistributed personal holding company income of the corporation for the taxable year, computed without regard to this subsection, or",
    "20 percent of the sum of the dividends paid during the taxable year, computed without regard to this subsection.",
    "For the purpose of applying section 562(a), with respect to distributions under subsection (a) or (b) of this section, a distribution made after the close of a taxable year and on or before the 15th day of the fourth month following the close of the taxable year shall be considered as made on the last day of such taxable year."]
  -- US:564
  | .carry564 =>
    ["For purposes of computing the dividends paid deduction under section 561, in the case of a personal holding company the dividend carryover for any taxable year shall be the dividend carryover to such taxable year, computed as provided in subsection (b), from the two preceding taxable years.",
    "The dividend carryover to the taxable year shall be determined as follows:",
    "For each of the 2 preceding taxable years there shall be determined the taxable income computed with the adjustments provided in section 545 (whether or not the taxpayer was a personal holding company for either of such preceding taxable years), and there shall also be determined for each such year the deduction for dividends paid during such year as provided in section 561 (but determined without regard to the dividend carryover to such year).",
    "There shall be determined for each such taxable year whether there is an excess of such taxable income over such deduction for dividends paid or an excess of such deduction for dividends paid over such taxable income, and the amount of each such excess.",
    "If there is an excess of such deductions for dividends paid over such taxable income for the first preceding taxable year, such excess shall be allowed as a dividend carryover to the taxable year.",
    "If there is an excess of such deduction for dividends paid over such taxable income for the second preceding taxable year, such excess shall be reduced by the amount determined in paragraph (5), and the remainder of such excess shall be allowed as a dividend carryover to the taxable year.",
    "The amount of the reduction specified in paragraph (4) shall be the amount of the excess of the taxable income, if any, for the first preceding taxable year over such deduction for dividends paid, if any, for the first preceding taxable year."]
  -- US:565
  | .consent565 =>
    ["If any person owns consent stock (as defined in subsection (f)(1)) in a corporation on the last day of the taxable year of such corporation, and such person agrees, in a consent filed with the return of such corporation in accordance with regulations prescribed by the Secretary, to treat as a dividend the amount specified in such consent, the amount so specified shall, except as provided in subsection (b), constitute a consent dividend for purposes of section 561 (relating to the deduction for dividends paid).",
    "A consent dividend shall not include—",
    "an amount specified in a consent which, if distributed in money, would constitute, or be part of, a distribution which would be disqualified for purposes of the dividends paid deduction under section 562(c) (relating to preferential dividends), or",
    "an amount specified in a consent which would not constitute a dividend (as defined in section 316) if the total amounts specified in consents filed by the corporation had been distributed in money to shareholders on the last day of the taxable year of such corporation.",
    "The amount of a consent dividend shall be considered, for purposes of this title—",
    "as distributed in money by the corporation to the shareholder on the last day of the taxable year of the corporation, and",
    "as contributed to the capital of the corporation by the shareholder on such day.",
    "If a distribution by a corporation consists in part of consent dividends and in part of money or other property, the entire amount specified in the consents and the amount of such money or other property shall be considered together for purposes of applying this title.",
    "In the case of a consent dividend which, if paid in money would be subject to the provisions of section 1441 (relating to withholding of tax on nonresident aliens) or section 1442 (relating to withholding of tax on foreign corporations), this section shall not apply unless the consent is accompanied by money, or such other medium of payment as the Secretary may by regulations authorize, in an amount equal to the amount that would be required to be deducted and withheld under sections 1441 or 1442 if the consent dividend had been, on the last day of the taxable year of the corporation, paid to the shareholder in money as a dividend. The amount accompanying the consent shall be credited against the tax imposed by this subtitle on the shareholder.",
    "Consent stock, for purposes of this section, means the class or classes of stock entitled, after the payment of preferred dividends, to a share in the distribution (other than in complete or partial liquidation) within the taxable year of all the remaining earnings and profits, which share constitutes the same proportion of such distribution regardless of the amount of such distribution.",
    "Preferred dividends, for purposes of this section, means a distribution (other than in complete or partial liquidation), limited in amount, which must be made on any class of stock before a further distribution (other than in complete or partial liquidation) of earnings and profits may be made within the taxable year."]
  -- US:547
  | .relief547 =>
    ["If a determination (as defined in subsection (c)) with respect to a taxpayer establishes liability for personal holding company tax imposed by section 541 (or by a corresponding provision of a prior income tax law) for any taxable year, a deduction shall be allowed to the taxpayer for the amount of deficiency dividends (as defined in subsection (d)) for the purpose of determining the personal holding company tax for such year, but not for the purpose of determining interest, additional amounts, or assessable penalties computed with respect to such personal holding company tax.",
    "The deficiency dividend deduction shall be allowed as of the date the claim for the deficiency dividend deduction is filed.",
    "If the allowance of a deficiency dividend deduction results in an overpayment of personal holding company tax for any taxable year, credit or refund with respect to such overpayment shall be made as if on the date of the determination 2 years remained before the expiration of the period of limitation on the filing of claim for refund for the taxable year to which the overpayment relates. No interest shall be allowed on a credit or refund arising from the application of this section.",
    "For purposes of this section, the term “determination” means—",
    "a decision by the Tax Court or a judgment, decree, or other order by any court of competent jurisdiction, which has become final;",
    "a closing agreement made under section 7121; or",
    "under regulations prescribed by the Secretary, an agreement signed by the Secretary and by, or on behalf of, the taxpayer relating to the liability of such taxpayer for personal holding company tax.",
    "For purposes of this section, the term “deficiency dividends” means the amount of the dividends paid by the corporation on or after the date of the determination and before filing claim under subsection (e), which would have been includible in the computation of the deduction for dividends paid under section 561 for the taxable year with respect to which the liability for personal holding company tax exists, if distributed during such taxable year. No dividends shall be considered as deficiency dividends for purposes of subsection (a) unless distributed within 90 days after the determination.",
    "Deficiency dividends paid in any taxable year (to the extent of the portion thereof taken into account under subsection (a) in determining personal holding company tax) shall not be included in the amount of dividends paid for such year for purposes of computing the dividends paid deduction for such year and succeeding years.",
    "Deficiency dividends paid in any taxable year (to the extent of the portion thereof taken into account under subsection (a) in determining personal holding company tax) shall not be allowed for purposes of section 563(b) in the computation of the dividends paid deduction for the taxable year preceding the taxable year in which paid.",
    "No deficiency dividend deduction shall be allowed under subsection (a) unless (under regulations prescribed by the Secretary) claim therefor is filed within 120 days after the determination.",
    "If the corporation files a claim, as provided in subsection (e), the running of the statute of limitations provided in section 6501 on the making of assessments, and the bringing of distraint or a proceeding in court for collection, in respect of the deficiency and all interest, additional amounts, or assessable penalties, shall be suspended for a period of 2 years after the date of the determination.",
    "In the case of any deficiency with respect to the tax imposed by section 541 established by a determination under this section—",
    "the collection of the deficiency and all interest, additional amounts, and assessable penalties shall, except in cases of jeopardy, be stayed until the expiration of 120 days after the date of the determination, and",
    "if claim for deficiency dividend deduction is filed under subsection (e), the collection of such part of the deficiency as is not reduced by the deduction for deficiency dividends provided in subsection (a) shall be stayed until the date the claim is disallowed (in whole or in part) and if disallowed in part collection shall be made only with respect to the part disallowed.",
    "No distraint or proceeding in court shall be begun for the collection of an amount the collection of which is stayed under subparagraph (A) or (B) during the period for which the collection of such amount is stayed.",
    "No deficiency dividend deduction shall be allowed under subsection (a) if the determination contains a finding that any part of the deficiency is due to fraud with intent to evade tax, or to wilful failure to file an income tax return within the time prescribed by law or prescribed by the Secretary in pursuance of law."]
  -- US:535
  | .taxable535 =>
    ["For purposes of this subtitle, the term “accumulated taxable income” means the taxable income, adjusted in the manner provided in subsection (b), minus the sum of the dividends paid deduction (as defined in section 561) and the accumulated earnings credit (as defined in subsection (c)).",
    "For purposes of subsection (a), taxable income shall be adjusted as follows:",
    "There shall be allowed as a deduction Federal income and excess profits taxes and income, war profits, and excess profits taxes of foreign countries and possessions of the United States (to the extent not allowable as a deduction under section 275(a)(4)), accrued during the taxable year or deemed to be paid by a domestic corporation under section 960 for the taxable year, but not including the accumulated earnings tax imposed by section 531 or the personal holding company tax imposed by section 541.",
    "The deduction for charitable contributions provided under section 170 shall be allowed without regard to section 170(b)(2).",
    "The special deductions for corporations provided in part VIII (except section 248) of subchapter B (section 241 and following, relating to the deduction for dividends received by corporations, etc.) shall not be allowed.",
    "The net operating loss deduction provided in section 172 shall not be allowed.",
    "Except as provided in subparagraph (B), there shall be allowed as a deduction an amount equal to the net capital loss for the taxable year (determined without regard to paragraph (7)(A)).",
    "The aggregate amount allowable as a deduction under subparagraph (A) for any taxable year shall be reduced by the lesser of—",
    "the nonrecaptured capital gains deductions, or",
    "the amount of the accumulated earnings and profits of the corporation as of the close of the preceding taxable year.",
    "For purposes of subparagraph (B), the term “nonrecaptured capital gains deductions” means the excess of—",
    "the aggregate amount allowable as a deduction under paragraph (6) for preceding taxable years beginning after July 18, 1984 , over",
    "the aggregate of the reductions under subparagraph (B) for preceding taxable years.",
    "There shall be allowed as a deduction—",
    "the net capital gain for the taxable year (determined with the application of paragraph (7)), reduced by",
    "the taxes attributable to such net capital gain.",
    "For purposes of subparagraph (A), the taxes attributable to the net capital gain shall be an amount equal to the difference between—",
    "the taxes imposed by this subtitle (except the tax imposed by this part) for the taxable year, and",
    "such taxes computed for such year without including in taxable income the net capital gain for the taxable year (determined without the application of paragraph (7)).",
    "The net capital loss for any taxable year shall be treated as a short-term capital loss in the next taxable year.",
    "No allowance shall be made for the capital loss carryback or carryforward provided in section 1212.",
    "In the case of a mere holding or investment company—",
    "Paragraphs (5) and (7)(A) shall not apply.",
    "There shall be allowed as a deduction the net short-term capital gain for the taxable year to the extent such gain does not exceed the amount of any capital loss carryover to such taxable year under section 1212 (determined without regard to paragraph (7)(B)).",
    "For purposes of subchapter C, the accumulated earnings and profits at any time shall not be less than they would be if this subsection had applied to the computation of earnings and profits for all taxable years beginning after July 18, 1984 .",
    "In the case of a foreign corporation, paragraph (6) shall be applied by taking into account only gains and losses which are effectively connected with the conduct of a trade or business within the United States and are not exempt from tax under treaty.",
    "There shall be allowed as a deduction the amount of the corporation’s income for the taxable year which is included in the gross income of a United States shareholder under section 951(a). In the case of any corporation the accumulated taxable income of which would (but for this sentence) be determined without allowance of any deductions, the deduction under this paragraph shall be allowed and shall be appropriately adjusted to take into account any deductions which reduced such inclusion.",
    "For purposes of subsection (a), in the case of a corporation other than a mere holding or investment company the accumulated earnings credit is (A) an amount equal to such part of the earnings and profits for the taxable year as are retained for the reasonable needs of the business, minus (B) the deduction allowed by subsection (b)(6). For purposes of this paragraph, the amount of the earnings and profits for the taxable year which are retained is the amount by which the earnings and profits for the taxable year exceed the dividends paid deduction (as defined in section 561) for such year.",
    "The credit allowable under paragraph (1) shall in no case be less than the amount by which $250,000 exceeds the accumulated earnings and profits of the corporation at the close of the preceding taxable year.",
    "In the case of a corporation the principal function of which is the performance of services in the field of health, law, engineering, architecture, accounting, actuarial science, performing arts, or consulting, subparagraph (A) shall be applied by substituting “$150,000” for “$250,000”.",
    "In the case of a corporation which is a mere holding or investment company, the accumulated earnings credit is the amount (if any) by which $250,000 exceeds the accumulated earnings and profits of the corporation at the close of the preceding taxable year.",
    "For purposes of paragraphs (2) and (3), the accumulated earnings and profits at the close of the preceding taxable year shall be reduced by the dividends which under section 563(a) (relating to dividends paid after the close of the taxable year) are considered as paid during such taxable year.",
    "For limitation on credit provided in paragraph (2) or (3) in the case of certain controlled corporations, see section 1561.",
    "For purposes of this part, if 10 percent or more of the earnings and profits of any foreign corporation for any taxable year—",
    "is derived from sources within the United States, or",
    "is effectively connected with the conduct of a trade or business within the United States,",
    "any distribution out of such earnings and profits (and any interest payment) received (directly or through 1 or more other entities) by a United States-owned foreign corporation shall be treated as derived by such corporation from sources within the United States.",
    "The term “United States-owned foreign corporation” has the meaning given to such term by section 904(h)(6)."]
  -- US:545
  | .taxable545 =>
    ["For purposes of this part, the term “undistributed personal holding company income” means the taxable income of a personal holding company adjusted in the manner provided in subsections (b), (c), and (d), minus the dividends paid deduction as defined in section 561. In the case of a personal holding company which is a foreign corporation, not more than 10 percent in value of the outstanding stock of which is owned (within the meaning of section 958(a)) during the last half of the taxable year by United States persons, the term “undistributed personal holding company income” means the amount determined by multiplying the undistributed personal holding company income (determined without regard to this sentence) by the percentage in value of its outstanding stock which is the greatest percentage in value of its outstanding stock so owned by United States persons on any one day during such period.",
    "For the purposes of subsection (a), the taxable income shall be adjusted as follows:",
    "There shall be allowed as a deduction Federal income and excess profits taxes and income, war profits and excess profits taxes of foreign countries and possessions of the United States (to the extent not allowable as a deduction under section 275(a)(4)), accrued during the taxable year or deemed to be paid by a domestic corporation under section 960 for the taxable year, but not including the accumulated earnings tax imposed by section 531 or the personal holding company tax imposed by section 541.",
    "The deduction for charitable contributions provided under section 170 shall be allowed, but in computing such deduction the limitations in section 170(b)(1)(A), (B), (D), and (E) shall apply, and section 170(b)(2) and (d)(1) shall not apply. For purposes of this paragraph, the term “contribution base” when used in section 170(b)(1) means the taxable income computed with the adjustments (other than the 10-percent limitation) provided in section 170(b)(2) and (d)(1) and without deduction of the amount disallowed under paragraph (6) of this subsection.",
    "The special deductions for corporations provided in part VIII (except section 248) of subchapter B (section 241 and following, relating to the deduction for dividends received by corporations, etc.) shall not be allowed.",
    "The net operating loss deduction provided in section 172 shall not be allowed, but there shall be allowed as a deduction the amount of the net operating loss (as defined in section 172(c)) for the preceding taxable year computed without the deductions provided in part VIII (except section 248) of subchapter B.",
    "There shall be allowed as a deduction the net capital gain for the taxable year, minus the taxes imposed by this subtitle attributable to such net capital gain. The taxes attributable to such net capital gain shall be an amount equal to the difference between—",
    "the taxes imposed by this subtitle (except the tax imposed by this part) for such year, and",
    "such taxes computed for such year without including such excess in taxable income.",
    "The aggregate of the deductions allowed under section 162 (relating to trade or business expenses) and section 167 (relating to depreciation), which are allocable to the operation and maintenance of property owned or operated by the corporation, shall be allowed only in an amount equal to the rent or other compensation received for the use of, or the right to use, the property, unless it is established (under regulations prescribed by the Secretary) to the satisfaction of the Secretary—",
    "that the rent or other compensation received was the highest obtainable, or, if none was received, that none was obtainable;",
    "that the property was held in the course of a business carried on bona fide for profit; and",
    "either that there was reasonable expectation that the operation of the property would result in a profit, or that the property was necessary to the conduct of the business.",
    "In the case of a foreign corporation, paragraph (5) shall be applied by taking into account only gains and losses which are effectively connected with the conduct of a trade or business within the United States and are not exempt from tax under treaty.",
    "In the case of a foreign corporation all of the outstanding stock of which during the last half of the taxable year is owned by nonresident alien individuals (whether directly or indirectly through foreign estates, foreign trusts, foreign partnerships, or other foreign corporations), the taxable income for purposes of subsection (a) shall be the income which constitutes personal holding company income under section 543(a)(7), reduced by the deductions attributable to such income, and adjusted, with respect to such income, in the manner provided in subsection (b)."]
  -- US:543
  | .character543 =>
    ["For purposes of this subtitle, the term “personal holding company income” means the portion of the adjusted ordinary gross income which consists of:",
    "Dividends, interest, royalties (other than mineral, oil, or gas royalties or copyright royalties), and annuities. This paragraph shall not apply to—",
    "interest constituting rent (as defined in subsection (b)(3)),",
    "interest on amounts set aside in a reserve fund under chapter 533 or 535 of title 46, United States Code,",
    "dividends received by a United States shareholder (as defined in section 951(b)) from a controlled foreign corporation (as defined in section 957(a)),",
    "active business computer software royalties (within the meaning of subsection (d)), and",
    "interest received by a broker or dealer (within the meaning of section 3(a)(4) or (5) of the Securities and Exchange Act of 1934) in connection with—",
    "any securities or money market instruments held as property described in section 1221(a)(1),",
    "margin accounts, or",
    "any financing for a customer secured by securities or money market instruments.",
    "The adjusted income from rents; except that such adjusted income shall not be included if—",
    "such adjusted income constitutes 50 percent or more of the adjusted ordinary gross income, and",
    "the sum of—",
    "the dividends paid during the taxable year (determined under section 562),",
    "the dividends considered as paid on the last day of the taxable year under section 563(c) (as limited by the second sentence of section 563(b)), and",
    "the consent dividends for the taxable year (determined under section 565),",
    "equals or exceeds the amount, if any, by which the personal holding company income for the taxable year (computed without regard to this paragraph and paragraph (6), and computed by including as personal holding company income copyright royalties and the adjusted income from mineral, oil, and gas royalties) exceeds 10 percent of the ordinary gross income.",
    "The adjusted income from mineral, oil, and gas royalties; except that such adjusted income shall not be included if—",
    "such adjusted income constitutes 50 percent or more of the adjusted ordinary gross income,",
    "the personal holding company income for the taxable year (computed without regard to this paragraph, and computed by including as personal holding company income copyright royalties and the adjusted income from rents) is not more than 10 percent of the ordinary gross income, and",
    "the sum of the deductions which are allowable under section 162 (relating to trade or business expenses) other than—",
    "deductions for compensation for personal services rendered by the shareholders, and",
    "deductions which are specifically allowable under sections other than section 162,",
    "equals or exceeds 15 percent of the adjusted ordinary gross income.",
    "Copyright royalties; except that copyright royalties shall not be included if—",
    "such royalties (exclusive of royalties received for the use of, or right to use, copyrights or interests in copyrights on works created in whole, or in part, by any shareholder) constitute 50 percent or more of the ordinary gross income,",
    "the personal holding company income for the taxable year computed—",
    "without regard to copyright royalties, other than royalties received for the use of, or right to use, copyrights or interests in copyrights in works created in whole, or in part, by any shareholder owning more than 10 percent of the total outstanding capital stock of the corporation,",
    "without regard to dividends from any corporation in which the taxpayer owns at least 50 percent of all classes of stock entitled to vote and at least 50 percent of the total value of all classes of stock and which corporation meets the requirements of this subparagraph and subparagraphs (A) and (C), and",
    "by including as personal holding company income the adjusted income from rents and the adjusted income from mineral, oil, and gas royalties,",
    "is not more than 10 percent of the ordinary gross income, and",
    "the sum of the deductions which are properly allocable to such royalties and which are allowable under section 162, other than—",
    "deductions for compensation for personal services rendered by the shareholders,",
    "deductions for royalties paid or accrued, and",
    "deductions which are specifically allowable under sections other than section 162,",
    "equals or exceeds 25 percent of the amount by which the ordinary gross income exceeds the sum of the royalties paid or accrued and the amounts allowable as deductions under section 167 (relating to depreciation) with respect to copyright royalties.",
    "For purposes of this subsection, the term “copyright royalties” means compensation, however designated, for the use of, or the right to use, copyrights in works protected by copyright issued under title 17 of the United States Code and to which copyright protection is also extended by the laws of any country other than the United States of America by virtue of any international treaty, convention, or agreement, or interests in any such copyrighted works, and includes payments from any person for performing rights in any such copyrighted work and payments (other than produced film rents as defined in paragraph (5)(B)) received for the use of, or right to use, films. For purposes of this paragraph, the term “shareholder” shall include any person who owns stock within the meaning of section 544. This paragraph shall not apply to active business computer software royalties.",
    "Produced film rents; except that such rents shall not be included if such rents constitute 50 percent or more of the ordinary gross income.",
    "For purposes of this section, the term “produced film rents” means payments received with respect to an interest in a film for the use of, or right to use, such film, but only to the extent that such interest was acquired before substantial completion of production of such film. In the case of a producer who actively participates in the production of the film, such term includes an interest in the proceeds or profits from the film, but only to the extent such interest is attributable to such active participation.",
    "Amounts received as compensation (however designated and from whomever received) for the use of, or the right to use, tangible property of the corporation in any case where, at any time during the taxable year, 25 percent or more in value of the outstanding stock of the corporation is owned, directly or indirectly, by or for an individual entitled to the use of the property (whether such right is obtained directly from the corporation or by means of a sublease or other arrangement).",
    "Subparagraph (A) shall apply only to a corporation which has personal holding company income in excess of 10 percent of its ordinary gross income.",
    "For purposes of the limitation in subparagraph (B), personal holding company income shall be computed—",
    "without regard to subparagraph (A) or paragraph (2),",
    "by excluding amounts received as compensation for the use of (or right to use) intangible property (other than mineral, oil, or gas royalties or copyright royalties) if a substantial part of the tangible property used in connection with such intangible property is owned by the corporation and all such tangible and intangible property is used in the active conduct of a trade or business by an individual or individuals described in subparagraph (A), and",
    "by including copyright royalties and adjusted income from mineral, oil, and gas royalties.",
    "Amounts received under a contract under which the corporation is to furnish personal services; if some person other than the corporation has the right to designate (by name or by description) the individual who is to perform the services, or if the individual who is to perform the services is designated (by name or by description) in the contract; and",
    "amounts received from the sale or other disposition of such a contract.",
    "This paragraph shall apply with respect to amounts received for services under a particular contract only if at some time during the taxable year 25 percent or more in value of the outstanding stock of the corporation is owned, directly or indirectly, by or for the individual who has performed, is to perform, or may be designated (by name or by description) as the one to perform, such services.",
    "Amounts includible in computing the taxable income of the corporation under part I of subchapter J (sec. 641 and following, relating to estates, trusts, and beneficiaries).",
    "For purposes of this part—",
    "The term “ordinary gross income” means the gross income determined by excluding—",
    "all gains from the sale or other disposition of capital assets, and",
    "all gains (other than those referred to in subparagraph (A)) from the sale or other disposition of property described in section 1231(b).",
    "The term “adjusted ordinary gross income” means the ordinary gross income adjusted as follows:",
    "From the gross income from rents (as defined in the second sentence of paragraph (3) of this subsection) subtract the amount allowable as deductions for—",
    "exhaustion, wear and tear, obsolescence, and amortization of property other than tangible personal property which is not customarily retained by any one lessee for more than three years,",
    "property taxes,",
    "interest, and",
    "rent,",
    "to the extent allocable, under regulations prescribed by the Secretary, to such gross income from rents. The amount subtracted under this subparagraph shall not exceed such gross income from rents.",
    "From the gross income from mineral, oil, and gas royalties described in paragraph (4), and from the gross income from working interests in an oil or gas well, subtract the amount allowable as deductions for—",
    "exhaustion, wear and tear, obsolescence, amortization, and depletion,",
    "property and severance taxes,",
    "interest, and",
    "rent,",
    "to the extent allocable, under regulations prescribed by the Secretary, to such gross income from royalties or such gross income from working interests in oil or gas wells. The amount subtracted under this subparagraph with respect to royalties shall not exceed the gross income from such royalties, and the amount subtracted under this subparagraph with respect to working interests shall not exceed the gross income from such working interests.",
    "There shall be excluded—",
    "interest received on a direct obligation of the United States held for sale to customers in the ordinary course of trade or business by a regular dealer who is making a primary market in such obligations, and",
    "interest on a condemnation award, a judgment, and a tax refund.",
    "From the gross income consisting of compensation described in subparagraph (D) of paragraph (3) subtract the amount allowable as deductions for the items described in clauses (i), (ii), (iii), and (iv) of subparagraph (A) to the extent allocable, under regulations prescribed by the Secretary, to such gross income. The amount subtracted under this subparagraph shall not exceed such gross income.",
    "The term “adjusted income from rents” means the gross income from rents, reduced by the amount subtracted under paragraph (2)(A) of this subsection. For purposes of the preceding sentence, the term “rents” means compensation, however designated, for the use of, or right to use, property, and the interest on debts owed to the corporation, to the extent such debts represent the price for which real property held primarily for sale to customers in the ordinary course of its trade or business was sold or exchanged by the corporation; but such term does not include—",
    "amounts constituting personal holding company income under subsection (a)(6),",
    "copyright royalties (as defined in subsection (a)(4)),",
    "produced film rents (as defined in subsection (a)(5)(B)),",
    "compensation, however designated, for the use of, or the right to use, any tangible personal property manufactured or produced by the taxpayer, if during the taxable year the taxpayer is engaged in substantial manufacturing or production of tangible personal property of the same type, or",
    "active business computer software royalties (as defined in subsection (d)).",
    "The term “adjusted income from mineral, oil, and gas royalties” means the gross income from mineral, oil, and gas royalties (including production payments and overriding royalties), reduced by the amount subtracted under paragraph (2)(B) of this subsection in respect of such royalties.",
    "In the case of an insurance company other than a life insurance company, the term “gross income” as used in this part means the gross income, as defined in section 832(b)(1), increased by the amount of losses incurred, as defined in section 832(b)(5), and the amount of expenses incurred, as defined in section 832(b)(6), and decreased by the amount deductible under section 832(c)(7) (relating to tax-free interest).",
    "For purposes of this section, the term “active business computer software royalties” means any royalties—",
    "received by any corporation during the taxable year in connection with the licensing of computer software, and",
    "with respect to which the requirements of paragraphs (2), (3), (4), and (5) are met.",
    "The requirements of this paragraph are met if the royalties described in paragraph (1)—",
    "are received by a corporation engaged in the active conduct of the trade or business of developing, manufacturing, or producing computer software, and",
    "are attributable to computer software which—",
    "is developed, manufactured, or produced by such corporation (or its predecessor) in connection with the trade or business described in subparagraph (A), or",
    "is directly related to such trade or business.",
    "The requirements of this paragraph are met if the royalties described in paragraph (1) constitute at least 50 percent of the ordinary gross income of the corporation for the taxable year.",
    "The requirements of this paragraph are met if—",
    "the sum of the deductions allowable to the corporation under sections 162, 174, 174A, and 195 for the taxable year which are properly allocable to the trade or business described in paragraph (2) equals or exceeds 25 percent of the ordinary gross income of such corporation for such taxable year, or",
    "the average of such deductions for the 5-taxable year period ending with such taxable year equals or exceeds 25 percent of the average ordinary gross income of such corporation for such period.",
    "If a corporation has not been in existence during the 5-taxable year period described in clause (ii), then the period of existence of such corporation shall be substituted for such 5-taxable year period.",
    "For purposes of subparagraph (A), a deduction shall not be treated as allowable under section 162 if it is specifically allowable under another section.",
    "For purposes of subparagraph (A), no deduction shall be taken into account with respect to compensation for personal services rendered by the 5 individual shareholders holding the largest percentage (by value) of the outstanding stock of the corporation. For purposes of the preceding sentence—",
    "individuals holding less than 5 percent (by value) of the stock of such corporation shall not be taken into account, and",
    "stock deemed to be owned by a shareholder solely by attribution from a partner under section 544(a)(2) shall be disregarded.",
    "The requirements of this paragraph are met if the sum of—",
    "the dividends paid during the taxable year (determined under section 562),",
    "the dividends considered as paid on the last day of the taxable year under section 563(c) (as limited by the second sentence of section 563(b)), and",
    "the consent dividends for the taxable year (determined under section 565),",
    "equals or exceeds the amount, if any, by which the personal holding company income for the taxable year exceeds 10 percent of the ordinary gross income of such corporation for such taxable year.",
    "For purposes of this paragraph, personal holding company income shall be computed—",
    "without regard to amounts described in subsection (a)(1)(C),",
    "without regard to interest income during any taxable year—",
    "which is in the 5-taxable year period beginning with the later of the 1st taxable year of the corporation or the 1st taxable year in which the corporation conducted the trade or business described in paragraph (2)(A), and",
    "during which the corporation meets the requirements of paragraphs (2), (3), and (4), and",
    "by including adjusted income from rents and adjusted income from mineral, oil, and gas royalties (within the meaning of paragraphs (2) and (3) of subsection (a)).",
    "In any case in which—",
    "the taxpayer receives royalties in connection with the licensing of computer software, and",
    "another corporation which is a member of the same affiliated group as the taxpayer meets the requirements of paragraphs (2), (3), (4), and (5) with respect to such computer software,",
    "the taxpayer shall be treated as having met such requirements.",
    "For purposes of this paragraph, the term “affiliated group” has the meaning given such term by section 1504(a)."]
  -- US:245
  | .source245 =>
    ["In the case of dividends received by a corporation from a qualified 10-percent owned foreign corporation, there shall be allowed as a deduction an amount equal to the percent (specified in section 243 for the taxable year) of the U.S.-source portion of such dividends.",
    "For purposes of this subsection, the term “qualified 10-percent owned foreign corporation” means any foreign corporation (other than a passive foreign investment company) if at least 10 percent of the stock of such corporation (by vote and value) is owned by the taxpayer.",
    "For purposes of this subsection, the U.S.-source portion of any dividend is an amount which bears the same ratio to such dividend as—",
    "the post-1986 undistributed U.S. earnings, bears to",
    "the total post-1986 undistributed earnings.",
    "The term “post-1986 undistributed earnings” means the amount of the earnings and profits of the foreign corporation (computed in accordance with sections 964(a) and 986) accumulated in taxable years beginning after December 31, 1986 —",
    "as of the close of the taxable year of the foreign corporation in which the dividend is distributed, and",
    "without diminution by reason of dividends distributed during such taxable year.",
    "For purposes of this subsection, the term “post-1986 undistributed U.S. earnings” means the portion of the post-1986 undistributed earnings which is attributable to—",
    "income of the qualified 10-percent owned foreign corporation which is effectively connected with the conduct of a trade or business within the United States and subject to tax under this chapter, or",
    "any dividend received (directly or through a wholly owned foreign corporation) from a domestic corporation at least 80 percent of the stock of which (by vote and value) is owned (directly or through such wholly owned foreign corporation) by the qualified 10-percent owned foreign corporation.",
    "If the 1st day on which the requirements of paragraph (2) are met with respect to any foreign corporation is in a taxable year of such corporation beginning after December 31, 1986 , the post-1986 undistributed earnings and the post-1986 undistributed U.S. earnings of such corporation shall be determined by only taking into account periods beginning on and after the 1st day of the 1st taxable year in which such requirements are met.",
    "Earnings and profits of any qualified 10-percent owned foreign corporation for any taxable year shall not be taken into account under this subsection if the deduction provided by subsection (b) would be allowable with respect to dividends paid out of such earnings and profits.",
    "No credit shall be allowed under section 901 for any taxes paid or accrued (or treated as paid or accrued) with respect to the United States-source portion of any dividend received by a corporation from a qualified 10-percent-owned foreign corporation.",
    "For purposes of section 904, the U.S.-source portion of any dividend received by a corporation from a qualified 10-percent owned foreign corporation shall be treated as from sources in the United States.",
    "If—",
    "any portion of a dividend received by a corporation from a qualified 10-percent-owned foreign corporation would be treated as from sources in the United States under paragraph (9),",
    "under a treaty obligation of the United States (applied without regard to this subsection), such portion would be treated as arising from sources outside the United States, and",
    "the taxpayer chooses the benefits of this paragraph,",
    "this subsection shall not apply to such dividend (but subsections (a), (b), and (c) of section 904 and sections 907 and 960 shall be applied separately with respect to such portion of such dividend).",
    "For purposes of this subsection, the term “dividend” does not include any amount treated as a dividend under section 1248.",
    "Regulated investment companies and real estate investment trusts shall not be treated as domestic corporations for purposes of paragraph (5)(B).",
    "In the case of dividends described in paragraph (2) received from a foreign corporation by a domestic corporation which, for its taxable year in which such dividends are received, owns (directly or indirectly) all of the outstanding stock of such foreign corporation, there shall be allowed as a deduction (in lieu of the deduction provided by subsection (a)) an amount equal to 100 percent of such dividends.",
    "Paragraph (1) shall apply only to dividends which are paid out of the earnings and profits of a foreign corporation for a taxable year during which—",
    "all of its outstanding stock is owned (directly or indirectly) by the domestic corporation to which such dividends are paid; and",
    "all of its gross income from all sources is effectively connected with the conduct of a trade or business within the United States.",
    "Paragraph (1) shall not apply to any dividends if an election under section 1562 is effective for either—",
    "the taxable year of the domestic corporation in which such dividends are received, or",
    "the taxable year of the foreign corporation out of the earnings and profits of which such dividends are paid.",
    "In the case of a domestic corporation, there shall be allowed as a deduction an amount equal to—",
    "100 percent of any dividend received from another corporation which is distributed out of earnings and profits attributable to foreign trade income for a period during which such other corporation was a FSC, and",
    "50 percent (65 percent in the case of dividends from a 20-percent owned corporation as defined in section 243(c)(2)) of any dividend received from another corporation which is distributed out of earnings and profits attributable to effectively connected income received or accrued by such other corporation while such other corporation was a FSC.",
    "Paragraph (1) shall not apply to any dividend which is distributed out of earnings and profits attributable to foreign trade income which—",
    "is section 923(a)(2) nonexempt income (within the meaning of section 927(d)(6)), or",
    "would not, but for section 923(a)(4), be treated as exempt foreign trade income.",
    "No deduction shall be allowable under subsection (a) or (b) with respect to any dividend which is distributed out of earnings and profits of a corporation accumulated while such corporation was a FSC.",
    "For purposes of this subsection—",
    "The terms “foreign trade income” and “exempt foreign trade income” have the respective meanings given such terms by section 923.",
    "The term “effectively connected income” means any income which is effectively connected (or treated as effectively connected) with the conduct of a trade or business in the United States and is subject to tax under this chapter. Such term shall not include any foreign trade income.",
    "The term “FSC” has the meaning given such term by section 922.",
    "Any reference in this subsection to section 922, 923, or 927 shall be treated as a reference to such section as in effect before its repeal by the FSC Repeal and Extraterritorial Income Exclusion Act of 2000."]
  -- US:245A
  | .abroad245a =>
    ["In the case of any dividend received from a specified 10-percent owned foreign corporation by a domestic corporation which is a United States shareholder with respect to such foreign corporation, there shall be allowed as a deduction an amount equal to the foreign-source portion of such dividend.",
    "For purposes of this section—",
    "The term “specified 10-percent owned foreign corporation” means any foreign corporation with respect to which any domestic corporation is a United States shareholder with respect to such corporation.",
    "Such term shall not include any corporation which is a passive foreign investment company (as defined in section 1297) with respect to the shareholder and which is not a controlled foreign corporation.",
    "For purposes of this section—",
    "The foreign-source portion of any dividend from a specified 10-percent owned foreign corporation is an amount which bears the same ratio to such dividend as—",
    "the undistributed foreign earnings of the specified 10-percent owned foreign corporation, bears to",
    "the total undistributed earnings of such foreign corporation.",
    "The term “undistributed earnings” means the amount of the earnings and profits of the specified 10-percent owned foreign corporation (computed in accordance with sections 964(a) and 986)—",
    "as of the close of the taxable year of the specified 10-percent owned foreign corporation in which the dividend is distributed, and",
    "without diminution by reason of dividends distributed during such taxable year.",
    "The term “undistributed foreign earnings” means the portion of the undistributed earnings which is attributable to neither—",
    "income described in subparagraph (A) of section 245(a)(5), nor",
    "dividends described in subparagraph (B) of such section (determined without regard to section 245(a)(12)).",
    "No credit shall be allowed under section 901 for any taxes paid or accrued (or treated as paid or accrued) with respect to any dividend for which a deduction is allowed under this section.",
    "No deduction shall be allowed under this chapter for any tax for which credit is not allowable under section 901 by reason of paragraph (1) (determined by treating the taxpayer as having elected the benefits of subpart A of part III of subchapter N).",
    "Subsection (a) shall not apply to any dividend received by a United States shareholder from a controlled foreign corporation if the dividend is a hybrid dividend.",
    "If a controlled foreign corporation with respect to which a domestic corporation is a United States shareholder receives a hybrid dividend from any other controlled foreign corporation with respect to which such domestic corporation is also a United States shareholder, then, notwithstanding any other provision of this title—",
    "the hybrid dividend shall be treated for purposes of section 951(a)(1)(A) as subpart F income of the receiving controlled foreign corporation for the taxable year of the controlled foreign corporation in which the dividend was received, and",
    "the United States shareholder shall include in gross income an amount equal to the shareholder’s pro rata share (determined in the same manner as under section 951(a)(2)) of the subpart F income described in subparagraph (A).",
    "The rules of subsection (d) shall apply to any hybrid dividend received by, or any amount included under paragraph (2) in the gross income of, a United States shareholder.",
    "The term “hybrid dividend” means an amount received from a controlled foreign corporation—",
    "for which a deduction would be allowed under subsection (a) but for this subsection, and",
    "for which the controlled foreign corporation received a deduction (or other tax benefit) with respect to any income, war profits, or excess profits taxes imposed by any foreign country or possession of the United States.",
    "Any amount which is treated as a dividend under section 1291(d)(2)(B) shall not be treated as a dividend for purposes of this section.",
    "The Secretary shall prescribe such regulations or other guidance as may be necessary or appropriate to carry out the provisions of this section, including regulations for the treatment of United States shareholders owning stock of a specified 10 percent 1 1 So in original. Probably should be “10-percent”. owned foreign corporation through a partnership."]
  -- US:246
  | .allowed246 =>
    ["The deductions allowed by sections 243 1 1 So in original. Probably should be followed by a comma. 245, and 245A shall not apply to any dividend from a corporation which, for the taxable year of the corporation in which the distribution is made, or for the next preceding taxable year of the corporation, is a corporation exempt from tax under section 501 (relating to certain charitable, etc., organizations) or section 521 (relating to farmers’ cooperative associations).",
    "In the case of any dividend paid by any FHLB out of earnings and profits of the FHLB for the taxable year in which such dividend was paid, paragraph (1) shall not apply to that portion of such dividend which bears the same ratio to the total dividend as—",
    "the dividends received by the FHLB from the FHLMC during such taxable year, bears to",
    "the total earnings and profits of the FHLB for such taxable year.",
    "In the case of any dividend which is paid out of any accumulated earnings and profits of any FHLB, paragraph (1) shall not apply to that portion of the dividend which bears the same ratio to the total dividend as—",
    "the amount of dividends received by such FHLB from the FHLMC which are out of earnings and profits of the FHLMC—",
    "for taxable years ending after December 31, 1984 , and",
    "which were not previously treated as distributed under subparagraph (A) or this subparagraph, bears to",
    "the total accumulated earnings and profits of the FHLB as of the time such dividend is paid.",
    "For purposes of clause (ii), the accumulated earnings and profits of the FHLB as of January 1, 1985 , shall be treated as equal to its retained earnings as of such date.",
    "To the extent that paragraph (1) does not apply to any dividend by reason of subparagraph (A) or (B) of this paragraph, the requirement contained in section 243(a) that the corporation paying the dividend be subject to taxation under this chapter shall not apply.",
    "For purposes of this paragraph—",
    "The term “FHLB” means any Federal Home Loan Bank.",
    "The term “FHLMC” means the Federal Home Loan Mortgage Corporation.",
    "The taxable year of an FHLB shall, except as provided in regulations prescribed by the Secretary, be treated as the calendar year.",
    "The earnings and profits of any FHLB for any taxable year shall be treated as equal to the sum of—",
    "any dividends received by the FHLB from the FHLMC during such taxable year, and",
    "the total earnings and profits (determined without regard to dividends described in subclause (I)) of the FHLB as reported in its annual financial statement prepared in accordance with section 20 of the Federal Home Loan Bank Act ( 12 U.S.C. 1440 ).",
    "Except as provided in paragraph (2), the aggregate amount of the deductions allowed by section 243(a)(1), subsection 2 2 So in original. (a) and 2 (b) of section 245, and section 250 shall not exceed the percentage determined under paragraph (3) of the taxable income computed without regard to the deductions allowed by sections 172, 199A, 243(a)(1), subsection 2 (a) and 2 (b) of section 245, and 250, without regard to any adjustment under section 1059, and without regard to any capital loss carryback to the taxable year under section 1212(a)(1).",
    "Paragraph (1) shall not apply for any taxable year for which there is a net operating loss (as determined under section 172).",
    "The provisions of paragraph (1) shall be applied—",
    "first separately with respect to dividends from 20-percent owned corporations (as defined in section 243(c)(2)) and the percentage determined under this paragraph shall be 65 percent, and",
    "then separately with respect to dividends not from 20-percent owned corporations and the percentage determined under this paragraph shall be 50 percent and the taxable income shall be reduced by the aggregate amount of dividends from 20-percent owned corporations (as so defined).",
    "No deduction shall be allowed under section 243 1 245, or 245A, in respect of any dividend on any share of stock—",
    "which is held by the taxpayer for 45 days or less during the 91-day period beginning on the date which is 45 days before the date on which such share becomes ex-dividend with respect to such dividend, or",
    "to the extent that the taxpayer is under an obligation (whether pursuant to a short sale or otherwise) to make related payments with respect to positions in substantially similar or related property.",
    "In the case of stock having preference in dividends, if the taxpayer receives dividends with respect to such stock which are attributable to a period or periods aggregating in excess of 366 days, paragraph (1)(A) shall be applied—",
    "by substituting “90 days” for “45 days” each place it appears, and",
    "by substituting “181-day period” for “91-day period”.",
    "For purposes of this subsection, in determining the period for which the taxpayer has held any share of stock—",
    "the day of disposition, but not the day of acquisition, shall be taken into account, and",
    "paragraph (3) of section 1223 shall not apply.",
    "The holding periods determined for purposes of this subsection shall be appropriately reduced (in the manner provided in regulations prescribed by the Secretary) for any period (during such periods) in which—",
    "the taxpayer has an option to sell, is under a contractual obligation to sell, or has made (and not closed) a short sale of, substantially identical stock or securities,",
    "the taxpayer is the grantor of an option to buy substantially identical stock or securities, or",
    "under regulations prescribed by the Secretary, a taxpayer has diminished his risk of loss by holding 1 or more other positions with respect to substantially similar or related property.",
    "The preceding sentence shall not apply in the case of any qualified covered call (as defined in section 1092(c)(4) but without regard to the requirement that gain or loss with respect to the option not be ordinary income or loss), other than a qualified covered call option to which section 1092(f) applies.",
    "For purposes of section 245A—",
    "paragraph (1)(A) shall be applied—",
    "by substituting “365 days” for “45 days” each place it appears, and",
    "by substituting “731-day period” for “91-day period”, and",
    "paragraph (2) shall not apply.",
    "For purposes of applying paragraph (1) with respect to section 245A, the taxpayer shall be treated as holding the stock referred to in paragraph (1) for any period only if—",
    "the specified 10-percent owned foreign corporation referred to in section 245A(a) is a specified 10-percent owned foreign corporation at all times during such period, and",
    "the taxpayer is a United States shareholder with respect to such specified 10-percent owned foreign corporation at all times during such period.",
    "No deduction shall be allowed under section 243 in respect of a dividend from a corporation which is a DISC or former DISC (as defined in section 992(a)) to the extent such dividend is paid out of the corporation’s accumulated DISC income or previously taxed income, or is a deemed distribution pursuant to section 995(b)(1)."]
  -- US:246A
  | .funded246a =>
    ["In the case of any dividend on debt-financed portfolio stock, there shall be substituted for the percentage which (but for this subsection) would be used in determining the amount of the deduction allowable under section 243 or 245(a) a percentage equal to the product of—",
    "50 percent (65 percent in the case of any dividend from a 20-percent owned corporation as defined in section 243(c)(2)), and",
    "100 percent minus the average indebtedness percentage.",
    "Subsection (a) shall not apply to—",
    "qualifying dividends (as defined in section 243(b)), and",
    "dividends received by a small business investment company operating under the Small Business Investment Act of 1958.",
    "For purposes of this section—",
    "The term “debt financed portfolio stock” means any portfolio stock if at some time during the base period there is portfolio indebtedness with respect to such stock.",
    "The term “portfolio stock” means any stock of a corporation unless—",
    "as of the beginning of the ex-dividend date, the taxpayer owns stock of such corporation—",
    "possessing at least 50 percent of the total voting power of the stock of such corporation, and",
    "having a value equal to at least 50 percent of the total value of the stock of such corporation, or",
    "as of the beginning of the ex-dividend date—",
    "the taxpayer owns stock of such corporation which would meet the requirements of subparagraph (A) if “20 percent” were substituted for “50 percent” each place it appears in such subparagraph, and",
    "stock meeting the requirements of subparagraph (A) is owned by 5 or fewer corporate shareholders.",
    "If, as of the beginning of the ex-dividend date, the taxpayer owns stock of any bank or bank holding company having a value equal to at least 80 percent of the total value of the stock of such bank or bank holding company, for purposes of paragraph (2)(A)(i), the taxpayer shall be treated as owning any stock of such bank or bank holding company which the taxpayer has an option to acquire.",
    "For purposes of subparagraph (A)—",
    "The term “bank” has the meaning given such term by section 581.",
    "The term “bank holding company” means a bank holding company (within the meaning of section 2(a) of the Bank Holding Company Act of 1956).",
    "For purposes of determining whether the requirements of subparagraph (A) or (B) of paragraph (2) or of subparagraph (A) of paragraph (3) are met, stock described in section 1504(a)(4) shall not be taken into account.",
    "For purposes of this section—",
    "Except as provided in paragraph (2), the term “average indebtedness percentage” means the percentage obtained by dividing—",
    "the average amount (determined under regulations prescribed by the Secretary) of the portfolio indebtedness with respect to the stock during the base period, by",
    "the average amount (determined under regulations prescribed by the Secretary) of the adjusted basis of the stock during the base period.",
    "In the case of any stock which was not held by the taxpayer throughout the base period, paragraph (1) shall be applied as if the base period consisted only of that portion of the base period during which the stock was held by the taxpayer.",
    "The term “portfolio indebtedness” means any indebtedness directly attributable to investment in the portfolio stock.",
    "For purposes of subparagraph (A), any amount received from a short sale shall be treated as indebtedness for the period beginning on the day on which such amount is received and ending on the day the short sale is closed.",
    "The term “base period” means, with respect to any dividend, the shorter of—",
    "the period beginning on the ex-dividend date for the most recent previous dividend on the stock and ending on the day before the ex-dividend date for the dividend involved, or",
    "the 1-year period ending on the day before the ex-dividend date for the dividend involved.",
    "Under regulations prescribed by the Secretary, any reduction under this section in the amount allowable as a deduction under section 243 or 245 with respect to any dividend shall not exceed the amount of any interest deduction (including any deductible short sale expense) allocable to such dividend.",
    "The regulations prescribed for purposes of this section under section 7701(f) shall include regulations providing for the disallowance of interest deductions or other appropriate treatment (in lieu of reducing the dividend received deduction) where the obligor of the indebtedness is a person other than the person receiving the dividend."]
  -- US:247
  | .trust247 =>
    ["In the case of a Native Corporation, there shall be allowed a deduction for any contributions made by such Native Corporation to a Settlement Trust (regardless of whether an election under section 646 is in effect for such Settlement Trust) for which the Native Corporation has made an annual election under subsection (e).",
    "The amount of the deduction under subsection (a) shall be equal to—",
    "in the case of a cash contribution (regardless of the method of payment, including currency, coins, money order, or check), the amount of such contribution, or",
    "in the case of a contribution not described in paragraph (1), the lesser of—",
    "the Native Corporation’s adjusted basis in the property contributed, or",
    "the fair market value of the property contributed.",
    "Subject to paragraph (2), the deduction allowed under subsection (a) for any taxable year shall not exceed the taxable income (as determined without regard to such deduction) of the Native Corporation for the taxable year in which the contribution was made.",
    "If the aggregate amount of contributions described in subsection (a) for any taxable year exceeds the limitation under paragraph (1), such excess shall be treated as a contribution described in subsection (a) in each of the 15 succeeding years in order of time.",
    "For purposes of this section, the terms “Native Corporation” and “Settlement Trust” have the same meaning given such terms under section 646(h).",
    "For each taxable year, a Native Corporation may elect to have this section apply for such taxable year on the income tax return or an amendment or supplement to the return of the Native Corporation, with such election to have effect solely for such taxable year.",
    "Any election made by a Native Corporation pursuant to this subsection may be revoked pursuant to a timely filed amendment or supplement to the income tax return of such Native Corporation.",
    "Notwithstanding section 646(d)(2), in the case of a Native Corporation which claims a deduction under this section for any taxable year, the earnings and profits of such Native Corporation for such taxable year shall be reduced by the amount of such deduction.",
    "No gain or loss shall be recognized by the Native Corporation with respect to a contribution of property for which a deduction is allowed under this section.",
    "Subject to subsection (g), a Settlement Trust shall include in income the amount of any deduction allowed under this section in the taxable year in which the Settlement Trust actually receives such contribution.",
    "The holding period under section 1223 of the Settlement Trust shall include the period the property was held by the Native Corporation.",
    "The basis that a Settlement Trust has for which a deduction is allowed under this section shall be equal to the lesser of—",
    "the adjusted basis of the Native Corporation in such property immediately before such contribution, or",
    "the fair market value of the property immediately before such contribution.",
    "No deduction shall be allowed under this section with respect to any contributions made to a Settlement Trust which are in violation of subsection (a)(2) or (c)(2) of section 39 of the Alaska Native Claims Settlement Act ( 43 U.S.C. 1629e ).",
    "In the case of a contribution which consists of property other than cash, a Settlement Trust may elect to defer recognition of any income related to such property until the sale or exchange of such property, in whole or in part, by the Settlement Trust.",
    "In the case of property described in paragraph (1), any income or gain realized on the sale or exchange of such property shall be treated as—",
    "for such amount of the income or gain as is equal to or less than the amount of income which would be included in income at the time of contribution under subsection (f)(3) but for the taxpayer’s election under this subsection, ordinary income, and",
    "for any amounts of the income or gain which are in excess of the amount of income which would be included in income at the time of contribution under subsection (f)(3) but for the taxpayer’s election under this subsection, having the same character as if this subsection did not apply.",
    "For each taxable year, a Settlement Trust may elect to apply this subsection for any property described in paragraph (1) which was contributed during such year. Any property to which the election applies shall be identified and described with reasonable particularity on the income tax return or an amendment or supplement to the return of the Settlement Trust, with such election to have effect solely for such taxable year.",
    "Any election made by a Settlement Trust pursuant to this subsection may be revoked pursuant to a timely filed amendment or supplement to the income tax return of such Settlement Trust.",
    "In the case of any property for which an election is in effect under this subsection and which is disposed of within the first taxable year subsequent to the taxable year in which such property was contributed to the Settlement Trust—",
    "this section shall be applied as if the election under this subsection had not been made,",
    "any income or gain which would have been included in the year of contribution under subsection (f)(3) but for the taxpayer’s election under this subsection shall be included in income for the taxable year of such contribution, and",
    "the Settlement Trust shall pay any increase in tax resulting from such inclusion, including any applicable interest, and increased by 10 percent of the amount of such increase with interest.",
    "Notwithstanding section 6501(a), any amount described in subclause (III) of clause (i) may be assessed, or a proceeding in court with respect to such amount may be initiated without assessment, within 4 years after the date on which the return making the election under this subsection for such property was filed."]
  -- US:250
  | .export250 =>
    ["In the case of a domestic corporation for any taxable year, there shall be allowed as a deduction an amount equal to the sum of—",
    "33.34 percent of the foreign-derived deduction eligible income of such domestic corporation for such taxable year, plus",
    "40 percent of—",
    "the net CFC tested income amount (if any) which is included in the gross income of such domestic corporation under section 951A for such taxable year, and",
    "the amount treated as a dividend received by such corporation under section 78 which is attributable to the amount described in clause (i).",
    "If, for any taxable year—",
    "the sum of the foreign-derived deduction eligible income and the net CFC tested income amount otherwise taken into account by the domestic corporation under paragraph (1), exceeds",
    "the taxable income of the domestic corporation (determined without regard to this section),",
    "then the amount of the foreign-derived deduction eligible income and the net CFC tested income amount so taken into account shall be reduced as provided in subparagraph (B).",
    "For purposes of subparagraph (A)—",
    "foreign-derived deduction eligible income shall be reduced by an amount which bears the same ratio to the excess described in subparagraph (A) as such foreign-derived deduction eligible income bears to the sum described in subparagraph (A)(i), and",
    "the net CFC tested income amount shall be reduced by the remainder of such excess.",
    "For purposes of this section—",
    "The term “foreign-derived deduction eligible income” means, with respect to any taxpayer for any taxable year, any deduction eligible income of such taxpayer which is derived in connection with—",
    "property—",
    "which is sold by the taxpayer to any person who is not a United States person, and",
    "which the taxpayer establishes to the satisfaction of the Secretary is for a foreign use, or",
    "services provided by the taxpayer which the taxpayer establishes to the satisfaction of the Secretary are provided to any person, or with respect to property, not located within the United States.",
    "For purposes of this subsection—",
    "The term “foreign use” means any use, consumption, or disposition which is not within the United States.",
    "If a taxpayer sells property to another person (other than a related party) for further manufacture or other modification within the United States, such property shall not be treated as sold for a foreign use even if such other person subsequently uses such property for a foreign use.",
    "If a taxpayer provides services to another person (other than a related party) located within the United States, such services shall not be treated as described in paragraph (1)(B) even if such other person uses such services in providing services which are so described.",
    "If property is sold to a related party who is not a United States person, such sale shall not be treated as for a foreign use unless—",
    "such property is ultimately sold by a related party, or used by a related party in connection with property which is sold or the provision of services, to another person who is an unrelated party who is not a United States person, and",
    "the taxpayer establishes to the satisfaction of the Secretary that such property is for a foreign use.",
    "For purposes of this clause, a sale of property shall be treated as a sale of each of the components thereof.",
    "If a service is provided to a related party who is not located in the United States, such service shall not be treated described 1 1 So in original. Probably should be preceded by “as”. in subparagraph (A)(ii) 2 2 So in original. Probably should be “(B)(ii)”. unless the taxpayer established to the satisfaction of the Secretary that such service is not substantially similar to services provided by such related party to persons located within the United States.",
    "For purposes of this paragraph, the term “related party” means any member of an affiliated group as defined in section 1504(a), determined—",
    "by substituting “more than 50 percent” for “at least 80 percent” each place it appears, and",
    "without regard to paragraphs (2) and (3) of section 1504(b).",
    "Any person (other than a corporation) shall be treated as a member of such group if such person is controlled by members of such group (including any entity treated as a member of such group by reason of this sentence) or controls any such member. For purposes of the preceding sentence, control shall be determined under the rules of section 954(d)(3).",
    "For purposes of this subsection (other than paragraph (3)(A)(i)(VII)), the terms “sold”, “sells”, and “sale” shall include any lease, license, exchange, or other disposition.",
    "The term “deduction eligible income” means, with respect to any domestic corporation, the excess (if any) of—",
    "gross income of such corporation determined without regard to—",
    "any amount included in the gross income of such corporation under section 951(a)(1),",
    "the net CFC tested income included in the gross income of such corporation under section 951A,",
    "any financial services income (as defined in section 904(d)(2)(D)) of such corporation,",
    "any dividend received from a corporation which is a controlled foreign corporation of such domestic corporation,",
    "any domestic oil and gas extraction income of such corporation,",
    "any foreign branch income (as defined in section 904(d)(2)(J)), and",
    "except as otherwise provided by the Secretary, any income and gain from the sale or other disposition (including pursuant to the deemed sale or other deemed disposition or a transaction subject to section 367(d)) of—",
    "intangible property (as defined in section 367(d)(4)), and",
    "any other property of a type that is subject to depreciation, amortization, or depletion by the seller, over",
    "expenses and deductions (including taxes), other than interest expense and research or experimental expenditures, properly allocable to such gross income.",
    "For purposes of subparagraph (A), the term “domestic oil and gas extraction income” means income described in section 907(c)(1), determined by substituting “within the United States” for “without the United States”.",
    "The Secretary shall prescribe such regulations or other guidance as may be necessary or appropriate to carry out the provisions of this section."]
  -- CA:24344@RTC24344.202523189
  | .offsets24344 =>
    ["(a) Section 163 of the Internal Revenue Code, relating to interest, shall apply, except as otherwise provided.",
    "(b) If income of the taxpayer which is derived from or attributable to sources within this state is determined pursuant to Section 25101 or 25110, the interest deductible shall be an amount equal to interest income subject to apportionment by formula, plus the amount, if any, by which the balance of interest expense exceeds interest and dividend income (except dividends deductible under Section 24402 and dividends subject to the deductions provided for in Section 24411 to the extent of those deductions) not subject to apportionment by formula. Interest expense not included in the preceding sentence shall be directly offset against interest and dividend income (except dividends deductible under Section 24402 and dividends subject to the deductions provided for in Section 24411 to the extent of those deductions) not subject to apportionment by formula.",
    "(c) (1) Notwithstanding subdivision (b) and subject to paragraph (2), interest expense allowable under Section 163 of the Internal Revenue Code that is incurred for purposes of foreign investments may be offset against dividends deductible under Section 24411.",
    "(2) For taxable years beginning on or after January 1, 1997, the amount of interest computed pursuant to paragraph (1) shall be multiplied by the same percentage used to determine the dividend deduction under Section 24411 to determine that amount of interest that may be offset as provided in paragraph (1).",
    "(d) Section 7210(b) of Public Law 101-239, relating to the effective date for limitation on deduction for certain interest paid to a related person, shall apply.",
    "(e) Section 163(j) of the Internal Revenue Code, relating to the limitation on business interest, shall not apply."]
  -- CA:24411@RTC24411.199760594
  | .receipts24411 =>
    ["(a) For purposes of those taxpayers electing to compute income under Section 25110, 100 percent of the qualifying dividends described in subdivision (c) and 75 percent of other qualifying dividends to the extent not otherwise allowed as a deduction or eliminated from income. “Qualifying dividends” means those received by the water’s-edge group from corporations if both of the following conditions are satisfied:",
    "(1) The average of the property, payroll, and sales factors within the United States for the corporation is less than 20 percent.",
    "(2) More than 50 percent of the total combined voting power of all classes of stock entitled to vote is owned directly or indirectly by the water’s-edge group.",
    "(b) The water’s-edge group consists of corporations whose income and apportionment factors are taken into account pursuant to Section 25110.",
    "(c) Dividends derived from a construction project, the location of which is not subject to the taxpayer’s control.",
    "For purposes of this subdivision:",
    "(1) “Construction project” means any activity which meets the following requirements:",
    "(A) Is undertaken for any entity, including a governmental entity, which is not affiliated with the taxpayer.",
    "(B) The majority of its cost of performance is attributable to an addition to real property or an alteration of land or any improvement thereto as those terms are utilized for purposes of this code.",
    "“Construction project” does not include the operation, rental, leasing, or depletion of real property, land, or any improvement thereto.",
    "(2) “Location of which is not subject to the taxpayer’s control” means that the place at which the majority of the construction takes place results from the nature or character of the construction project and not as a result of the terms of the contract or agreement governing the construction project."]
  -- US:305
  | .stock305 =>
    ["Except as otherwise provided in this section, gross income does not include the amount of any distribution of the stock of a corporation made by such corporation to its shareholders with respect to its stock.",
    "Subsection (a) shall not apply to a distribution by a corporation of its stock, and the distribution shall be treated as a distribution of property to which section 301 applies—",
    "If the distribution is, at the election of any of the shareholders (whether exercised before or after the declaration thereof), payable either—",
    "in its stock, or",
    "in property.",
    "If the distribution (or a series of distributions of which such distribution is one) has the result of—",
    "the receipt of property by some shareholders, and",
    "an increase in the proportionate interests of other shareholders in the assets or earnings and profits of the corporation.",
    "If the distribution (or a series of distributions of which such distribution is one) has the result of—",
    "the receipt of preferred stock by some common shareholders, and",
    "the receipt of common stock by other common shareholders.",
    "If the distribution is with respect to preferred stock, other than an increase in the conversion ratio of convertible preferred stock made solely to take account of a stock dividend or stock split with respect to the stock into which such convertible stock is convertible.",
    "If the distribution is of convertible preferred stock, unless it is established to the satisfaction of the Secretary that such distribution will not have the result described in paragraph (2).",
    "For purposes of this section and section 301, the Secretary shall prescribe regulations under which a change in conversion ratio, a change in redemption price, a difference between redemption price and issue price, a redemption which is treated as a distribution to which section 301 applies, or any transaction (including a recapitalization) having a similar effect on the interest of any shareholder shall be treated as a distribution with respect to any shareholder whose proportionate interest in the earnings and profits or assets of the corporation is increased by such change, difference, redemption, or similar transaction. Regulations prescribed under the preceding sentence shall provide that—",
    "where the issuer of stock is required to redeem the stock at a specified time or the holder of stock has the option to require the issuer to redeem the stock, a redemption premium resulting from such requirement or option shall be treated as reasonable only if the amount of such premium does not exceed the amount determined under the principles of section 1273(a)(3),",
    "a redemption premium shall not fail to be treated as a distribution (or series of distributions) merely because the stock is callable, and",
    "in any case in which a redemption premium is treated as a distribution (or series of distributions), such premium shall be taken into account under principles similar to the principles of section 1272(a).",
    "For purposes of this section, the term “stock” includes rights to acquire such stock.",
    "For purposes of subsections (b) and (c), the term “shareholder” includes a holder of rights or of convertible securities.",
    "If any person purchases after April 30, 1993 , any stripped preferred stock, then such person, while holding such stock, shall include in gross income amounts equal to the amounts which would have been so includible if such stripped preferred stock were a bond issued on the purchase date and having original issue discount equal to the excess, if any, of—",
    "the redemption price for such stock, over",
    "the price at which such person purchased such stock.",
    "The preceding sentence shall also apply in the case of any person whose basis in such stock is determined by reference to the basis in the hands of such purchaser.",
    "Appropriate adjustments to basis shall be made for amounts includible in gross income under paragraph (1).",
    "If any person strips the rights to 1 or more dividends from any stock described in paragraph (5)(B) and after April 30, 1993 , disposes of such dividend rights, for purposes of paragraph (1), such person shall be treated as having purchased the stripped preferred stock on the date of such disposition for a purchase price equal to such person’s adjusted basis in such stripped preferred stock.",
    "Any amount included in gross income under paragraph (1) shall be treated as ordinary income.",
    "For purposes of this subsection—",
    "The term “stripped preferred stock” means any stock described in subparagraph (B) if there has been a separation in ownership between such stock and any dividend on such stock which has not become payable.",
    "Stock is described in this subsection if such stock—",
    "is limited and preferred as to dividends and does not participate in corporate growth to any significant extent, and",
    "has a fixed redemption price.",
    "For purposes of this subsection, the term “purchase” means—",
    "any acquisition of stock, where",
    "the basis of such stock is not determined in whole or in part by the reference to the adjusted basis of such stock in the hands of the person from whom acquired.",
    "For treatment of stripped interests in certain accounts or entities holding preferred stock, see section 1286(e).",
    "For special rules—",
    "Relating to the receipt of stock and stock rights in corporate organizations and reorganizations, see part III (sec. 351 and following).",
    "In the case of a distribution which results in a gift, see section 2501 and following.",
    "In the case of a distribution which has the effect of the payment of compensation, see section 61(a)(1)."]
  -- US:306
  | .preferred306 =>
    ["If a shareholder sells or otherwise disposes of section 306 stock (as defined in subsection (c))—",
    "If such disposition is not a redemption (within the meaning of section 317(b))—",
    "The amount realized shall be treated as ordinary income. This subparagraph shall not apply to the extent that—",
    "the amount realized, exceeds",
    "such stock’s ratable share of the amount which would have been a dividend at the time of distribution if (in lieu of section 306 stock) the corporation had distributed money in an amount equal to the fair market value of the stock at the time of distribution.",
    "Any excess of the amount realized over the sum of—",
    "the amount treated under subparagraph (A) as ordinary income, plus",
    "the adjusted basis of the stock,",
    "shall be treated as gain from the sale of such stock.",
    "No loss shall be recognized.",
    "For purposes of section 1(h)(11) and such other provisions as the Secretary may specify, any amount treated as ordinary income under this paragraph shall be treated as a dividend received from the corporation.",
    "If the disposition is a redemption, the amount realized shall be treated as a distribution of property to which section 301 applies.",
    "Subsection (a) shall not apply—",
    "If the disposition—",
    "is not a redemption;",
    "is not, directly or indirectly, to a person the ownership of whose stock would (under section 318(a)) be attributable to the shareholder; and",
    "terminates the entire stock interest of the shareholder in the corporation (and for purposes of this clause, section 318(a) shall apply).",
    "If the disposition is a redemption and paragraph (3) or (4) of section 302(b) applies.",
    "If the section 306 stock is redeemed in a distribution in complete liquidation to which part II (sec. 331 and following) applies.",
    "To the extent that, under any provision of this subtitle, gain or loss to the shareholder is not recognized with respect to the disposition of the section 306 stock.",
    "If it is established to the satisfaction of the Secretary—",
    "that the distribution, and the disposition or redemption, or",
    "in the case of a prior or simultaneous disposition (or redemption) of the stock with respect to which the section 306 stock disposed of (or redeemed) was issued, that the disposition (or redemption) of the section 306 stock,",
    "was not in pursuance of a plan having as one of its principal purposes the avoidance of Federal income tax.",
    "For purposes of this subchapter, the term “section 306 stock” means stock which meets the requirements of subparagraph (A), (B), or (C) of this paragraph.",
    "Stock (other than common stock issued with respect to common stock) which was distributed to the shareholder selling or otherwise disposing of such stock if, by reason of section 305(a), any part of such distribution was not includible in the gross income of the shareholder.",
    "Stock which is not common stock and—",
    "which was received, by the shareholder selling or otherwise disposing of such stock, in pursuance of a plan of reorganization (within the meaning of section 368(a)), or in a distribution or exchange to which section 355 (or so much of section 356 as relates to section 355) applied, and",
    "with respect to the receipt of which gain or loss to the shareholder was to any extent not recognized by reason of part III, but only to the extent that either the effect of the transaction was substantially the same as the receipt of a stock dividend, or the stock was received in exchange for section 306 stock.",
    "For purposes of this section, a receipt of stock to which the foregoing provisions of this subparagraph apply shall be treated as a distribution of stock.",
    "Except as otherwise provided in subparagraph (B), stock the basis of which (in the hands of the shareholder selling or otherwise disposing of such stock) is determined by reference to the basis (in the hands of such shareholder or any other person) of section 306 stock.",
    "For purposes of this section, the term “section 306 stock” does not include any stock no part of the distribution of which would have been a dividend at the time of the distribution if money had been distributed in lieu of the stock.",
    "The term “section 306 stock” also includes any stock which is not common stock acquired in an exchange to which section 351 applied if receipt of money (in lieu of the stock) would have been treated as a dividend to any extent. Rules similar to the rules of section 304(b)(2) shall apply—",
    "for purposes of the preceding sentence, and",
    "for purposes of determining the application of this section to any subsequent disposition of stock which is section 306 stock by reason of an exchange described in the preceding sentence.",
    "For purposes of paragraphs (1)(B)(ii) and (3), section 318(a) shall apply. For purposes of applying the preceding sentence to paragraph (3), the rules of section 304(c)(3)(B) shall apply.",
    "For purposes of this section—",
    "stock rights shall be treated as stock, and",
    "stock acquired through the exercise of stock rights shall be treated as stock distributed at the time of the distribution of the stock rights, to the extent of the fair market value of such rights at the time of the distribution.",
    "For purposes of subsection (c)—",
    "if section 306 stock was issued with respect to common stock and later such section 306 stock is exchanged for common stock in the same corporation (whether or not such exchange is pursuant to a conversion privilege contained in the section 306 stock), then (except as provided in paragraph (2)) the common stock so received shall not be treated as section 306 stock; and",
    "common stock with respect to which there is a privilege of converting into stock other than common stock (or into property), whether or not the conversion privilege is contained in such stock, shall not be treated as common stock.",
    "The amount treated under subsection (a)(1)(A) as ordinary income shall, for purposes of part I of subchapter N (sec. 861 and following, relating to determination of sources of income), be treated as derived from the same source as would have been the source if money had been received from the corporation as a dividend at the time of the distribution of such stock. If under the preceding sentence such amount is determined to be derived from sources within the United States, such amount shall be considered to be fixed or determinable annual or periodical gains, profits, and income within the meaning of section 871(a) or section 881(a), as the case may be.",
    "If a substantial change is made in the terms and conditions of any stock, then, for purposes of this section—",
    "the fair market value of such stock shall be the fair market value at the time of the distribution or at the time of such change, whichever such value is higher;",
    "such stock’s ratable share of the amount which would have been a dividend if money had been distributed in lieu of stock shall be determined as of the time of distribution or as of the time of such change, whichever such ratable share is higher; and",
    "subsection (c)(2) shall not apply unless the stock meets the requirements of such subsection both at the time of such distribution and at the time of such change."]
  -- US:307
  | .rights307 =>
    ["If a shareholder in a corporation receives its stock or rights to acquire its stock (referred to in this subsection as “new stock”) in a distribution to which section 305(a) applies, then the basis of such new stock and of the stock with respect to which it is distributed (referred to in this section as “old stock”), respectively, shall, in the shareholder’s hands, be determined by allocating between the old stock and the new stock the adjusted basis of the old stock. Such allocation shall be made under regulations prescribed by the Secretary.",
    "If—",
    "a corporation distributes rights to acquire its stock to a shareholder in a distribution to which section 305(a) applies, and",
    "the fair market value of such rights at the time of the distribution is less than 15 percent of the fair market value of the old stock at such time,",
    "then subsection (a) shall not apply and the basis of such rights shall be zero, unless the taxpayer elects under paragraph (2) of this subsection to determine the basis of the old stock and of the stock rights under the method of allocation provided in subsection (a).",
    "The election referred to in paragraph (1) shall be made in the return filed within the time prescribed by law (including extensions thereof) for the taxable year in which such rights were received. Such election shall be made in such manner as the Secretary may by regulations prescribe, and shall be irrevocable when made.",
    "For basis of stock and stock rights distributed before June 22, 1954 , see section 1052."]
  -- CA:24456@RTC24456.199111782
  | .source24456 =>
    ["Section 306(f) of the Internal Revenue Code, relating to source of gain, shall not apply."]
  -- US:311
  | .asset311 =>
    ["Except as provided in subsection (b), no gain or loss shall be recognized to a corporation on the distribution (not in complete liquidation) with respect to its stock of—",
    "its stock (or rights to acquire its stock), or",
    "property.",
    "If—",
    "a corporation distributes property (other than an obligation of such corporation) to a shareholder in a distribution to which subpart A applies, and",
    "the fair market value of such property exceeds its adjusted basis (in the hands of the distributing corporation),",
    "then gain shall be recognized to the distributing corporation as if such property were sold to the distributee at its fair market value.",
    "Rules similar to the rules of section 336(b) shall apply for purposes of this subsection.",
    "If the property distributed consists of an interest in a partnership or trust, the Secretary may by regulations provide that the amount of the gain recognized under paragraph (1) shall be computed without regard to any loss attributable to property contributed to the partnership or trust for the principal purpose of recognizing such loss on the distribution."]
  -- US:312
  | .profits312 =>
    ["Except as otherwise provided in this section, on the distribution of property by a corporation with respect to its stock, the earnings and profits of the corporation (to the extent thereof) shall be decreased by the sum of—",
    "the amount of money,",
    "the principal amount of the obligations of such corporation (or, in the case of obligations having original issue discount, the aggregate issue price of such obligations), and",
    "the adjusted basis of the other property, so distributed.",
    "On the distribution by a corporation, with respect to its stock, of any property (other than an obligation of such corporation) the fair market value of which exceeds the adjusted basis thereof—",
    "the earnings and profits of the corporation shall be increased by the amount of such excess, and",
    "subsection (a)(3) shall be applied by substituting “fair market value” for “adjusted basis”.",
    "For purposes of this subsection and subsection (a), the adjusted basis of any property is its adjusted basis as determined for purposes of computing earnings and profits.",
    "In making the adjustments to the earnings and profits of a corporation under subsection (a) or (b), proper adjustment shall be made for—",
    "the amount of any liability to which the property distributed is subject, and",
    "the amount of any liability of the corporation assumed by a shareholder in connection with the distribution.",
    "The distribution to a distributee by or on behalf of a corporation of its stock or securities, of stock or securities in another corporation, or of property, in a distribution to which this title applies, shall not be considered a distribution of the earnings and profits of any corporation—",
    "if no gain to such distributee from the receipt of such stock or securities, or property, was recognized under this title, or",
    "if the distribution was not subject to tax in the hands of such distributee by reason of section 305(a).",
    "For purposes of this subsection, the term “stock or securities” includes rights to acquire stock or securities.",
    "",
    "The gain or loss realized from the sale or other disposition (after February 28, 1913 ) of property by a corporation—",
    "for the purpose of the computation of the earnings and profits of the corporation, shall (except as provided in subparagraph (B)) be determined by using as the adjusted basis the adjusted basis (under the law applicable to the year in which the sale or other disposition was made) for determining gain, except that no regard shall be had to the value of the property as of March 1, 1913 ; but",
    "for purposes of the computation of the earnings and profits of the corporation for any period beginning after February 28, 1913 , shall be determined by using as the adjusted basis the adjusted basis (under the law applicable to the year in which the sale or other disposition was made) for determining gain.",
    "Gain or loss so realized shall increase or decrease the earnings and profits to, but not beyond, the extent to which such a realized gain or loss was recognized in computing taxable income under the law applicable to the year in which such sale or disposition was made. Where, in determining the adjusted basis used in computing such realized gain or loss, the adjustment to the basis differs from the adjustment proper for the purpose of determining earnings and profits, then the latter adjustment shall be used in determining the increase or decrease above provided. For purposes of this subsection, a loss with respect to which a deduction is disallowed under section 1091 (relating to wash sales of stock or securities), or the corresponding provision of prior law, shall not be deemed to be recognized.",
    "Where a corporation receives (after February 28, 1913 ) a distribution from a second corporation which (under the law applicable to the year in which the distribution was made) was not a taxable dividend to the shareholders of the second corporation, the amount of such distribution shall not increase the earnings and profits of the first corporation in the following cases:",
    "no such increase shall be made in respect of the part of such distribution which (under such law) is directly applied in reduction of the basis of the stock in respect of which the distribution was made; and",
    "no such increase shall be made if (under such law) the distribution causes the basis of the stock in respect of which the distribution was made to be allocated between such stock and the property received (or such basis would, but for section 307(b), be so allocated).",
    "If any increase or decrease in the earnings and profits for any period beginning after February 28, 1913 , with respect to any matter would be different had the adjusted basis of the property involved been determined without regard to its March 1, 1913 , value, then, except as provided in paragraph (2), an increase (properly reflecting such difference) shall be made in that part of the earnings and profits consisting of increase in value of property accrued before March 1, 1913 .",
    "If the application of subsection (f) to a sale or other disposition after February 28, 1913 , results in a loss which is to be applied in decrease of earnings and profits for any period beginning after February 28, 1913 , then, notwithstanding subsection (f) and in lieu of the rule provided in paragraph (1) of this subsection, the amount of such loss so to be applied shall be reduced by the amount, if any, by which the adjusted basis of the property used in determining the loss exceeds the adjusted basis computed without regard to the value of the property on March 1, 1913 , and if such amount so applied in reduction of the decrease exceeds such loss, the excess over such loss shall increase that part of the earnings and profits consisting of increase in value of property accrued before March 1, 1913 .",
    "In the case of a distribution or exchange to which section 355 (or so much of section 356 as relates to section 355) applies, proper allocation with respect to the earnings and profits of the distributing corporation and the controlled corporation (or corporations) shall be made under regulations prescribed by the Secretary.",
    "In the case of a reorganization described in subparagraph (C) or (D) of section 368(a)(1), proper allocation with respect to the earnings and profits of the acquired corporation shall, under regulations prescribed by the Secretary, be made between the acquiring corporation and the acquired corporation (or any corporation which had control of the acquired corporation before the reorganization).",
    "If a corporation distributes property with respect to its stock and if, at the time of distribution—",
    "there is outstanding a loan to such corporation which was made, guaranteed, or insured by the United States (or by any agency or instrumentality thereof), and",
    "the amount of such loan so outstanding exceeds the adjusted basis of the property constituting security for such loan,",
    "then the earnings and profits of the corporation shall be increased by the amount of such excess, and (immediately after the distribution) shall be decreased by the amount of such excess. For purposes of paragraph (2), the adjusted basis of the property at the time of distribution shall be determined without regard to any adjustment under section 1016(a)(2) (relating to adjustment for depreciation, etc.). For purposes of this subsection, a commitment to make, guarantee, or insure a loan shall be treated as the making, guaranteeing, or insuring of a loan.",
    "",
    "For purposes of computing the earnings and profits of a corporation for any taxable year beginning after June 30, 1972 , the allowance for depreciation (and amortization, if any) shall be deemed to be the amount which would be allowable for such year if the straight line method of depreciation had been used for each taxable year beginning after June 30, 1972 .",
    "If for any taxable year a method of depreciation was used by the taxpayer which the Secretary has determined results in a reasonable allowance under section 167(a) and which is the unit-of-production method or other method not expressed in a term of years, then the adjustment to earnings and profits for depreciation for such year shall be determined under the method so used (in lieu of the straight line method).",
    "Except as provided in subparagraph (B), in the case of tangible property to which section 168 applies, the adjustment to earnings and profits for depreciation for any taxable year shall be determined under the alternative depreciation system (within the meaning of section 168(g)(2)).",
    "For purposes of computing the earnings and profits of a corporation, except as provided in clause (ii), any amount deductible under section 179, 179B, 179C, 179D, or 179E shall be allowed as a deduction ratably over the period of 5 taxable years (beginning with the taxable year for which such amount is deductible under section 179, 179B, 179C, 179D, or 179E, as the case may be).",
    "In the case of a corporation that is a real estate investment trust, any amount deductible under section 179D shall be allowed in the year in which the property giving rise to such deduction is placed in service (or, in the case of energy efficient building retrofit property, the year in which the qualifying final certification is made).",
    "The provisions of paragraph (1) shall not apply in computing the earnings and profits of a foreign corporation for any taxable year for which less than 20 percent of the gross income from all sources of such corporation is derived from sources within the United States.",
    "In computing the earnings and profits of a corporation for any taxable year, the allowance for depreciation (and amortization, if any) shall be computed without regard to any basis adjustment under section 50(c).",
    "The earnings and profits of a corporation shall not include income from the discharge of indebtedness to the extent of the amount applied to reduce basis under section 1017.",
    "If—",
    "the interest of any shareholder of a corporation is terminated or extinguished in a title 11 or similar case (within the meaning of section 368(a)(3)(A)), and",
    "there is a deficit in the earnings and profits of the corporation,",
    "then such deficit shall be reduced by an amount equal to the paid-in capital which is allocable to the interest of the shareholder which is so terminated or extinguished.",
    "The earnings and profits of any corporation shall not be decreased by any interest with respect to which a deduction is not or would not be allowable by reason of section 163(f), unless at the time of issuance the issuer is a foreign corporation that is not a controlled foreign corporation (within the meaning of section 957) and the issuance did not have as a purpose the avoidance of section 163(f) of this subsection 1 1 Subsec. (m) was enacted without a period at the end.",
    "For purposes of computing the earnings and profits of a corporation, the following adjustments shall be made:",
    "In the case of any amount paid or incurred for construction period carrying charges—",
    "no deduction shall be allowed with respect to such amount, and",
    "the basis of the property with respect to which such charges are allocable shall be increased by such amount.",
    "For purposes of this paragraph, the term “construction period carrying charges” means all—",
    "interest paid or accrued on indebtedness incurred or continued to acquire, construct, or carry property,",
    "property taxes, and",
    "similar carrying charges,",
    "to the extent such interest, taxes, or charges are attributable to the construction period for such property and would be allowable as a deduction in determining taxable income under this chapter for the taxable year in which paid or incurred.",
    "The term “construction period” has the meaning given the term production period under section 263A(f)(4)(B). 2 2 See References in Text note below.",
    "Any amount allowable as a deduction under section 263(c) in determining taxable income (other than costs incurred in connection with a nonproductive well)—",
    "shall be capitalized, and",
    "shall be allowed as a deduction ratably over the 60-month period beginning with the month in which such amount was paid or incurred.",
    "Any amount allowable as a deduction under section 616(a) or 617 in determining taxable income—",
    "shall be capitalized, and",
    "shall be allowed as a deduction ratably over the 120-month period beginning with the later of—",
    "the month in which production from the deposit begins, or",
    "the month in which such amount was paid or incurred.",
    "Sections 173 and 248 shall not apply.",
    "Earnings and profits shall be increased or decreased by the amount of any increase or decrease in the LIFO recapture amount as of the close of each taxable year; except that any decrease below the LIFO recapture amount as of the close of the taxable year preceding the 1st taxable year to which this paragraph applies to the taxpayer shall be taken into account only to the extent provided in regulations prescribed by the Secretary.",
    "For purposes of this paragraph, the term “LIFO recapture amount” means the amount (if any) by which—",
    "the inventory amount of the inventory assets under the first-in, first-out method authorized by section 471, exceeds",
    "the inventory amount of such assets under the LIFO method.",
    "For purposes of this paragraph—",
    "The term “LIFO method” means the method authorized by section 472 (relating to last-in, first-out inventories).",
    "The term “inventory assets” means stock in trade of the corporation, or other property of a kind which would properly be included in the inventory of the corporation if on hand at the close of the taxable year.",
    "The inventory amount of assets under the first-in, first-out method authorized by section 471 shall be determined—",
    "if the corporation uses the retail method of valuing inventories under section 472, by using such method, or",
    "if subclause (I) does not apply, by using cost or market, whichever is lower.",
    "In the case of any installment sale, earnings and profits shall be computed as if the corporation did not use the installment method.",
    "In the case of a taxpayer who uses the completed contract method of accounting, earnings and profits shall be computed as if such taxpayer used the percentage of completion method of accounting.",
    "If a corporation distributes amounts in a redemption to which section 302(a) or 303 applies, the part of such distribution which is properly chargeable to earnings and profits shall be an amount which is not in excess of the ratable share of the earnings and profits of such corporation accumulated after February 28, 1913 , attributable to the stock so redeemed.",
    "In the case of a foreign corporation described in subsection (k)(4)—",
    "paragraphs (4) and (6) shall apply only in the case of taxable years beginning after December 31, 1985 , and",
    "paragraph (5) shall apply only in the case of taxable years beginning after December 31, 1987 .",
    "For purposes of subsection (a)(2), the terms “original issue discount” and “issue price” have the same respective meanings as when used in subpart A of part V of subchapter P of this chapter."]
  -- US:316
  | .character316 =>
    ["For purposes of this subtitle, the term “dividend” means any distribution of property made by a corporation to its shareholders—",
    "out of its earnings and profits accumulated after February 28, 1913 , or",
    "out of its earnings and profits of the taxable year (computed as of the close of the taxable year without diminution by reason of any distributions made during the taxable year), without regard to the amount of the earnings and profits at the time the distribution was made.",
    "Except as otherwise provided in this subtitle, every distribution is made out of earnings and profits to the extent thereof, and from the most recently accumulated earnings and profits. To the extent that any distribution is, under any provision of this subchapter, treated as a distribution of property to which section 301 applies, such distribution shall be treated as a distribution of property for purposes of this subsection.",
    "The definition in subsection (a) shall not apply to the term “dividend” as used in subchapter L in any case where the reference is to dividends of insurance companies paid to policyholders as such.",
    "In the case of a corporation which—",
    "under the law applicable to the taxable year in which the distribution is made, is a personal holding company (as defined in section 542), or",
    "for the taxable year in respect of which the distribution is made under section 563(b) (relating to dividends paid after the close of the taxable year), or section 547 (relating to deficiency dividends), or the corresponding provisions of prior law, is a personal holding company under the law applicable to such taxable year,",
    "the term “dividend” also means any distribution of property (whether or not a dividend as defined in subsection (a)) made by the corporation to its shareholders, to the extent of its undistributed personal holding company income (determined under section 545 without regard to distributions under this paragraph) for such year.",
    "For purposes of subparagraph (A), the term “distribution of property” includes a distribution in complete liquidation occurring within 24 months after the adoption of a plan of liquidation, but—",
    "only to the extent of the amounts distributed to distributees other than corporate shareholders, and",
    "only to the extent that the corporation designates such amounts as a dividend distribution and duly notifies such distributees of such designation, under regulations prescribed by the Secretary, but",
    "not in excess of the sum of such distributees’ allocable share of the undistributed personal holding company income for such year, computed without regard to this subparagraph or section 562(b).",
    "The term “dividend” also means any distribution of property (whether or not a dividend as defined in subsection (a)) which constitutes a “deficiency dividend” as defined in section 860(f).",
    "In the case of a regulated investment company that has a taxable year other than a calendar year, if the distributions by the company with respect to any class of stock of such company for the taxable year exceed the company’s current and accumulated earnings and profits which may be used for the payment of dividends on such class of stock, the company’s current earnings and profits shall, for purposes of subsection (a), be allocated first to distributions with respect to such class of stock made during the portion of the taxable year which precedes January 1."]
  -- CA:24457@RTC24457.2025231104
  | .green24457 =>
    ["Section 312(k)(3)(B)(ii) of the Internal Revenue Code, relating to special rule for real estate investment trusts, shall not apply."]
  -- CA:17321@RTC17321.199387316
  | .individual17321 =>
    ["Subchapter C of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to corporate distributions and adjustments, shall apply, except as otherwise provided."]
  -- CA:24451@RTC24451.199387340
  | .company24451 =>
    ["Subchapter C of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to corporate distributions and adjustments, shall apply, except as otherwise provided."]
  -- US:385
  | .debt385 =>
    ["The Secretary is authorized to prescribe such regulations as may be necessary or appropriate to determine whether an interest in a corporation is to be treated for purposes of this title as stock or indebtedness (or as in part stock and in part indebtedness).",
    "The regulations prescribed under this section shall set forth factors which are to be taken into account in determining with respect to a particular factual situation whether a debtor-creditor relationship exists or a corporation-shareholder relationship exists. The factors so set forth in the regulations may include among other factors:",
    "whether there is a written unconditional promise to pay on demand or on a specified date a sum certain in money in return for an adequate consideration in money or money’s worth, and to pay a fixed rate of interest,",
    "whether there is subordination to or preference over any indebtedness of the corporation,",
    "the ratio of debt to equity of the corporation,",
    "whether there is convertibility into the stock of the corporation, and",
    "the relationship between holdings of stock in the corporation and holdings of the interest in question.",
    "The characterization (as of the time of issuance) by the issuer as to whether an interest in a corporation is stock or indebtedness shall be binding on such issuer and on all holders of such interest (but shall not be binding on the Secretary).",
    "Except as provided in regulations, paragraph (1) shall not apply to any holder of an interest if such holder on his return discloses that he is treating such interest in a manner inconsistent with the characterization referred to in paragraph (1).",
    "The Secretary is authorized to require such information as the Secretary determines to be necessary to carry out the provisions of this subsection."]
  -- US:367
  | .foreign367 =>
    ["If, in connection with any exchange described in section 332, 351, 354, 356, or 361, a United States person transfers property to a foreign corporation, such foreign corporation shall not, for purposes of determining the extent to which gain shall be recognized on such transfer, be considered to be a corporation.",
    "Except to the extent provided in regulations, paragraph (1) shall not apply to the transfer of stock or securities of a foreign corporation which is a party to the exchange or a party to the reorganization.",
    "Except as provided in regulations prescribed by the Secretary, a transfer by a United States person of an interest in a partnership to a foreign corporation in an exchange described in paragraph (1) shall, for purposes of this subsection, be treated as a transfer to such corporation of such person’s pro rata share of the assets of the partnership.",
    "Paragraph (2) shall not apply in the case of an exchange described in subsection (a) or (b) of section 361. Subject to such basis adjustments and such other conditions as shall be provided in regulations, the preceding sentence shall not apply if the transferor corporation is controlled (within the meaning of section 368(c)) by 5 or fewer domestic corporations. For purposes of the preceding sentence, all members of the same affiliated group (within the meaning of section 1504) shall be treated as 1 corporation.",
    "Paragraph (1) shall not apply to the transfer of any property which the Secretary, in order to carry out the purposes of this subsection, designates by regulation.",
    "In the case of any exchange described in section 332, 351, 354, 355, 356, or 361 in connection with which there is no transfer of property described in subsection (a)(1), a foreign corporation shall be considered to be a corporation except to the extent provided in regulations prescribed by the Secretary which are necessary or appropriate to prevent the avoidance of Federal income taxes.",
    "The regulations prescribed pursuant to paragraph (1) shall include (but shall not be limited to) regulations dealing with the sale or exchange of stock or securities in a foreign corporation by a United States person, including regulations providing—",
    "the circumstances under which—",
    "gain shall be recognized currently, or amounts included in gross income currently as a dividend, or both, or",
    "gain or other amounts may be deferred for inclusion in the gross income of a shareholder (or his successor in interest) at a later date, and",
    "the extent to which adjustments shall be made to earnings and profits, basis of stock or securities, and basis of assets.",
    "For purposes of this section, any distribution described in section 355 (or so much of section 356 as relates to section 355) shall be treated as an exchange whether or not it is an exchange.",
    "For purposes of this chapter, any transfer of property to a foreign corporation as a contribution to the capital of such corporation by one or more persons who, immediately after the transfer, own (within the meaning of section 318) stock possessing at least 80 percent of the total combined voting power of all classes of stock of such corporation entitled to vote shall be treated as an exchange of such property for stock of the foreign corporation equal in value to the fair market value of the property transferred.",
    "Except as provided in regulations prescribed by the Secretary, if a United States person transfers any intangible property to a foreign corporation in an exchange described in section 351 or 361—",
    "subsection (a) shall not apply to the transfer of such property, and",
    "the provisions of this subsection shall apply to such transfer.",
    "If paragraph (1) applies to any transfer, the United States person transferring such property shall be treated as—",
    "having sold such property in exchange for payments which are contingent upon the productivity, use, or disposition of such property, and",
    "receiving amounts which reasonably reflect the amounts which would have been received—",
    "annually in the form of such payments over the useful life of such property, or",
    "in the case of a disposition following such transfer (whether direct or indirect), at the time of the disposition.",
    "The amounts taken into account under clause (ii) shall be commensurate with the income attributable to the intangible.",
    "For purposes of this chapter, the earnings and profits of a foreign corporation to which the intangible property was transferred shall be reduced by the amount required to be included in the income of the transferor of the intangible property under subparagraph (A)(ii).",
    "For purposes of this chapter, any amount included in gross income by reason of this subsection shall be treated as ordinary income. For purposes of applying section 904(d), any such amount shall be treated in the same manner as if such amount were a royalty.",
    "For purposes of the last sentence of subparagraph (A), the Secretary shall require—",
    "the valuation of transfers of intangible property, including intangible property transferred with other property or services, on an aggregate basis, or",
    "the valuation of such a transfer on the basis of the realistic alternatives to such a transfer,",
    "if the Secretary determines that such basis is the most reliable means of valuation of such transfers.",
    "The Secretary may provide by regulations that the rules of paragraph (2) also apply to the transfer of intangible property by a United States person to a partnership in circumstances consistent with the purposes of this subsection.",
    "For purposes of this subsection, the term “intangible property” means any—",
    "patent, invention, formula, process, design, pattern, or know-how,",
    "copyright, literary, musical, or artistic composition,",
    "trademark, trade name, or brand name,",
    "franchise, license, or contract,",
    "method, program, system, procedure, campaign, survey, study, forecast, estimate, customer list, or technical data,",
    "goodwill, going concern value, or workforce in place (including its composition and terms and conditions (contractual or otherwise) of its employment), or",
    "other item the value or potential value of which is not attributable to tangible property or the services of any individual.",
    "In the case of any distribution described in section 355 (or so much of section 356 as relates to section 355) by a domestic corporation to a person who is not a United States person, to the extent provided in regulations, gain shall be recognized under principles similar to the principles of this section.",
    "In the case of any liquidation to which section 332 applies, except as provided in regulations, subsections (a) and (b)(1) of section 337 shall not apply where the 80-percent distributee (as defined in section 337(c)) is a foreign corporation.",
    "To the extent provided in regulations, if a United States person transfers property to a foreign corporation as paid-in surplus or as a contribution to capital (in a transaction not otherwise described in this section), such transfer shall be treated as a sale or exchange for an amount equal to the fair market value of the property transferred, and the transferor shall recognize as gain the excess of—",
    "the fair market value of the property so transferred, over",
    "the adjusted basis (for purposes of determining gain) of such property in the hands of the transferor."]
  -- CA:17321.1@RTC17321.1.202523146
  | .individual173211 =>
    ["The amendments to Section 367(a) of the Internal Revenue Code as enacted by Section 14102 of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97), relating to repeal of the exception for transfers of certain property used in the active conduct of a trade or business, shall not apply."]
  -- CA:24454.1@RTC24454.1.2025231103
  | .corporation244541 =>
    ["The amendments to Section 367(a) of the Internal Revenue Code as enacted by Section 14102 of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97), relating to repeal of the exception for transfers of certain property used in the active conduct of a trade or business, shall not apply."]
  -- US:351
  | .issue351 =>
    ["No gain or loss shall be recognized if property is transferred to a corporation by one or more persons solely in exchange for stock in such corporation and immediately after the exchange such person or persons are in control (as defined in section 368(c)) of the corporation.",
    "If subsection (a) would apply to an exchange but for the fact that there is received, in addition to the stock permitted to be received under subsection (a), other property or money, then—",
    "gain (if any) to such recipient shall be recognized, but not in excess of—",
    "the amount of money received, plus",
    "the fair market value of such other property received; and",
    "no loss to such recipient shall be recognized.",
    "In determining control for purposes of this section, the fact that any corporate transferor distributes part or all of the stock in the corporation which it receives in the exchange to its shareholders shall not be taken into account.",
    "If the requirements of section 355 (or so much of section 356 as relates to section 355) are met with respect to a distribution described in paragraph (1), then, solely for purposes of determining the tax treatment of the transfers of property to the controlled corporation by the distributing corporation, the fact that the shareholders of the distributing corporation dispose of part or all of the distributed stock, or the fact that the corporation whose stock was distributed issues additional stock, shall not be taken into account in determining control for purposes of this section.",
    "For purposes of this section, stock issued for—",
    "services,",
    "indebtedness of the transferee corporation which is not evidenced by a security, or",
    "interest on indebtedness of the transferee corporation which accrued on or after the beginning of the transferor’s holding period for the debt,",
    "shall not be considered as issued in return for property.",
    "This section shall not apply to—",
    "A transfer of property to an investment company. For purposes of the preceding sentence, the determination of whether a company is an investment company shall be made—",
    "by taking into account all stock and securities held by the company, and",
    "by treating as stock and securities—",
    "money,",
    "stocks and other equity interests in a corporation, evidences of indebtedness, options, forward or futures contracts, notional principal contracts and derivatives,",
    "any foreign currency,",
    "any interest in a real estate investment trust, a common trust fund, a regulated investment company, a publicly-traded partnership (as defined in section 7704(b)) or any other equity interest (other than in a corporation) which pursuant to its terms or any other arrangement is readily convertible into, or exchangeable for, any asset described in any preceding clause, this clause or clause (v) or (viii),",
    "except to the extent provided in regulations prescribed by the Secretary, any interest in a precious metal, unless such metal is used or held in the active conduct of a trade or business after the contribution,",
    "except as otherwise provided in regulations prescribed by the Secretary, interests in any entity if substantially all of the assets of such entity consist (directly or indirectly) of any assets described in any preceding clause or clause (viii),",
    "to the extent provided in regulations prescribed by the Secretary, any interest in any entity not described in clause (vi), but only to the extent of the value of such interest that is attributable to assets listed in clauses (i) through (v) or clause (viii), or",
    "any other asset specified in regulations prescribed by the Secretary.",
    "The Secretary may prescribe regulations that, under appropriate circumstances, treat any asset described in clauses (i) through (v) as not so listed.",
    "A transfer of property of a debtor pursuant to a plan while the debtor is under the jurisdiction of a court in a title 11 or similar case (within the meaning of section 368(a)(3)(A)), to the extent that the stock received in the exchange is used to satisfy the indebtedness of such debtor.",
    "If—",
    "property is transferred to a corporation (hereinafter in this subsection referred to as the “controlled corporation”) in an exchange with respect to which gain or loss is not recognized (in whole or in part) to the transferor under this section, and",
    "such exchange is not in pursuance of a plan of reorganization,",
    "section 311 shall apply to any transfer in such exchange by the controlled corporation in the same manner as if such transfer were a distribution to which subpart A of part I applies.",
    "In the case of a person who transfers property to a corporation and receives nonqualified preferred stock—",
    "subsection (a) shall not apply to such transferor, and",
    "if (and only if) the transferor receives stock other than nonqualified preferred stock—",
    "subsection (b) shall apply to such transferor; and",
    "such nonqualified preferred stock shall be treated as other property for purposes of applying subsection (b).",
    "For purposes of paragraph (1)—",
    "The term “nonqualified preferred stock” means preferred stock if—",
    "the holder of such stock has the right to require the issuer or a related person to redeem or purchase the stock,",
    "the issuer or a related person is required to redeem or purchase such stock,",
    "the issuer or a related person has the right to redeem or purchase the stock and, as of the issue date, it is more likely than not that such right will be exercised, or",
    "the dividend rate on such stock varies in whole or in part (directly or indirectly) with reference to interest rates, commodity prices, or other similar indices.",
    "Clauses (i), (ii), and (iii) of subparagraph (A) shall apply only if the right or obligation referred to therein may be exercised within the 20-year period beginning on the issue date of such stock and such right or obligation is not subject to a contingency which, as of the issue date, makes remote the likelihood of the redemption or purchase.",
    "A right or obligation shall not be treated as described in clause (i), (ii), or (iii) of subparagraph (A) if—",
    "it may be exercised only upon the death, disability, or mental incompetency of the holder, or",
    "in the case of a right or obligation to redeem or purchase stock transferred in connection with the performance of services for the issuer or a related person (and which represents reasonable compensation), it may be exercised only upon the holder’s separation from service from the issuer or a related person.",
    "Clause (i)(I) shall not apply if the stock relinquished in the exchange, or the stock acquired in the exchange is in—",
    "a corporation if any class of stock in such corporation or a related party is readily tradable on an established securities market or otherwise, or",
    "any other corporation if such exchange is part of a transaction or series of transactions in which such corporation is to become a corporation described in subclause (I).",
    "For purposes of this subsection—",
    "The term “preferred stock” means stock which is limited and preferred as to dividends and does not participate in corporate growth to any significant extent. Stock shall not be treated as participating in corporate growth to any significant extent unless there is a real and meaningful likelihood of the shareholder actually participating in the earnings and growth of the corporation. If there is not a real and meaningful likelihood that dividends beyond any limitation or preference will actually be paid, the possibility of such payments will be disregarded in determining whether stock is limited and preferred as to dividends.",
    "A person shall be treated as related to another person if they bear a relationship to such other person described in section 267(b) or 707(b).",
    "The Secretary may prescribe such regulations as may be necessary or appropriate to carry out the purposes of this subsection and sections 354(a)(2)(C), 355(a)(3)(D), and 356(e). The Secretary may also prescribe regulations, consistent with the treatment under this subsection and such sections, for the treatment of nonqualified preferred stock under other provisions of this title.",
    "For special rule where another party to the exchange assumes a liability, see section 357.",
    "For the basis of stock or property received in an exchange to which this section applies, see sections 358 and 362.",
    "For special rule in the case of an exchange described in this section but which results in a gift, see section 2501 and following.",
    "For special rule in the case of an exchange described in this section but which has the effect of the payment of compensation by the corporation or by a transferor, see section 61(a)(1).",
    "For coordination of this section with section 304, see section 304(b)(3)."]
  -- US:358
  | .owner358 =>
    ["In the case of an exchange to which section 351, 354, 355, 356, or 361 applies—",
    "The basis of the property permitted to be received under such section without the recognition of gain or loss shall be the same as that of the property exchanged—",
    "decreased by—",
    "the fair market value of any other property (except money) received by the taxpayer,",
    "the amount of any money received by the taxpayer, and",
    "the amount of loss to the taxpayer which was recognized on such exchange, and",
    "increased by—",
    "the amount which was treated as a dividend, and",
    "the amount of gain to the taxpayer which was recognized on such exchange (not including any portion of such gain which was treated as a dividend).",
    "The basis of any other property (except money) received by the taxpayer shall be its fair market value.",
    "Under regulations prescribed by the Secretary, the basis determined under subsection (a)(1) shall be allocated among the properties permitted to be received without the recognition of gain or loss.",
    "In the case of an exchange to which section 355 (or so much of section 356 as relates to section 355) applies, then in making the allocation under paragraph (1) of this subsection, there shall be taken into account not only the property so permitted to be received without the recognition of gain or loss, but also the stock or securities (if any) of the distributing corporation which are retained, and the allocation of basis shall be made among all such properties.",
    "For purposes of this section, a distribution to which section 355 (or so much of section 356 as relates to section 355) applies shall be treated as an exchange, and for such purposes the stock and securities of the distributing corporation which are retained shall be treated as surrendered, and received back, in the exchange.",
    "Where, as part of the consideration to the taxpayer, another party to the exchange assumed a liability of the taxpayer, such assumption shall, for purposes of this section, be treated as money received by the taxpayer on the exchange.",
    "Paragraph (1) shall not apply to the amount of any liability excluded under section 357(c)(3).",
    "This section shall not apply to property acquired by a corporation by the exchange of its stock or securities (or the stock or securities of a corporation which is in control of the acquiring corporation) as consideration in whole or in part for the transfer of the property to it.",
    "For purposes of this section, the property permitted to be received under section 361 without the recognition of gain or loss shall be treated as consisting only of stock or securities in another corporation a party to the reorganization.",
    "In the case of a distribution to which section 355 (or so much of section 356 as relates to section 355) applies and which involves the distribution of stock from 1 member of an affiliated group (as defined in section 1504(a) without regard to subsection (b) thereof) to another member of such group, the Secretary may, notwithstanding any other provision of this section, provide adjustments to the adjusted basis of any stock which—",
    "is in a corporation which is a member of such group, and",
    "is held by another member of such group,",
    "to appropriately reflect the proper treatment of such distribution.",
    "If, after application of the other provisions of this section to an exchange or series of exchanges, the basis of property to which subsection (a)(1) applies exceeds the fair market value of such property, then such basis shall be reduced (but not below such fair market value) by the amount (determined as of the date of the exchange) of any liability—",
    "which is assumed by another person as part of the exchange, and",
    "with respect to which subsection (d)(1) does not apply to the assumption.",
    "Except as provided by the Secretary, paragraph (1) shall not apply to any liability if—",
    "the trade or business with which the liability is associated is transferred to the person assuming the liability as part of the exchange, or",
    "substantially all of the assets with which the liability is associated are transferred to the person assuming the liability as part of the exchange.",
    "For purposes of this subsection, the term “liability” shall include any fixed or contingent obligation to make payment, without regard to whether the obligation is otherwise taken into account for purposes of this title."]
  -- US:362
  | .issuer362 =>
    ["If property was acquired by a corporation—",
    "in connection with a transaction to which section 351 (relating to transfer of property to corporation controlled by transferor) applies, or",
    "as paid-in surplus or as a contribution to capital,",
    "then the basis shall be the same as it would be in the hands of the transferor, increased in the amount of gain recognized to the transferor on such transfer.",
    "If property was acquired by a corporation in connection with a reorganization to which this part applies, then the basis shall be the same as it would be in the hands of the transferor, increased in the amount of gain recognized to the transferor on such transfer. This subsection shall not apply if the property acquired consists of stock or securities in a corporation a party to the reorganization, unless acquired by the exchange of stock or securities of the transferee (or of a corporation which is in control of the transferee) as the consideration in whole or in part for the transfer.",
    "Notwithstanding subsection (a)(2), if property other than money—",
    "is acquired by a corporation as a contribution to capital, and",
    "is not contributed by a shareholder as such,",
    "then the basis of such property shall be zero.",
    "Notwithstanding subsection (a)(2), if money—",
    "is received by a corporation as a contribution to capital, and",
    "is not contributed by a shareholder as such,",
    "then the basis of any property acquired with such money during the 12-month period beginning on the day the contribution is received shall be reduced by the amount of such contribution. The excess (if any) of the amount of such contribution over the amount of the reduction under the preceding sentence shall be applied to the reduction (as of the last day of the period specified in the preceding sentence) of the basis of any other property held by the taxpayer. The particular properties to which the reductions required by this paragraph shall be allocated shall be determined under regulations prescribed by the Secretary.",
    "In no event shall the basis of any property be increased under subsection (a) or (b) above the fair market value of such property (determined without regard to section 7701(g)) by reason of any gain recognized to the transferor as a result of the assumption of a liability.",
    "Except as provided in regulations, if—",
    "gain is recognized to the transferor as a result of an assumption of a nonrecourse liability by a transferee which is also secured by assets not transferred to such transferee; and",
    "no person is subject to tax under this title on such gain,",
    "then, for purposes of determining basis under subsections (a) and (b), the amount of gain recognized by the transferor as a result of the assumption of the liability shall be determined as if the liability assumed by the transferee equaled such transferee’s ratable portion of such liability determined on the basis of the relative fair market values (determined without regard to section 7701(g)) of all of the assets subject to such liability.",
    "If in any transaction described in subsection (a) or (b) there would (but for this subsection) be an importation of a net built-in loss, the basis of each property described in subparagraph (B) which is acquired in such transaction shall (notwithstanding subsections (a) and (b)) be its fair market value immediately after such transaction.",
    "For purposes of subparagraph (A), property is described in this subparagraph if—",
    "gain or loss with respect to such property is not subject to tax under this subtitle in the hands of the transferor immediately before the transfer, and",
    "gain or loss with respect to such property is subject to such tax in the hands of the transferee immediately after such transfer.",
    "In any case in which the transferor is a partnership, the preceding sentence shall be applied by treating each partner in such partnership as holding such partner’s proportionate share of the property of such partnership.",
    "For purposes of subparagraph (A), there is an importation of a net built-in loss in a transaction if the transferee’s aggregate adjusted bases of property described in subparagraph (B) which is transferred in such transaction would (but for this paragraph) exceed the fair market value of such property immediately after such transaction.",
    "If—",
    "property is transferred by a transferor in any transaction which is described in subsection (a) and which is not described in paragraph (1) of this subsection, and",
    "the transferee’s aggregate adjusted bases of such property so transferred would (but for this paragraph) exceed the fair market value of such property immediately after such transaction,",
    "then, notwithstanding subsection (a), the transferee’s aggregate adjusted bases of the property so transferred shall not exceed the fair market value of such property immediately after such transaction.",
    "The aggregate reduction in basis by reason of subparagraph (A) shall be allocated among the property so transferred in proportion to their respective built-in losses immediately before the transaction.",
    "If the transferor and transferee of a transaction described in subparagraph (A) both elect the application of this subparagraph—",
    "subparagraph (A) shall not apply, and",
    "the transferor’s basis in the stock received for property to which subparagraph (A) does not apply by reason of the election shall not exceed its fair market value immediately after the transfer.",
    "Any election under clause (i) shall be made at such time and in such form and manner as the Secretary may prescribe, and, once made, shall be irrevocable."]
  -- US:354
  | .shareholder354 =>
    ["No gain or loss shall be recognized if stock or securities in a corporation a party to a reorganization are, in pursuance of the plan of reorganization, exchanged solely for stock or securities in such corporation or in another corporation a party to the reorganization.",
    "Paragraph (1) shall not apply if—",
    "the principal amount of any such securities received exceeds the principal amount of any such securities surrendered, or",
    "any such securities are received and no such securities are surrendered.",
    "Neither paragraph (1) nor so much of section 356 as relates to paragraph (1) shall apply to the extent that any stock (including nonqualified preferred stock, as defined in section 351(g)(2)), securities, or other property received is attributable to interest which has accrued on securities on or after the beginning of the holder’s holding period.",
    "Nonqualified preferred stock (as defined in section 351(g)(2)) received in exchange for stock other than nonqualified preferred stock (as so defined) shall not be treated as stock or securities.",
    "Clause (i) shall not apply in the case of a recapitalization under section 368(a)(1)(E) of a family-owned corporation.",
    "For purposes of this clause, except as provided in regulations, the term “family-owned corporation” means any corporation which is described in clause (i) of section 447(d)(2)(C) 1 1 See References in Text note below. throughout the 8-year period beginning on the date which is 5 years before the date of the recapitalization. For purposes of the preceding sentence, stock shall not be treated as owned by a family member during any period described in section 355(d)(6)(B).",
    "The statutory period for the assessment of any deficiency attributable to a corporation failing to be a family-owned corporation shall not expire before the expiration of 3 years after the date the Secretary is notified by the corporation (in such manner as the Secretary may prescribe) of such failure, and such deficiency may be assessed before the expiration of such 3-year period notwithstanding the provisions of any other law or rule of law which would otherwise prevent such assessment.",
    "For treatment of the exchange if any property is received which is not permitted to be received under this subsection (including nonqualified preferred stock and an excess principal amount of securities received over securities surrendered, but not including property to which paragraph (2)(B) applies), see section 356.",
    "For treatment of accrued interest in the case of an exchange described in paragraph (2)(B), see section 61.",
    "Subsection (a) shall not apply to an exchange in pursuance of a plan of reorganization within the meaning of subparagraph (D) or (G) of section 368(a)(1), unless—",
    "the corporation to which the assets are transferred acquires substantially all of the assets of the transferor of such assets; and",
    "the stock, securities, and other properties received by such transferor, as well as the other properties of such transferor, are distributed in pursuance of the plan of reorganization.",
    "For special rules for certain exchanges in pursuance of plans of reorganization within the meaning of subparagraph (D) or (G) of section 368(a)(1), see section 355.",
    "Notwithstanding any other provision of this subchapter, subsection (a)(1) (and so much of section 356 as relates to this section) shall apply with respect to a plan of reorganization (whether or not a reorganization within the meaning of section 368(a)) for a railroad confirmed under section 1173 of title 11 of the United States Code, as being in the public interest."]
  -- US:356
  | .extra356 =>
    ["If—",
    "section 354 or 355 would apply to an exchange but for the fact that",
    "the property received in the exchange consists not only of property permitted by section 354 or 355 to be received without the recognition of gain but also of other property or money,",
    "then the gain, if any, to the recipient shall be recognized, but in an amount not in excess of the sum of such money and the fair market value of such other property.",
    "If an exchange is described in paragraph (1) but has the effect of the distribution of a dividend (determined with the application of section 318(a)), then there shall be treated as a dividend to each distributee such an amount of the gain recognized under paragraph (1) as is not in excess of his ratable share of the undistributed earnings and profits of the corporation accumulated after February 28, 1913 . The remainder, if any, of the gain recognized under paragraph (1) shall be treated as gain from the exchange of property.",
    "If—",
    "section 355 would apply to a distribution but for the fact that",
    "the property received in the distribution consists not only of property permitted by section 355 to be received without the recognition of gain, but also of other property or money,",
    "then an amount equal to the sum of such money and the fair market value of such other property shall be treated as a distribution of property to which section 301 applies.",
    "If—",
    "section 354 would apply to an exchange or section 355 would apply to an exchange or distribution, but for the fact that",
    "the property received in the exchange or distribution consists not only of property permitted by section 354 or 355 to be received without the recognition of gain or loss, but also of other property or money,",
    "then no loss from the exchange or distribution shall be recognized.",
    "For purposes of this section—",
    "Except as provided in paragraph (2), the term “other property” includes securities.",
    "The term “other property” does not include securities to the extent that, under section 354 or 355, such securities would be permitted to be received without the recognition of gain.",
    "If—",
    "in an exchange described in section 354 (other than subsection (c) thereof), securities of a corporation a party to the reorganization are surrendered and securities of any corporation a party to the reorganization are received, and",
    "the principal amount of such securities received exceeds the principal amount of such securities surrendered,",
    "then, with respect to such securities received, the term “other property” means only the fair market value of such excess. For purposes of this subparagraph and subparagraph (C), if no securities are surrendered, the excess shall be the entire principal amount of the securities received.",
    "If, in an exchange or distribution described in section 355, the principal amount of the securities in the controlled corporation which are received exceeds the principal amount of the securities in the distributing corporation which are surrendered, then, with respect to such securities received, the term “other property” means only the fair market value of such excess.",
    "For purposes of this section—",
    "Except as provided in paragraph (2), the term “other property” includes nonqualified preferred stock (as defined in section 351(g)(2)).",
    "The term “other property” does not include nonqualified preferred stock (as so defined) to the extent that, under section 354 or 355, such preferred stock would be permitted to be received without the recognition of gain.",
    "Notwithstanding any other provision of this section, to the extent that any of the other property (or money) is received in exchange for section 306 stock, an amount equal to the fair market value of such other property (or the amount of such money) shall be treated as a distribution of property to which section 301 applies.",
    "For special rules for a transaction described in section 354, 355, or this section, but which—",
    "results in a gift, see section 2501 and following, or",
    "has the effect of the payment of compensation, see section 61(a)(1)."]
  -- US:361
  | .corporation361 =>
    ["No gain or loss shall be recognized to a corporation if such corporation is a party to a reorganization and exchanges property, in pursuance of the plan of reorganization, solely for stock or securities in another corporation a party to the reorganization.",
    "If subsection (a) would apply to an exchange but for the fact that the property received in exchange consists not only of stock or securities permitted by subsection (a) to be received without the recognition of gain, but also of other property or money, then—",
    "If the corporation receiving such other property or money distributes it in pursuance of the plan of reorganization, no gain to the corporation shall be recognized from the exchange, but",
    "If the corporation receiving such other property or money does not distribute it in pursuance of the plan of reorganization, the gain, if any, to the corporation shall be recognized.",
    "The amount of gain recognized under subparagraph (B) shall not exceed the sum of the money and the fair market value of the other property so received which is not so distributed.",
    "If subsection (a) would apply to an exchange but for the fact that the property received in exchange consists not only of property permitted by subsection (a) to be received without the recognition of gain or loss, but also of other property or money, then no loss from the exchange shall be recognized.",
    "For purposes of paragraph (1), any transfer of the other property or money received in the exchange by the corporation to its creditors in connection with the reorganization shall be treated as a distribution in pursuance of the plan of reorganization. The Secretary may prescribe such regulations as may be necessary to prevent avoidance of tax through abuse of the preceding sentence or subsection (c)(3). In the case of a reorganization described in section 368(a)(1)(D) with respect to which stock or securities of the corporation to which the assets are transferred are distributed in a transaction which qualifies under section 355, this paragraph shall apply only to the extent that the sum of the money and the fair market value of other property transferred to such creditors does not exceed the adjusted bases of such assets transferred (reduced by the amount of the liabilities assumed (within the meaning of section 357(c))).",
    "Except as provided in paragraph (2), no gain or loss shall be recognized to a corporation a party to a reorganization on the distribution to its shareholders of property in pursuance of the plan of reorganization.",
    "If—",
    "in a distribution referred to in paragraph (1), the corporation distributes property other than qualified property, and",
    "the fair market value of such property exceeds its adjusted basis (in the hands of the distributing corporation),",
    "then gain shall be recognized to the distributing corporation as if such property were sold to the distributee at its fair market value.",
    "For purposes of this subsection, the term “qualified property” means—",
    "any stock in (or right to acquire stock in) the distributing corporation or obligation of the distributing corporation, or",
    "any stock in (or right to acquire stock in) another corporation which is a party to the reorganization or obligation of another corporation which is such a party if such stock (or right) or obligation is received by the distributing corporation in the exchange.",
    "If any property distributed in the distribution referred to in paragraph (1) is subject to a liability or the shareholder assumes a liability of the distributing corporation in connection with the distribution, then, for purposes of subparagraph (A), the fair market value of such property shall be treated as not less than the amount of such liability.",
    "For purposes of this subsection, any transfer of qualified property by the corporation to its creditors in connection with the reorganization shall be treated as a distribution to its shareholders pursuant to the plan of reorganization.",
    "Section 311 and subpart B of part II of this subchapter shall not apply to any distribution referred to in paragraph (1).",
    "For provision providing for recognition of gain in certain distributions, see section 355(d)."]
  -- US:355
  | .divide355 =>
    ["If—",
    "a corporation (referred to in this section as the “distributing corporation”)—",
    "distributes to a shareholder, with respect to its stock, or",
    "distributes to a security holder, in exchange for its securities,",
    "solely stock or securities of a corporation (referred to in this section as “controlled corporation”) which it controls immediately before the distribution,",
    "the transaction was not used principally as a device for the distribution of the earnings and profits of the distributing corporation or the controlled corporation or both (but the mere fact that subsequent to the distribution stock or securities in one or more of such corporations are sold or exchanged by all or some of the distributees (other than pursuant to an arrangement negotiated or agreed upon prior to such distribution) shall not be construed to mean that the transaction was used principally as such a device),",
    "the requirements of subsection (b) (relating to active businesses) are satisfied, and",
    "as part of the distribution, the distributing corporation distributes—",
    "all of the stock and securities in the controlled corporation held by it immediately before the distribution, or",
    "an amount of stock in the controlled corporation constituting control within the meaning of section 368(c), and it is established to the satisfaction of the Secretary that the retention by the distributing corporation of stock (or stock and securities) in the controlled corporation was not in pursuance of a plan having as one of its principal purposes the avoidance of Federal income tax,",
    "then no gain or loss shall be recognized to (and no amount shall be includible in the income of) such shareholder or security holder on the receipt of such stock or securities.",
    "Paragraph (1) shall be applied without regard to the following:",
    "whether or not the distribution is pro rata with respect to all of the shareholders of the distributing corporation,",
    "whether or not the shareholder surrenders stock in the distributing corporation, and",
    "whether or not the distribution is in pursuance of a plan of reorganization (within the meaning of section 368(a)(1)(D)).",
    "Paragraph (1) shall not apply if—",
    "the principal amount of the securities in the controlled corporation which are received exceeds the principal amount of the securities which are surrendered in connection with such distribution, or",
    "securities in the controlled corporation are received and no securities are surrendered in connection with such distribution.",
    "For purposes of this section (other than paragraph (1)(D) of this subsection) and so much of section 356 as relates to this section, stock of a controlled corporation acquired by the distributing corporation by reason of any transaction—",
    "which occurs within 5 years of the distribution of such stock, and",
    "in which gain or loss was recognized in whole or in part,",
    "shall not be treated as stock of such controlled corporation, but as other property.",
    "Neither paragraph (1) nor so much of section 356 as relates to paragraph (1) shall apply to the extent that any stock (including nonqualified preferred stock, as defined in section 351(g)(2)), securities, or other property received is attributable to interest which has accrued on securities on or after the beginning of the holder’s holding period.",
    "Nonqualified preferred stock (as defined in section 351(g)(2)) received in a distribution with respect to stock other than nonqualified preferred stock (as so defined) shall not be treated as stock or securities.",
    "For treatment of the exchange if any property is received which is not permitted to be received under this subsection (including nonqualified preferred stock and an excess principal amount of securities received over securities surrendered, but not including property to which paragraph (3)(C) applies), see section 356.",
    "For treatment of accrued interest in the case of an exchange described in paragraph (3)(C), see section 61.",
    "Subsection (a) shall apply only if either—",
    "the distributing corporation, and the controlled corporation (or, if stock of more than one controlled corporation is distributed, each of such corporations), is engaged immediately after the distribution in the active conduct of a trade or business, or",
    "immediately before the distribution, the distributing corporation had no assets other than stock or securities in the controlled corporations and each of the controlled corporations is engaged immediately after the distribution in the active conduct of a trade or business.",
    "For purposes of paragraph (1), a corporation shall be treated as engaged in the active conduct of a trade or business if and only if—",
    "it is engaged in the active conduct of a trade or business,",
    "such trade or business has been actively conducted throughout the 5-year period ending on the date of the distribution,",
    "such trade or business was not acquired within the period described in subparagraph (B) in a transaction in which gain or loss was recognized in whole or in part, and",
    "control of a corporation which (at the time of acquisition of control) was conducting such trade or business—",
    "was not acquired by any distributee corporation directly (or through 1 or more corporations, whether through the distributing corporation or otherwise) within the period described in subparagraph (B) and was not acquired by the distributing corporation directly (or through 1 or more corporations) within such period, or",
    "was so acquired by any such corporation within such period, but, in each case in which such control was so acquired, it was so acquired, only by reason of transactions in which gain or loss was not recognized in whole or in part, or only by reason of such transactions combined with acquisitions before the beginning of such period.",
    "For purposes of subparagraph (D), all distributee corporations which are members of the same affiliated group (as defined in section 1504(a) without regard to section 1504(b)) shall be treated as 1 distributee corporation.",
    "For purposes of determining whether a corporation meets the requirements of paragraph (2)(A), all members of such corporation’s separate affiliated group shall be treated as one corporation.",
    "For purposes of this paragraph, the term “separate affiliated group” means, with respect to any corporation, the affiliated group which would be determined under section 1504(a) if such corporation were the common parent and section 1504(b) did not apply.",
    "If a corporation became a member of a separate affiliated group as a result of one or more transactions in which gain or loss was recognized in whole or in part, any trade or business conducted by such corporation (at the time that such corporation became such a member) shall be treated for purposes of paragraph (2) as acquired in a transaction in which gain or loss was recognized in whole or in part.",
    "The Secretary shall prescribe such regulations as are necessary or appropriate to carry out the purposes of this paragraph, including regulations which provide for the proper application of subparagraphs (B), (C), and (D) of paragraph (2), and modify the application of subsection (a)(3)(B), in connection with the application of this paragraph.",
    "Except as provided in paragraph (2), no gain or loss shall be recognized to a corporation on any distribution to which this section (or so much of section 356 as relates to this section) applies and which is not in pursuance of a plan of reorganization.",
    "If—",
    "in a distribution referred to in paragraph (1), the corporation distributes property other than qualified property, and",
    "the fair market value of such property exceeds its adjusted basis (in the hands of the distributing corporation),",
    "then gain shall be recognized to the distributing corporation as if such property were sold to the distributee at its fair market value.",
    "For purposes of subparagraph (A), the term “qualified property” means any stock or securities in the controlled corporation.",
    "If any property distributed in the distribution referred to in paragraph (1) is subject to a liability or the shareholder assumes a liability of the distributing corporation in connection with the distribution, then, for purposes of subparagraph (A), the fair market value of such property shall be treated as not less than the amount of such liability.",
    "Sections 311 and 336(a) shall not apply to any distribution referred to in paragraph (1).",
    "In the case of a disqualified distribution, any stock or securities in the controlled corporation shall not be treated as qualified property for purposes of subsection (c)(2) of this section or section 361(c)(2).",
    "For purposes of this subsection, the term “disqualified distribution” means any distribution to which this section (or so much of section 356 as relates to this section) applies if, immediately after the distribution—",
    "any person holds disqualified stock in the distributing corporation which constitutes a 50-percent or greater interest in such corporation, or",
    "any person holds disqualified stock in the controlled corporation (or, if stock of more than 1 controlled corporation is distributed, in any controlled corporation) which constitutes a 50-percent or greater interest in such corporation.",
    "For purposes of this subsection, the term “disqualified stock” means—",
    "any stock in the distributing corporation acquired by purchase during the 5-year period ending on the date of the distribution, and",
    "any stock in any controlled corporation—",
    "acquired by purchase during the 5-year period ending on the date of the distribution, or",
    "received in the distribution to the extent attributable to distributions on—",
    "stock described in subparagraph (A), or",
    "any securities in the distributing corporation acquired by purchase during the 5-year period ending on the date of the distribution.",
    "For purposes of this subsection, the term “50-percent or greater interest” means stock possessing at least 50 percent of the total combined voting power of all classes of stock entitled to vote or at least 50 percent of the total value of shares of all classes of stock.",
    "For purposes of this subsection—",
    "Except as otherwise provided in this paragraph, the term “purchase” means any acquisition but only if—",
    "the basis of the property acquired in the hands of the acquirer is not determined (I) in whole or in part by reference to the adjusted basis of such property in the hands of the person from whom acquired, or (II) under section 1014(a), and",
    "the property is not acquired in an exchange to which section 351, 354, 355, or 356 applies.",
    "The term “purchase” includes any acquisition of property in an exchange to which section 351 applies to the extent such property is acquired in exchange for—",
    "any cash or cash item,",
    "any marketable stock or security, or",
    "any debt of the transferor.",
    "If—",
    "any person acquires property from another person who acquired such property by purchase (as determined under this paragraph with regard to this subparagraph), and",
    "the adjusted basis of such property in the hands of such acquirer is determined in whole or in part by reference to the adjusted basis of such property in the hands of such other person,",
    "such acquirer shall be treated as having acquired such property by purchase on the date it was so acquired by such other person.",
    "If this paragraph applies to any stock or securities for any period, the running of any 5-year period set forth in subparagraph (A) or (B) of paragraph (3) (whichever applies) shall be suspended during such period.",
    "This paragraph applies to any stock or securities for any period during which the holder’s risk of loss with respect to such stock or securities, or with respect to any portion of the activities of the corporation, is (directly or indirectly) substantially diminished by—",
    "an option,",
    "a short sale,",
    "any special class of stock, or",
    "any other device or transaction.",
    "For purposes of this subsection, a person and all persons related to such person (within the meaning of section 267(b) or 707(b)(1)) shall be treated as one person.",
    "If two or more persons act pursuant to a plan or arrangement with respect to acquisitions of stock or securities in the distributing corporation or controlled corporation, such persons shall be treated as one person for purposes of this subsection.",
    "Paragraph (2) of section 318(a) shall apply in determining whether a person holds stock or securities in any corporation (determined by substituting “10 percent” for “50 percent” in subparagraph (C) of such paragraph (2) and by treating any reference to stock as including a reference to securities).",
    "If—",
    "any person acquires by purchase an interest in any entity, and",
    "such person is treated under subparagraph (A) as holding any stock or securities by reason of holding such interest,",
    "such stock or securities shall be treated as acquired by purchase by such person on the later of the date of the purchase of the interest in such entity or the date such stock or securities are acquired by purchase by such entity.",
    "The Secretary shall prescribe such regulations as may be necessary to carry out the purposes of this subsection, including—",
    "regulations to prevent the avoidance of the purposes of this subsection through the use of related persons, intermediaries, pass-thru entities, options, or other arrangements, and",
    "regulations modifying the definition of the term “purchase”.",
    "If there is a distribution to which this subsection applies, any stock or securities in the controlled corporation shall not be treated as qualified property for purposes of subsection (c)(2) of this section or section 361(c)(2).",
    "This subsection shall apply to any distribution—",
    "to which this section (or so much of section 356 as relates to this section) applies, and",
    "which is part of a plan (or series of related transactions) pursuant to which 1 or more persons acquire directly or indirectly stock representing a 50-percent or greater interest in the distributing corporation or any controlled corporation.",
    "If 1 or more persons acquire directly or indirectly stock representing a 50-percent or greater interest in the distributing corporation or any controlled corporation during the 4-year period beginning on the date which is 2 years before the date of the distribution, such acquisition shall be treated as pursuant to a plan described in subparagraph (A)(ii) unless it is established that the distribution and the acquisition are not pursuant to a plan or series of related transactions.",
    "A plan (or series of related transactions) shall not be treated as described in subparagraph (A)(ii) if, immediately after the completion of such plan or transactions, the distributing corporation and all controlled corporations are members of a single affiliated group (as defined in section 1504 without regard to subsection (b) thereof).",
    "This subsection shall not apply to any distribution to which subsection (d) applies.",
    "Except as provided in regulations, the following acquisitions shall not be taken into account in applying paragraph (2)(A)(ii):",
    "The acquisition of stock in any controlled corporation by the distributing corporation.",
    "The acquisition by a person of stock in any controlled corporation by reason of holding stock or securities in the distributing corporation.",
    "The acquisition by a person of stock in any successor corporation of the distributing corporation or any controlled corporation by reason of holding stock or securities in such distributing or controlled corporation.",
    "The acquisition of stock in the distributing corporation or any controlled corporation to the extent that the percentage of stock owned directly or indirectly in such corporation by each person owning stock in such corporation immediately before the acquisition does not decrease.",
    "This subparagraph shall not apply to any acquisition if the stock held before the acquisition was acquired pursuant to a plan (or series of related transactions) described in paragraph (2)(A)(ii).",
    "Except as provided in regulations, for purposes of this subsection, if the assets of the distributing corporation or any controlled corporation are acquired by a successor corporation in a transaction described in subparagraph (A), (C), or (D) of section 368(a)(1) or any other transaction specified in regulations by the Secretary, the shareholders (immediately before the acquisition) of the corporation acquiring such assets shall be treated as acquiring stock in the corporation from which the assets were acquired.",
    "For purposes of this subsection—",
    "The term “50-percent or greater interest” has the meaning given such term by subsection (d)(4).",
    "Paragraph (1) shall not apply to any distribution made in a title 11 or similar case (as defined in section 368(a)(3)).",
    "The rules of paragraph (7)(A) of subsection (d) shall apply.",
    "Section 318(a)(2) shall apply in determining whether a person holds stock or securities in any corporation. Except as provided in regulations, section 318(a)(2)(C) shall be applied without regard to the phrase “50 percent or more in value” for purposes of the preceding sentence.",
    "For purposes of this subsection, any reference to a controlled corporation or a distributing corporation shall include a reference to any predecessor or successor of such corporation.",
    "If there is a distribution to which paragraph (1) applies—",
    "the statutory period for the assessment of any deficiency attributable to any part of the gain recognized under this subsection by reason of such distribution shall not expire before the expiration of 3 years from the date the Secretary is notified by the taxpayer (in such manner as the Secretary may by regulations prescribe) that such distribution occurred, and",
    "such deficiency may be assessed before the expiration of such 3-year period notwithstanding the provisions of any other law or rule of law which would otherwise prevent such assessment.",
    "The Secretary shall prescribe such regulations as may be necessary to carry out the purposes of this subsection, including regulations—",
    "providing for the application of this subsection where there is more than 1 controlled corporation,",
    "treating 2 or more distributions as 1 distribution where necessary to prevent the avoidance of such purposes, and",
    "providing for the application of rules similar to the rules of subsection (d)(6) where appropriate for purposes of paragraph (2)(B).",
    "Except as provided in regulations, this section (or so much of section 356 as relates to this section) shall not apply to the distribution of stock from 1 member of an affiliated group (as defined in section 1504(a)) to another member of such group if such distribution is part of a plan (or series of related transactions) described in subsection (e)(2)(A)(ii) (determined after the application of subsection (e)).",
    "This section (and so much of section 356 as relates to this section) shall not apply to any distribution which is part of a transaction if—",
    "either the distributing corporation or controlled corporation is, immediately after the transaction, a disqualified investment corporation, and",
    "any person holds, immediately after the transaction, a 50-percent or greater interest in any disqualified investment corporation, but only if such person did not hold such an interest in such corporation immediately before the transaction.",
    "For purposes of this subsection—",
    "The term “disqualified investment corporation” means any distributing or controlled corporation if the fair market value of the investment assets of the corporation is—",
    "in the case of distributions after the end of the 1-year period beginning on the date of the enactment of this subsection, ⅔ or more of the fair market value of all assets of the corporation, and",
    "in the case of distributions during such 1-year period, ¾ or more of the fair market value of all assets of the corporation.",
    "Except as otherwise provided in this subparagraph, the term “investment assets” means—",
    "cash,",
    "any stock or securities in a corporation,",
    "any interest in a partnership,",
    "any debt instrument or other evidence of indebtedness,",
    "any option, forward or futures contract, notional principal contract, or derivative,",
    "foreign currency, or",
    "any similar asset.",
    "Such term shall not include any asset which is held for use in the active and regular conduct of—",
    "a lending or finance business (within the meaning of section 954(h)(4)),",
    "a banking business through a bank (as defined in section 581), a domestic building and loan association (within the meaning of section 7701(a)(19)), or any similar institution specified by the Secretary, or",
    "an insurance business if the conduct of the business is licensed, authorized, or regulated by an applicable insurance regulatory body.",
    "This clause shall only apply with respect to any business if substantially all of the income of the business is derived from persons who are not related (within the meaning of section 267(b) or 707(b)(1)) to the person conducting the business.",
    "Such term shall not include any security (as defined in section 475(c)(2)) which is held by a dealer in securities and to which section 475(a) applies.",
    "Such term shall not include any stock and securities in, or any asset described in subclause (IV) or (V) of clause (i) issued by, a corporation which is a 20-percent controlled entity with respect to the distributing or controlled corporation.",
    "The distributing or controlled corporation shall, for purposes of applying this subsection, be treated as owning its ratable share of the assets of any 20-percent controlled entity.",
    "For purposes of this clause, the term “20-percent controlled entity” means, with respect to any distributing or controlled corporation, any corporation with respect to which the distributing or controlled corporation owns directly or indirectly stock meeting the requirements of section 1504(a)(2), except that such section shall be applied by substituting “20 percent” for “80 percent” and without regard to stock described in section 1504(a)(4).",
    "Such term shall not include any interest in a partnership, or any debt instrument or other evidence of indebtedness, issued by the partnership, if 1 or more of the trades or businesses of the partnership are (or, without regard to the 5-year requirement under subsection (b)(2)(B), would be) taken into account by the distributing or controlled corporation, as the case may be, in determining whether the requirements of subsection (b) are met with respect to the distribution.",
    "The distributing or controlled corporation shall, for purposes of applying this subsection, be treated as owning its ratable share of the assets of any partnership described in subclause (I).",
    "For purposes of this subsection—",
    "The term “50-percent or greater interest” has the meaning given such term by subsection (d)(4).",
    "The rules of section 318 shall apply for purposes of determining ownership of stock for purposes of this paragraph.",
    "For purposes of this subsection, the term “transaction” includes a series of transactions.",
    "The Secretary shall prescribe such regulations as may be necessary to carry out, or prevent the avoidance of, the purposes of this subsection, including regulations—",
    "to carry out, or prevent the avoidance of, the purposes of this subsection in cases involving—",
    "the use of related persons, intermediaries, pass-thru entities, options, or other arrangements, and",
    "the treatment of assets unrelated to the trade or business of a corporation as investment assets if, prior to the distribution, investment assets were used to acquire such unrelated assets,",
    "which in appropriate cases exclude from the application of this subsection a distribution which does not have the character of a redemption which would be treated as a sale or exchange under section 302, and",
    "which modify the application of the attribution rules applied for purposes of this subsection.",
    "This section (and so much of section 356 as relates to this section) shall not apply to any distribution if either the distributing corporation or controlled corporation is a real estate investment trust.",
    "Paragraph (1) shall not apply to any distribution if, immediately after the distribution, the distributing corporation and the controlled corporation are both real estate investment trusts.",
    "Paragraph (1) shall not apply to any distribution if—",
    "the distributing corporation has been a real estate investment trust at all times during the 3-year period ending on the date of such distribution,",
    "the controlled corporation has been a taxable REIT subsidiary (as defined in section 856( l )) of the distributing corporation at all times during such period, and",
    "the distributing corporation had control (as defined in section 368(c) applied by taking into account stock owned directly or indirectly, including through one or more corporations or partnerships, by the distributing corporation) of the controlled corporation at all times during such period.",
    "A controlled corporation will be treated as meeting the requirements of clauses (ii) and (iii) if the stock of such corporation was distributed by a taxable REIT subsidiary in a transaction to which this section (or so much of section 356 as relates to this section) applies and the assets of such corporation consist solely of the stock or assets held by one or more taxable REIT subsidiaries of the distributing corporation meeting the requirements of clauses (ii) and (iii). For purposes of clause (iii), control of a partnership means ownership of at least 80 percent of the profits interest and at least 80 percent of the capital interests."]
  -- CA:24455@RTC24455.201376190
  | .deemed24455 =>
    ["(a) The Franchise Tax Board may include in the gross income of the taxpayer (or a member of the taxpayer’s combined reporting group) in that taxable year the taxpayer’s pro rata share (or the pro rata share of a member of the taxpayer’s combined reporting group) of any of those insurers’ current earnings and profits in that taxable year, but not to exceed an amount equal to the specific insurer’s net income attributable to investment income for that year minus that insurer’s net written premiums received in that same taxable year, if all of the following apply:",
    "(1) For any taxable year an insurer is a member of a taxpayer’s commonly controlled group.",
    "(2) The ratio of the five-year average net written premiums to the five-year average total income of all insurers in the commonly controlled group is equal to or less than 0.10 (or, for taxable years beginning on or after January 1, 2008, 0.15).",
    "(3) The accumulation of earnings and profits of the insurers in the commonly controlled group had a substantial purpose of avoidance of taxes on, according to, or measured by income, of this state or any other state.",
    "The amount so included shall be treated as a dividend received from an insurance company during the taxable year, and to the extent applicable, Section 24410 shall apply to that amount.",
    "(b) If the insurer members of the commonly controlled group constitute a predominantly captive insurance group (as defined in paragraph (6) of subdivision (e)), then the ratio described in subdivision (a) shall be 0.40.",
    "(c) To the extent that amounts are included in the gross income of a taxpayer (or a member of the taxpayer’s combined reporting group) pursuant to subdivision (a), those amounts shall not again be considered as investment income in the application of the ratio described in paragraph (2) of subdivision (a).",
    "(d) The amounts included in gross income under subdivision (a) shall not again be included in gross income when subsequent distributions are made to the taxpayer (or a member of the taxpayer’s combined reporting group), or another taxpayer that acquires an interest in the stock of the taxpayer (or a member of the taxpayer’s combined reporting group with respect to which subdivision (a) was applied), or any successor or assign of the respective taxpayers (or a member of the taxpayer’s combined reporting group) described in this subdivision. For purposes of applying this subdivision, distributions from an insurer shall be considered first made from amounts included under subdivision (a).",
    "(e) For purposes of this section, the following definitions shall apply:",
    "(1) Except as otherwise provided, the phrases “net written premiums,” “five-year average net written premiums” and the “five-year average total income” shall each have the same meaning, respectively, as applicable for purposes of subdivision (c) of Section 24410, whether or not a dividend is actually received from any insurer member of the taxpayer’s commonly controlled group in that taxable year.",
    "(2) “Net income attributable to investment income” means net income of the insurer multiplied by a ratio, the numerator of which is the insurer’s gross investment income from interest, dividends (other than dividends from members of the taxpayer’s commonly controlled group), rent, and realized gains or losses, and the denominator of which is the insurer’s gross income (other than dividends from members of the taxpayer’s commonly controlled group) from all sources. In the application of the preceding sentence, if an insurer is required to file a Statutory Annual Statement pursuant to the Annual Statement Instructions and Accounting Practices and Procedures Manual promulgated by the National Association of Insurance Commissioners, “net income” means net income required to be reported in the insurer’s Statutory Annual Statement.",
    "(3) An insurer is any insurer within the meaning of Section 28 of Article XIII of the California Constitution, whether or not the insurer is engaged in business in California.",
    "(4) The phrase “commonly controlled group” shall have the same meaning as that phrase has under Section 25105.",
    "(5) The phrase “combined reporting group” means those corporations whose income is required to be included in the same combined report pursuant to Section 25101 or 25110.",
    "(6) A “predominantly captive insurance group” means the insurer members of a commonly controlled group where the insurers receive more than 50 percent of their net written premiums (without regard to the weighting factors in paragraph (1) of subdivision (e) of Section 24410) from members of the commonly controlled group or the ratios in clause (i) or clause (ii) of subparagraph (B) of paragraph (1) of subdivision (d) of Section 24410 is greater than 50 percent. The provisions of paragraph (4) of subdivision (d) of Section 24410 shall apply for purposes of this paragraph.",
    "(7) (A) The taxpayer’s “pro rata share” of the current earnings and profits of an insurer member of a commonly controlled group is the amount that would have been received as a dividend by the taxpayer (or a member of the taxpayer’s combined reporting group) if both of the following apply:",
    "(i) The insurer had directly distributed its current earnings and profits with respect to its stock held by the taxpayer (or member of the taxpayer’s combined reporting group).",
    "(ii) In the case of an insurer holding the stock of another insurer, all other insurer members of the taxpayer’s commonly controlled group had distributed the same current earnings and profits with respect to their stock, in the same taxable year, until amounts were received as a dividend by the taxpayer (or a member of the taxpayer’s combined reporting group) from an insurer member of the commonly controlled group.",
    "(B) In the application of this section, amounts treated as a dividend received by a partnership shall be considered a dividend received by each partner that is a member of the commonly controlled group, either directly or through a series of tiered partnerships.",
    "(f) The Franchise Tax Board may prescribe those regulations that are appropriate to describe conditions under which the accumulation of earnings and profits of those insurers described in paragraph (2) of subdivision (a) do not have the substantial purpose of avoidance of taxes on, according to, or measured by income, of this state or any other state.",
    "(g) If this section or any portion of this section is held invalid, or the application of this section to any person or circumstance is held invalid, that invalidity shall not affect other provisions of the act adding this section, or the provisions of this section that are severable."]
  -- CA:24465@RTC24465.2025231107
  | .transfer24465 =>
    ["(a) (1) If, in connection with any exchange described in Section 332, 351, 354, 356, or 361 of the Internal Revenue Code, a taxpayer transfers property to an insurer, the insurer shall not, for purposes of determining the extent to which gain shall be recognized on that transfer, be considered to be a corporation for purposes of this part.",
    "(2) Paragraph (1) shall not apply to any of the following types of transactions, unless that transaction has the effect (directly or indirectly) of transferring appreciated property from a taxpayer subject to tax under this part (or a member of the taxpayer’s combined reporting group) to an insurer:",
    "(A) An exchange or transfer pursuant to Section 368(a)(2)(D) or Section 368(a)(2)(E) of the Internal Revenue Code.",
    "(B) A transfer of stock in an 80 percent-owned insurer for the purpose of filing a consolidated tax return or for financial or regulatory reporting.",
    "(C) A transfer or exchange of publicly owned stock of the parent corporation.",
    "(3) If a transaction described in paragraph (2) would qualify under that paragraph but for the fact that the transaction has the effect (directly or indirectly) of transferring appreciated property from a taxpayer subject to tax under this part (or a member of the taxpayer’s combined reporting group) to an insurer, then, if the property is used in the active trade or business of the insurer, subdivision (b) shall be deemed to apply to that transfer.",
    "(4) For purposes of this subdivision, “appreciated property” means property whose fair market value, as of the date of the transfer subject to this section, exceeds its adjusted basis as of that date.",
    "(b) (1) Except as provided in subdivision (c), or as otherwise provided by regulations prescribed by the Franchise Tax Board, if property subject to paragraph (1) of subdivision (a) or to subdivision (g) is transferred to an insurer for use in the active conduct of a trade or business of the insurer, then any gain otherwise required to be recognized under that subdivision shall be deferred until the date that the property is no longer owned by an insurer in the taxpayer’s commonly controlled group (or a member of the taxpayer’s combined reporting group), or the property is no longer used in the active conduct of the insurer’s trade or business (or the trade or business of another member in the taxpayer’s combined reporting group), or the holder of the property is no longer held by an insurer in the commonly controlled group of the transferor (or a member of the taxpayer’s combined reporting group).",
    "(2) Any of the events described in paragraph (1) shall be treated as a disposition of the property under this subdivision, irrespective of whether any other provision in this part or in the Internal Revenue Code would otherwise permit nonrecognition treatment of the transaction described in this subdivision.",
    "(3) Notwithstanding paragraph (2) of this subdivision, an insurer that becomes a member of the taxpayer’s commonly controlled group or a corporation that becomes a member of the taxpayer’s combined reporting group, as a result of a transaction of which a transfer referred to in this subdivision is a part, shall be treated as a member of the taxpayer’s commonly controlled group or a member of the taxpayer’s combined reporting group at the time of the transfer for purposes of this subdivision.",
    "(4) For purposes of this subdivision, stock of an insurance subsidiary constitutes property used in the active trade or business of the insurer.",
    "(5) If the deferred gain required to be taken into account under this subdivision is business income (as defined by subdivision (a) of Section 25120), the gain shall be apportioned using the apportionment percentage for the taxable year that the gain is required to be taken into account under this subdivision. Except as provided in regulations under Section 25137, for purposes of the sales factor for that taxable year, the transaction giving rise to that gain shall be treated as a sale occurring in the taxable year the gain is taken into account. The amount of any gain required to be recognized under this subdivision upon any disposition described in this subdivision shall not exceed the lesser of the deferred gain or the gain realized in the transaction in which gain is required to be recognized under this subdivision.",
    "(6) For purposes of computing the amount of gain required to be recognized under this subdivision, appropriate adjustments may be made, pursuant to regulations issued by the Franchise Tax Board, to the basis of stock to reflect the disallowance of any expenses under paragraph (2) of subdivision (b) of Section 24425.",
    "(c) The Franchise Tax Board may prescribe regulations providing for an annual reporting requirement in the form of a statement or other form, to be attached to the transferor taxpayer’s return, regarding the current ownership of any property for which any gains were previously deferred pursuant to subdivision (b). If the transferor taxpayer fails to provide any information required by the Franchise Tax Board pursuant to the preceding sentence, the Franchise Tax Board may, in lieu of the year described by subdivision (b), require that the transferor taxpayer take those gains into account in the first taxable year in which the current ownership of the property is not reported. The preceding sentence shall not apply so long as the property is still owned by the transferee and the failure to provide the information was due to reasonable cause and not willful neglect. Notwithstanding any other provision of law, if a taxpayer fails to satisfy the reporting requirements of this subdivision, then a notice of proposed deficiency assessment resulting from adjustments attributable to gains previously deferred pursuant to subdivision (b) with respect to which the reporting requirements were not satisfied may be mailed to the taxpayer within four years from the date on which the reporting requirements are satisfied by the taxpayer.",
    "(d) Subdivision (b) shall not apply to any property described by Section 367(a)(3)(B) of the Internal Revenue Code as it read on January 1, 2015.",
    "(e) Except as provided by regulations prescribed by the Franchise Tax Board, a transfer by a taxpayer of an interest in a partnership to an insurer in a transaction described in subdivision (a) shall be treated as a transfer to that insurer of the taxpayer’s pro rata share of the assets of the partnership.",
    "(f) For purposes of this section, any distribution described by Section 355 of the Internal Revenue Code (or so much of Section 356 of the Internal Revenue Code as it relates to Section 355 of the Internal Revenue Code) shall be treated as an exchange under this section, whether or not the distribution is an exchange. This subdivision shall not apply to any distribution in which either of the following applies:",
    "(1) The distributing corporation is an insurer.",
    "(2) The distributee is a person other than an insurer.",
    "(g) For purposes of this part, any transfer of property to an insurer as a contribution to capital of that insurer by one or more persons who, immediately after the transfer, own (within the meaning of Section 318 of the Internal Revenue Code) stock possessing at least 80 percent of the total combined voting power of all classes of stock of that insurer that are entitled to vote shall be treated as an exchange of that property for stock of the insurer equal in value to the fair market value of the property transferred.",
    "(h) (1) In the case of any distribution described in Section 355 of the Internal Revenue Code (or so much of Section 356 of the Internal Revenue Code as it relates to Section 355 of the Internal Revenue Code) by a taxpayer to an insurer, to the extent provided in regulations prescribed by the Franchise Tax Board, gain shall be recognized under principles similar to the principles of this section.",
    "(2) In the case of any liquidation to which Section 332 of the Internal Revenue Code applies, except as provided in regulations prescribed by the Franchise Tax Board, both of the following shall apply:",
    "(A) Sections 337(a) and 337(b)(1) of the Internal Revenue Code shall not apply, where the 80-percent distributee is an insurer.",
    "(B) Where the distributor is an insurer, the distributee shall treat the distribution as a distribution from the insurer’s earnings and profits, to the extent thereof.",
    "(3) For purposes of the preceding paragraph, the deemed distribution from earnings and profits shall be treated as a dividend eligible for a deduction, to the extent otherwise provided in Section 24410, as if actually distributed as a dividend.",
    "(i) For purposes of this section, the following definitions shall apply:",
    "(1) An insurer is any insurer within the meaning of Section 28 of Article XIII of the California Constitution, whether or not the insurer is engaged in business in California.",
    "(2) The phrase “commonly controlled group” shall have the same meaning as that phrase has under Section 25105.",
    "(3) The phrase “combined reporting group” means those corporations whose income is required to be included in the same combined report pursuant to Section 25101 or 25110.",
    "(j) The Franchise Tax Board may prescribe any regulations that may be appropriate to carry out the purpose of this section, which purpose is to prevent the removal of gain inherent in property at the time of a transfer from taxation under this part. Those regulations may provide for appropriate adjustments to the amount of deferred income described in subdivision (b) to avoid the double inclusion of income for situations, including but not limited to, the property transferred to an insurer member of the commonly controlled group is later acquired by a noninsurer member of the taxpayer’s combined reporting group.",
    "(k) Upon an adequate showing by a taxpayer that a transaction referred to in subdivision (a) or (h) would not violate the purposes of this section to prevent the removal of gain inherent in property at the time of a transfer from taxation under this part, the Franchise Tax Board may grant relief from the application of this section. In an appeal filed with the State Board of Equalization, or an action filed under Section 19382 or 19385, the State Board of Equalization or the court, as the case may be, shall have jurisdiction to grant that relief only upon a specific finding that the transfer did not remove gain inherent in property at the time of transfer from taxation under this part.",
    "(l) This section applies to transactions entered into on or after June 23, 2004, or transactions entered into after June 23, 2004, pursuant to a binding written contract in existence on June 23, 2004. For purposes of this subdivision, transactions entered into on or after June 23, 2004, that were given final approval by a regulatory insurance commissioner before June 23, 2004, shall be considered a transaction entered into before June 23, 2004, pursuant to a binding written contract in existence on June 23, 2004."]
  -- US:542
  | .grouped542 =>
    ["For purposes of this subtitle, the term “personal holding company” means any corporation (other than a corporation described in subsection (c)) if—",
    "At least 60 percent of its adjusted ordinary gross income (as defined in section 543(b)(2)) for the taxable year is personal holding company income (as defined in section 543(a)), and",
    "At any time during the last half of the taxable year more than 50 percent in value of its outstanding stock is owned, directly or indirectly, by or for not more than 5 individuals. For purposes of this paragraph, an organization described in section 401(a), 501(c)(17), or 509(a) or a portion of a trust permanently set aside or to be used exclusively for the purposes described in section 642(c) or a corresponding provision of a prior income tax law shall be considered an individual.",
    "In the case of an affiliated group of corporations filing or required to file a consolidated return under section 1501 for any taxable year, the adjusted ordinary gross income requirement of subsection (a)(1) of this section shall, except as provided in paragraphs (2) and (3), be applied for such year with respect to the consolidated adjusted ordinary gross income and the consolidated personal holding company income of the affiliated group. No member of such an affiliated group shall be considered to meet such adjusted ordinary gross income requirement unless the affiliated group meets such requirement.",
    "Paragraph (1) shall not apply to an affiliated group of corporations if—",
    "any member of the affiliated group of corporations (including the common parent corporation) derived 10 percent or more of its adjusted ordinary gross income for the taxable year from sources outside the affiliated group, and",
    "80 percent or more of the amount described in subparagraph (A) consists of personal holding company income (as defined in section 543).",
    "For purposes of this paragraph, section 543 shall be applied as if the amount described in subparagraph (A) were the adjusted ordinary gross income of the corporation.",
    "Paragraph (1) shall not apply to an affiliated group of corporations if any member of the affiliated group (including the common parent corporation) is a corporation excluded from the definition of personal holding company under subsection (c).",
    "In applying paragraph (2) (A) and (B), personal holding company income and adjusted ordinary gross income shall not include dividends received by a common parent corporation from another corporation if—",
    "the common parent corporation owns, directly or indirectly, more than 50 percent of the outstanding voting stock of such other corporation, and",
    "such other corporation is not a personal holding company for the taxable year in which the dividends are paid.",
    "In the case of an affiliated group of corporations filing or required to file a consolidated return under section 1501 for any taxable year, there shall be excluded from consolidated personal holding company income and consolidated adjusted ordinary gross income for purposes of this part dividends received by a member of the affiliated group from a life insurance company taxable under section 801 that is not a member of the affiliated group solely by reason of the application of paragraph (2) of subsection (b) of section 1504.",
    "The term “personal holding company” as defined in subsection (a) does not include—",
    "a corporation exempt from tax under subchapter F (sec. 501 and following);",
    "a bank as defined in section 581, or a domestic building and loan association within the meaning of section 7701(a)(19);",
    "a life insurance company;",
    "a surety company;",
    "a foreign corporation;",
    "a lending or finance company if—",
    "60 percent or more of its ordinary gross income (as defined in section 543(b)(1)) is derived directly from the active and regular conduct of a lending or finance business;",
    "the personal holding company income for the taxable year (computed without regard to income described in subsection (d)(3) and income derived directly from the active and regular conduct of a lending or finance business, and computed by including as personal holding company income the entire amount of the gross income from rents, royalties, produced film rents, and compensation for use of corporate property by shareholders) is not more than 20 percent of the ordinary gross income;",
    "the sum of the deductions which are directly allocable to the active and regular conduct of its lending or finance business equals or exceeds the sum of—",
    "15 percent of so much of the ordinary gross income derived therefrom as does not exceed $500,000, plus",
    "5 percent of so much of the ordinary gross income derived therefrom as exceeds $500,000; and",
    "the loans to a person who is a shareholder in such company during the taxable year by or for whom 10 percent or more in value of its outstanding stock is owned directly or indirectly (including, in the case of an individual, stock owned by members of his family as defined in section 544(a)(2)), outstanding at any time during such year do not exceed $5,000 in principal amount;",
    "a small business investment company which is licensed by the Small Business Administration and operating under the Small Business Investment Act of 1958 ( 15 U.S.C. 661 and following) and which is actively engaged in the business of providing funds to small business concerns under that Act. This paragraph shall not apply if any shareholder of the small business investment company owns at any time during the taxable year directly or indirectly (including, in the case of an individual, ownership by the members of his family as defined in section 544(a)(2)) a 5 per centum or more proprietary interest in a small business concern to which funds are provided by the investment company or 5 per centum or more in value of the outstanding stock of such concern; and",
    "a corporation which is subject to the jurisdiction of the court in a title 11 or similar case (within the meaning of section 368(a)(3)(A)) unless a major purpose of instituting or continuing such case is the avoidance of the tax imposed by section 541.",
    "Except as provided in subparagraph (B), for purposes of subsection (c)(6), the term “lending or finance business” means a business of—",
    "making loans,",
    "purchasing or discounting accounts receivable, notes, or installment obligations,",
    "rendering services or making facilities available in connection with activities described in clauses (i) and (ii) carried on by the corporation rendering services or making facilities available, or",
    "rendering services or making facilities available to another corporation which is engaged in the lending or finance business (within the meaning of this paragraph), if such services or facilities are related to the lending or finance business (within such meaning) of such other corporation and such other corporation and the corporation rendering services or making facilities available are members of the same affiliated group (as defined in section 1504).",
    "For purposes of subparagraph (A), the term “lending or finance business” does not include the business of—",
    "making loans, or purchasing or discounting accounts receivable, notes, or installment obligations, if (at the time of the loan, purchase, or discount) the remaining maturity exceeds 144 months; unless—",
    "the loans, notes, or installment obligations are evidenced or secured by contracts of conditional sale, chattel mortgages, or chattel lease agreements arising out of the sale of goods or services in the course of the borrower’s or transferor’s trade or business, or",
    "the loans, notes, or installment obligations are made or acquired by the taxpayer and meet the requirements of subparagraph (C), or",
    "making loans evidenced by, or purchasing, certificates of indebtedness issued in a series, under a trust indenture, and in registered form or with interest coupons attached.",
    "For purposes of clause (i), the remaining maturity shall be treated as including any period for which there may be a renewal or extension under the terms of an option exercisable by the borrower.",
    "For purposes of subparagraph (B)(i), a loan, note, or installment obligation meets the requirements of this subparagraph if it is made under an agreement—",
    "under which the creditor agrees to make loans or advances (not in excess of an agreed upon maximum amount) from time to time to or for the account of the debtor upon request, and",
    "under which the debtor may repay the loan or advance in full or in installments.",
    "For purposes of subsection (c)(6)(C), the deductions which may be taken into account shall include only—",
    "deductions which are allowable only by reason of section 162 or section 404, except there shall not be included any such deduction in respect of compensation for personal services rendered by shareholders (including members of the shareholder’s family as described in section 544(a)(2)), and",
    "deductions allowable under section 167, and deductions allowable under section 164 for real property taxes, but in either case only to the extent that the property with respect to which such deductions are allowable is used directly in the active and regular conduct of the lending or finance business.",
    "For purposes of subsection (c)(6)(B), in the case of a lending or finance company which meets the requirements of subsection (c)(6)(A), there shall not be treated as personal holding company income the lawful income received from a corporation which meets the requirements of subsection (c)(6) and which is a member of the same affiliated group (as defined in section 1504) of which such company is a member."]
  -- US:544
  | .traced544 =>
    ["For purposes of determining whether a corporation is a personal holding company, insofar as such determination is based on stock ownership under section 542(a)(2), section 543(a)(7), section 543(a)(6), or section 543(a)(4)—",
    "Stock owned, directly or indirectly, by or for a corporation, partnership, estate, or trust shall be considered as being owned proportionately by its shareholders, partners, or beneficiaries.",
    "An individual shall be considered as owning the stock owned, directly or indirectly, by or for his family or by or for his partner. For purposes of this paragraph, the family of an individual includes only his brothers and sisters (whether by the whole or half blood), spouse, ancestors, and lineal descendants.",
    "If any person has an option to acquire stock, such stock shall be considered as owned by such person. For purposes of this paragraph, an option to acquire such an option, and each one of a series of such options, shall be considered as an option to acquire such stock.",
    "Paragraphs (2) and (3) shall be applied—",
    "for purposes of the stock ownership requirement provided in section 542(a)(2), if, but only if, the effect is to make the corporation a personal holding company;",
    "for purposes of section 543(a)(7) (relating to personal service contracts), of section 543(a)(6) (relating to use of property by shareholders), or of section 543(a)(4) (relating to copyright royalties), if, but only if, the effect is to make the amounts therein referred to includible under such paragraph as personal holding company income.",
    "Stock constructively owned by a person by reason of the application of paragraph (1) or (3), shall, for purposes of applying paragraph (1) or (2), be treated as actually owned by such person; but stock constructively owned by an individual by reason of the application of paragraph (2) shall not be treated as owned by him for purposes of again applying such paragraph in order to make another the constructive owner of such stock.",
    "If stock may be considered as owned by an individual under either paragraph (2) or (3) it shall be considered as owned by him under paragraph (3).",
    "Outstanding securities convertible into stock (whether or not convertible during the taxable year) shall be considered as outstanding stock—",
    "for purposes of the stock ownership requirement provided in section 542(a)(2), but only if the effect of the inclusion of all such securities is to make the corporation a personal holding company;",
    "for purposes of section 543(a)(7) (relating to personal service contracts), but only if the effect of the inclusion of all such securities is to make the amounts therein referred to includible under such paragraph as personal holding company income;",
    "for purposes of section 543(a)(6) (relating to the use of property by shareholders), but only if the effect of the inclusion of all such securities is to make the amounts therein referred to includible under such paragraph as personal holding company income; and",
    "for purposes of section 543(a)(4) (relating to copyright royalties), but only if the effect of the inclusion of all such securities is to make the amounts therein referred to includible under such paragraph as personal holding company income.",
    "The requirement in paragraphs (1), (2), (3), and (4) that all convertible securities must be included if any are to be included shall be subject to the exception that, where some of the outstanding securities are convertible only after a later date than in the case of others, the class having the earlier conversion date may be included although the others are not included, but no convertible securities shall be included unless all outstanding securities having a prior conversion date are also included."]
  -- CA:23101@RTC23101.20123
  | .nexus23101 =>
    ["(a) “Doing business” means actively engaging in any transaction for the purpose of financial or pecuniary gain or profit.",
    "(b) For taxable years beginning on or after January 1, 2011, a taxpayer is doing business in this state for a taxable year if any of the following conditions has been satisfied:",
    "(1) The taxpayer is organized or commercially domiciled in this state.",
    "(2) Sales, as defined in subdivision (e) or (f) of Section 25120 as applicable for the taxable year, of the taxpayer in this state exceed the lesser of five hundred thousand dollars ($500,000) or 25 percent of the taxpayer’s total sales. For purposes of this paragraph, sales of the taxpayer include sales by an agent or independent contractor of the taxpayer. For purposes of this paragraph, sales in this state shall be determined using the rules for assigning sales under Sections 25135 and 25136 and the regulations thereunder, as modified by regulations under Section 25137.",
    "(3) The real property and tangible personal property of the taxpayer in this state exceed the lesser of fifty thousand dollars ($50,000) or 25 percent of the taxpayer’s total real property and tangible personal property. The value of real and tangible personal property and the determination of whether property is in this state shall be determined using the rules contained in Sections 25129 to 25131, inclusive, and the regulations thereunder, as modified by regulation under Section 25137.",
    "(4) The amount paid in this state by the taxpayer for compensation, as defined in subdivision (c) of Section 25120, exceeds the lesser of fifty thousand dollars ($50,000) or 25 percent of the total compensation paid by the taxpayer. Compensation in this state shall be determined using the rules for assigning payroll contained in Section 25133 and the regulations thereunder, as modified by regulations under Section 25137.",
    "(c) (1) The Franchise Tax Board shall annually revise the amounts in paragraphs (2), (3), and (4) of subdivision (b) in accordance with subdivision (h) of Section 17041.",
    "(2) For purposes of the adjustment required by paragraph (1), subdivision (h) of Section 17041 shall be applied by substituting “2012” in lieu of “1988.”",
    "(d) The sales, property, and payroll of the taxpayer include the taxpayer’s pro rata or distributive share of pass-through entities. For purposes of this subdivision, “pass-through entities” means a partnership or an “S” corporation."]
  -- CA:23101.5@RTC23101.5.199387737.5
  | .purchasing231015 =>
    ["(a) The Franchise Tax Board may determine that a corporation is not doing business in this state for purposes of this chapter or deriving income from sources within this state for purposes of Chapter 3 (commencing with Section 23501) if its only activities within this state are either or both of the following:",
    "(1) The purchase of personal property or services solely for its own use or use by its affiliate outside this state if:",
    "(A) The corporation does not have more than 100 employees in this state, whose duties are limited to solicitation, negotiation, liaison, monitoring, auditing, and inspecting the personal property or services acquired, or providing technical advice with respect to its requirements, and",
    "(B) The corporation does not have more than 200 employees in this state, whose duties are limited to solicitation, negotiation, liaison, monitoring, auditing, and inspecting the personal property or services acquired, or providing technical advice with respect to its requirements, and the personal property or services purchased by the corporation or its affiliate are used for the construction or modification of a physical plant or facility located outside the state, and",
    "(C) The combined number of employees in this state pursuant to subparagraphs (A) and (B) does not exceed 200.",
    "(2) The presence of employees in this state only for the purpose of attending a public or private school, college, or university.",
    "(b) A corporation may petition the Franchise Tax Board for a determination in accord with procedures established by the Franchise Tax Board. The filing of that petition shall be deemed a waiver of the confidentiality provisions of Section 19542 with respect to the facts alleged in the petition and any additional evidence produced with respect to those facts.",
    "(c) If the determination is made, it shall remain in force for five years as long as the corporation continues to meet the above criteria. However, with respect to corporations meeting the above criteria on or before January 1, 1978, the determination shall remain in force indefinitely so long as the corporation continues to meet the above criteria.",
    "(d) The corporation shall annually confirm with the Franchise Tax Board within two months and 15 days after the close of its fiscal year, in the manner as the Franchise Tax Board may prescribe, that the facts relevant to the granting of the determination then in effect remain unchanged or shall state and explain any changes that have occurred since the preceding report was filed.",
    "(e) Where a corporation applying for or relying on the determination is engaged in a unitary business, the limitation of 100 or 200 employees, as applicable, that is specified in paragraph (1) of subdivision (a) shall apply to the aggregation of all corporations within the unitary group.",
    "(f) Each taxpayer that sells property or services to a corporation with more than 100 employees in this state, with respect to which the determination has been made, shall file annually with the Franchise Tax Board, in the manner as the Franchise Tax Board may prescribe, a report identifying the number of its employees within this state directly attributable to the construction or modification of a physical plant or facility located outside the state.",
    "(g) This section shall become operative on January 1, 1994."]
  -- CA:23102@RTC23102.195172
  | .shares23102 =>
    ["Any corporation holding or organized to hold stock or bonds of any other corporation or corporations, and not trading in stock or bonds or other securities held, and engaging in no activities other than the receipt and disbursement of dividends from stock or interest from bonds, is not a corporation doing business in this State for the purposes of this chapter."]
  -- CA:23104@RTC23104.200086245
  | .convention23104 =>
    ["(a) For purposes of this part only, any corporation that is not incorporated under the laws of this state and whose sole activity in this state is engaging in convention and trade show activities, as described in Section 513(d)(3)(A) of the Internal Revenue Code, for seven or fewer calendar days, or any portion thereof, during the taxable year and that does not derive more than ten thousand dollars ($10,000) of gross income reportable to this state from those activities during that taxable year is not a corporation doing business in this state.",
    "(b) For purposes of this section, the determination of gross income reportable to this state of a taxpayer shall be made by including the gross income reportable to this state of each member of the “commonly controlled group” (as defined by Section 25105) of which the taxpayer is a member."]
  -- CA:23113@RTC23113.1949557
  | .duration23113 =>
    ["The tax imposed under this chapter shall attach whether a taxpayer has a taxable year of twelve months or less."]
  -- CA:23114@RTC23114.20034557
  | .dormant23114 =>
    ["(a) A corporation shall not be subject to the taxes imposed by this chapter if the corporation did no business in this state during the taxable year and the taxable year was 15 days or less.",
    "(b) The period of time for which a corporation is not subject to taxes imposed by this chapter as provided in subdivision (a) may not be considered a taxable year for purposes of subdivision (e) or paragraph (1) of subdivision (f) of Section 23153."]
  -- CA:23153@RTC23153.20194212
  | .minimum23153 =>
    ["(a) Every corporation described in subdivision (b) shall be subject to the minimum franchise tax specified in subdivision (d) from the earlier of the date of incorporation, qualification, or commencing to do business within this state, until the effective date of dissolution or withdrawal as provided in Section 23331 or, if later, the date the corporation ceases to do business within the limits of this state.",
    "(b) Unless expressly exempted by this part or the California Constitution, subdivision (a) shall apply to each of the following:",
    "(1) Every corporation that is incorporated under the laws of this state.",
    "(2) Every corporation that is qualified to transact intrastate business in this state pursuant to Chapter 21 (commencing with Section 2100) of Division 1 of Title 1 of the Corporations Code.",
    "(3) Every corporation that is doing business in this state.",
    "(c) The following entities are not subject to the minimum franchise tax specified in this section:",
    "(1) Credit unions.",
    "(2) Nonprofit cooperative associations organized pursuant to Chapter 1 (commencing with Section 54001) of Division 20 of the Food and Agricultural Code that have been issued the certificate of the board of supervisors prepared pursuant to Section 54042 of the Food and Agricultural Code. The association shall be exempt from the minimum franchise tax for five consecutive taxable years, commencing with the first taxable year for which the certificate is issued pursuant to subdivision (b) of Section 54042 of the Food and Agricultural Code. This paragraph only applies to nonprofit cooperative associations organized on or after January 1, 1994.",
    "(d) (1) Except as provided in paragraph (2), paragraph (1) of subdivision (f) of Section 23151, paragraph (1) of subdivision (f) of Section 23181, and paragraph (1) of subdivision (c) of Section 23183, corporations subject to the minimum franchise tax shall pay annually to the state a minimum franchise tax of eight hundred dollars ($800).",
    "(2) The minimum franchise tax shall be twenty-five dollars ($25) for each of the following:",
    "(A) A corporation formed under the laws of this state whose principal business when formed was gold mining, which is inactive and has not done business within the limits of the state since 1950.",
    "(B) A corporation formed under the laws of this state whose principal business when formed was quicksilver mining, which is inactive and has not done business within the limits of the state since 1971, or has been inactive for a period of 24 consecutive months or more.",
    "(3) For purposes of paragraph (2), a corporation shall not be considered to have done business if it engages in business other than mining.",
    "(e) Notwithstanding subdivision (a), for taxable years beginning on or after January 1, 1999, and before January 1, 2000, every “qualified new corporation” shall pay annually to the state a minimum franchise tax of five hundred dollars ($500) for the second taxable year. This subdivision shall apply to any corporation that is a qualified new corporation and is incorporated on or after January 1, 1999, and before January 1, 2000.",
    "(1) The determination of the gross receipts of a corporation, for purposes of this subdivision, shall be made by including the gross receipts of each member of the commonly controlled group, as defined in Section 25105, of which the corporation is a member.",
    "(2) “Gross receipts, less returns and allowances reportable to this state,” means the sum of the gross receipts from the production of business income, as defined in subdivision (a) of Section 25120, and the gross receipts from the production of nonbusiness income, as defined in subdivision (d) of Section 25120.",
    "(3) “Qualified new corporation” means a corporation that is incorporated under the laws of this state or has qualified to transact intrastate business in this state, that begins business operations at or after the time of its incorporation and that reasonably estimates that it will have gross receipts, less returns and allowances, reportable to this state for the taxable year of one million dollars ($1,000,000) or less. “Qualified new corporation” does not include any corporation that began business operations as a sole proprietorship, a partnership, or any other form of business entity prior to its incorporation. This subdivision shall not apply to any corporation that reorganizes solely for the purpose of reducing its minimum franchise tax.",
    "(4) This subdivision shall not apply to limited partnerships, as defined in Section 17935, limited liability companies, as defined in Section 17941, limited liability partnerships, as described in Section 17948, charitable organizations, as described in Section 23703, regulated investment companies, as defined in Section 851 of the Internal Revenue Code, real estate investment trusts, as defined in Section 856 of the Internal Revenue Code, real estate mortgage investment conduits, as defined in Section 860D of the Internal Revenue Code, qualified Subchapter S subsidiaries, as defined in Section 1361(b)(3) of the Internal Revenue Code, or to the formation of any subsidiary corporation, to the extent applicable.",
    "(5) For any taxable year beginning on or after January 1, 1999, and before January 1, 2000, if a corporation has qualified to pay five hundred dollars ($500) for the second taxable year under this subdivision, but in its second taxable year, the corporation’s gross receipts, as determined under paragraphs (1) and (2), exceed one million dollars ($1,000,000), an additional tax in the amount equal to three hundred dollars ($300) for the second taxable year shall be due and payable by the corporation on the due date of its return, without regard to extension, for that year.",
    "(f) (1) Notwithstanding subdivision (a), every corporation that incorporates or qualifies to do business in this state on or after January 1, 2000, shall not be subject to the minimum franchise tax for its first taxable year.",
    "(2) This subdivision shall not apply to limited partnerships, as defined in Section 17935, limited liability companies, as defined in Section 17941, limited liability partnerships, as described in Section 17948, charitable organizations, as described in Section 23703, regulated investment companies, as defined in Section 851 of the Internal Revenue Code, real estate investment trusts, as defined in Section 856 of the Internal Revenue Code, real estate mortgage investment conduits, as defined in Section 860D of the Internal Revenue Code, and qualified Subchapter S subsidiaries, as defined in Section 1361(b)(3) of the Internal Revenue Code, to the extent applicable.",
    "(3) This subdivision shall not apply to any corporation that reorganizes solely for the purpose of avoiding payment of its minimum franchise tax.",
    "(g) Notwithstanding subdivision (a), a domestic corporation, as defined in Section 167 of the Corporations Code, that files a certificate of dissolution in the office of the Secretary of State pursuant to subdivision (b) of Section 1905 of the Corporations Code, prior to its amendment by the act amending this subdivision, and that does not thereafter do business shall not be subject to the minimum franchise tax for taxable years beginning on or after the date of that filing.",
    "(h) The minimum franchise tax imposed by paragraph (1) of subdivision (d) shall not be increased by the Legislature by more than 10 percent during any calendar year.",
    "(i) (1) Notwithstanding subdivision (a), for taxable years beginning on or after January 1, 2020, a corporation that is a small business solely owned by a deployed member of the United States Armed Forces shall not be subject to the minimum franchise tax for any taxable year the owner is deployed and the corporation operates at a loss or ceases operation.",
    "(2) The Franchise Tax Board may promulgate regulations as necessary or appropriate to carry out the purposes of this subdivision, including a definition for “ceases operation.”",
    "(3) For the purposes of this subdivision, all of the following definitions apply:",
    "(A) “Deployed” means being called to active duty or active service during a period when a Presidential Executive order specifies that the United States is engaged in combat or homeland defense. “Deployed” does not include either of the following:",
    "(i) Temporary duty for the sole purpose of training or processing.",
    "(ii) A permanent change of station.",
    "(B) “Operates at a loss” means negative net income as defined in Section 24341.",
    "(C) “Small business” means a corporation with total income from all sources derived from, or attributable to, the state of two hundred fifty thousand dollars ($250,000) or less.",
    "(4) This subdivision shall become inoperative for taxable years beginning on or after January 1, 2030."]
  -- CA:23156@RTC23156.201686291
  | .relief23156 =>
    ["(a) The Franchise Tax Board shall abate, upon written request by a qualified nonprofit corporation, unpaid qualified taxes, interest, and penalties for the taxable years in which the qualified nonprofit corporation certifies, under penalty of perjury, that it was not doing business, within the meaning of subdivision (a) of Section 23101.",
    "(b) For purposes of this section:",
    "(1) “Qualified nonprofit corporation” means a nonprofit corporation identified in Section 5059, 5060, or 5061 of the Corporations Code or a foreign nonprofit corporation, as defined in Section 5053 of the Corporations Code that has qualified to transact intrastate business in this state and that satisfies any of the following conditions:",
    "(A) Was operating and previously obtained tax-exempt status with the Franchise Tax Board, but had its tax-exempt status revoked under subdivision (a) of Section 23777.",
    "(B) Was operating and previously obtained tax-exempt status with the Internal Revenue Service, but had its tax-exempt status revoked under Section 6033(j) of the Internal Revenue Code.",
    "(C) Was never doing business, within the meaning of subdivision (a) of Section 23101, in this state at any time after the time of its incorporation in this state.",
    "(2) “Qualified taxes, interest, and penalties” means tax imposed under Section 23153 and associated interest and penalties, and any penalties imposed under Section 19141. “Qualified taxes, interest, and penalties” does not include tax imposed under Section 23501 or 23731, or associated interest or penalties.",
    "(c) The qualified corporation must establish that it has ceased all business operations at the time of filing the request for abatement under this section.",
    "(d) (1) The abatement of unpaid qualified tax, interest, and penalties is conditioned on the dissolution of the qualified corporation within 12 months from the date of filing the request for abatement under this section.",
    "(2) If the qualified corporation is not dissolved within 12 months from the date of filing the request for abatement or restarts business operations at any time after requesting abatement under this section, the abatement of qualified tax, interest, and penalties under this section shall be canceled and the qualified taxes, interest, and penalties subject to that abatement shall be treated as if the abatement never occurred.",
    "(e) The Franchise Tax Board shall prescribe any rules and regulations that may be necessary or appropriate to implement this section. Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any standard, criterion, procedure, determination, rule, notice, or guideline established or issued by the Franchise Tax Board pursuant to this section."]
  -- US:11
  | .rate11 =>
    ["A tax is hereby imposed for each taxable year on the taxable income of every corporation.",
    "The amount of the tax imposed by subsection (a) shall be 21 percent of taxable income.",
    "Subsection (a) shall not apply to a corporation subject to a tax imposed by—",
    "section 594 (relating to mutual savings banks conducting life insurance business),",
    "subchapter L (sec. 801 and following, relating to insurance companies), or",
    "subchapter M (sec. 851 and following, relating to regulated investment companies and real estate investment trusts).",
    "In the case of a foreign corporation, the taxes imposed by subsection (a) and section 55 shall apply only as provided by section 882."]
  -- CA:23151@RTC23151.2015303484
  | .company23151 =>
    ["(a) With the exception of banks and financial corporations, every corporation doing business within the limits of this state and not expressly exempted from taxation by the provisions of the Constitution of this state or by this part, shall annually pay to the state, for the privilege of exercising its corporate franchises within this state, a tax according to or measured by its net income, to be computed at the rate of 7.6 percent upon the basis of its net income for the next preceding income year, or if greater, the minimum tax specified in Section 23153.",
    "(b) For calendar or fiscal years ending after June 30, 1973, the rate of tax shall be 9 percent instead of 7.6 percent as provided by subdivision (a).",
    "(c) For calendar or fiscal years ending in 1980 to 1986, inclusive, the rate of tax shall be 9.6 percent.",
    "(d) For calendar or fiscal years ending in 1987 to 1996, inclusive, and for any income year beginning before January 1, 1997, the tax rate shall be 9.3 percent.",
    "(e) For any income year beginning on or after January 1, 1997, and before the income year identified in subparagraph (A) of paragraph (1) of subdivision (f), the tax rate shall be 8.84 percent. The change in rate provided in this subdivision shall be made without proration otherwise required by Section 24251.",
    "(f) (1) For the first taxable year beginning on or after January 1, 2000, the tax imposed under this section shall be the sum of both of the following:",
    "(A) A tax according to or measured by net income, to be computed at the rate of 8.84 percent upon the basis of the net income for the next preceding income year, but not less than the minimum tax specified in Section 23153.",
    "(B) A tax according to or measured by net income, to be computed at the rate of 8.84 percent upon the basis of the net income for the first taxable year beginning on or after January 1, 2000, but not less than the minimum tax specified in Section 23153.",
    "(2) Except as provided in paragraph (1), for taxable years beginning on or after January 1, 2000, the tax imposed under this section shall be a tax according to or measured by net income, to be computed at the rate of 8.84 percent upon the basis of the net income for that taxable year, but not less than the minimum tax specified in Section 23153."]
  -- CA:23151.1@RTC23151.1.200086248
  | .start231511 =>
    ["Notwithstanding Section 23151, every corporation (except banks and financial corporations) doing business within the limits of this state and not exempted from taxation by the provisions of the Constitution of this state or by this part, shall annually pay to the state for the privilege of exercising its corporate franchises within this state, a tax determined as follows:",
    "(a) With respect to corporations, other than those described in subdivision (b), which commence doing business within the state after December 31, 1971, and before January 1, 2000, the tax for the taxable year of commencement, whether or not for 12 full months, shall be the minimum franchise tax prescribed in Section 23153.",
    "(b) If after December 31, 1972, a corporation commences to do business and ceases doing business in the same taxable year, the tax for that taxable year shall be according to or measured by its net income for the year, to be computed at the rate prescribed in Section 23151.",
    "(c) (1) With respect to taxable years beginning after December 31, 1972, and before January 1, 2000, other than the year of commencement described in subdivision (a) or (b) or the year of cessation described in subdivision (d), the tax for that taxable year shall be according to or measured by its net income for the next preceding taxable year, to be computed at the rate prescribed in Section 23151.",
    "(2) With respect to taxable years beginning on or after January 1, 2000, (other than the first taxable year beginning on or after that date), the tax for the taxable year (including the taxable year of commencement and the taxable year of cessation) shall be according to or measured by its net income for the taxable year to be computed at the rate prescribed in Section 23151.",
    "(d) With respect to corporations which cease doing business in a taxable year beginning after December 31, 1972, and before January 1, 2000, other than those described in subdivision (b), the tax for the taxable year of cessation shall be:",
    "(1) According to or measured by its net income for the next preceding taxable year, to be computed at the rate prescribed in Section 23151, plus",
    "(2) According to or measured by its net income for the taxable year during which the corporation ceased doing business, to be computed at the rate prescribed in Section 23151.",
    "(e) In any event, the tax for any taxable year shall not be less than the minimum tax provided for in Section 23153 for that taxable year."]
  -- CA:23151.2@RTC23151.2.200086249
  | .leave231512 =>
    ["Notwithstanding Section 23151, every corporation (except banks and financial corporations) not exempted from taxation by the provisions of the Constitution of this state or by this part which dissolves or withdraws, shall pay a tax for its taxable year of dissolution or withdrawal according to or measured by its net income for the taxable year in which it ceased doing business, unless that income has previously been included in the measure of tax for any taxable year, to be computed at the rate prescribed in Section 23151 for its taxable year of dissolution or withdrawal. In any event, the tax for the taxable year of its dissolution or withdrawal shall not be less than the minimum tax provided for in Section 23153 for that taxable year."]
  -- CA:23181@RTC23181.200086251
  | .bank23181 =>
    ["(a) Except as otherwise provided herein, an annual tax is hereby imposed upon every bank doing business within the limits of this state according to or measured by its net income, upon the basis of its net income for the next preceding income year at the rate provided under Section 23186.",
    "(b) If a bank commences to do business and ceases doing business in the same taxable year, the tax for such taxable year shall be according to or measured by its net income for such year, at the rate provided under Section 23186.",
    "(c) With respect to a bank, other than a bank described in subdivision (b), which ceases doing business after December 31, 1972, the tax for the taxable year of cessation shall be:",
    "(1) According to or measured by its net income for the next preceding income year, to be computed at the rate prescribed in Section 23186, plus",
    "(2) According to or measured by its net income for the income year during which the bank ceased doing business, to be computed at the rate prescribed in Section 23186.",
    "(d) In the case of a bank which ceased doing business before January 1, 1973, but dissolves or withdraws on such date or thereafter, the tax for the taxable year of dissolution or withdrawal shall be according to or measured by its net income for the income year during which the bank ceased doing business, unless such income has previously been included in the measure of tax for any taxable year, to be computed at the rate prescribed under Section 23186 for the taxable year of dissolution or withdrawal.",
    "(e) Commencing with income years ending in 1980, every bank shall pay to the state a minimum tax (determined in accordance with Section 23153) or the measured tax imposed on its income, whichever is greater.",
    "(f) (1) For the first taxable year beginning on or after January 1, 2000, the tax imposed under this section shall be the sum of both of the following:",
    "(A) A tax according to or measured by net income, to be computed at the rate provided under Section 23186 upon the basis of the net income for the next preceding income year, but not less than the minimum tax specified in Section 23153.",
    "(B) A tax according to or measured by net income, to be computed at the rate provided under Section 23186 upon the basis of the net income for the first taxable year beginning on or after January 1, 2000, but not less than the minimum tax specified in Section 23153.",
    "(2) Except as provided in paragraph (1), for taxable years beginning on or after January 1, 2000, the tax imposed under this section shall be a tax according to or measured by net income, to be computed at the rate provided under Section 23186 upon the basis of the net income for that taxable year, but not less than the minimum tax specified in Section 23153."]
  -- CA:23183@RTC23183.200086252
  | .financing23183 =>
    ["(a) For taxable years beginning before January 1, 2000, an annual tax is hereby imposed upon every financial corporation doing business within the limits of this state and taxable under the provisions of Section 27 of Article XIII of the Constitution of this state, for the privilege of exercising its corporate franchises within this state, according to or measured by its net income, upon the basis of its net income for the next preceding income year at the rate provided under Section 23186.",
    "(b) For purposes of this article, the term “financial corporation” does not include any corporation, including a wholly owned subsidiary of a bank or bank holding company, if the principal business activity of such entity consists of leasing tangible personal property.",
    "(c) (1) For the first taxable year beginning on or after January 1, 2000, the tax imposed under this section shall be the sum of both of the following:",
    "(A) A tax according to or measured by net income, to be computed at the rate provided under Section 23186 upon the basis of the net income for the next preceding income year, but not less than the minimum tax specified in Section 23153.",
    "(B) A tax according to or measured by net income, to be computed at the rate provided under Section 23186 upon the basis of the net income for the first taxable year beginning on or after January 1, 2000, but not less than the minimum tax specified in Section 23153.",
    "(2) Except as provided in paragraph (1), for taxable years beginning on or after January 1, 2000, the tax imposed under this section shall be a tax according to or measured by net income, to be computed at the rate provided under Section 23186 upon the basis of the net income for that taxable year, but not less than the minimum tax specified in Section 23153."]
  -- CA:23183.1@RTC23183.1.200086253
  | .start231831 =>
    ["Notwithstanding Section 23183, every financial corporation doing business within the limits of this state and not exempted from taxation by the Constitution of this state or by this part, shall annually pay to the state for the privilege of exercising its corporate franchises within this state, a tax determined as follows:",
    "(a) If a financial corporation commences to do business and ceases doing business in the same taxable year, the tax for that taxable year shall be according to or measured by its net income for that year, at the rate provided under Section 23186.",
    "(b) (1) With respect to taxable years beginning before January 1, 2000, other than the year of commencement described in subdivision (a) or the year of cessation described in subdivision (c), a tax according to or measured by its net income, to be computed at the rate prescribed in Section 23186 upon the basis of its net income for the next preceding income year.",
    "(2) With respect to taxable years beginning on or after January 1, 2000 (other than the first taxable year beginning on or after that date), the tax for the taxable year (including the taxable year of commencement and the taxable year of cessation) shall be a tax according to or measured by its net income, to be computed at the rate prescribed in Section 23186 upon the basis of its net income for the taxable year.",
    "(c) With respect to financial corporations, which cease doing business in a taxable year beginning before January 1, 2000, other than those described in subdivision (a), the tax for the taxable year of cessation shall be:",
    "(1) According to or measured by its net income for the next preceding income year to be computed at the rate prescribed in Section 23186, plus",
    "(2) According to or measured by its net income for the income year during which the financial corporation ceased doing business, to be computed at the rate prescribed in Section 23186."]
  -- CA:23183.2@RTC23183.2.200086254
  | .leave231832 =>
    ["Notwithstanding Section 23183, every financial corporation not exempted from taxation by the provisions of the Constitution of this state or by this part which dissolves or withdraws, shall pay a tax for its taxable year of dissolution or withdrawal according to or measured by its net income for the taxable year in which it ceased doing business, to be computed at the rate prescribed in Section 23186 for its taxable year of dissolution or withdrawal, unless the income has previously been included in the measure of tax for any taxable year."]
  -- CA:23186@RTC23186.200086255
  | .rate23186 =>
    ["For taxable years ending on or after December 31, 1995, the rate of tax on banks and financial corporations shall be the rate of tax specified in Section 23151, plus 2 percent."]
  -- CA:23501@RTC23501.199760573
  | .source23501 =>
    ["(a) There shall be imposed upon every corporation, other than a bank, for each taxable year, a tax at the rate of 7.6 percent upon its net income derived from sources within this state on or after January 1, 1937, other than income for any period for which the corporation is subject to taxation under Chapter 2 (commencing with Section 23101), according to or measured by its net income.",
    "(b) For calendar or fiscal years ending after June 30, 1973, the rate of tax shall be 9 percent instead of 7.6 percent as provided by subdivision (a).",
    "(c) For calendar or fiscal years ending after December 31, 1979, the rate of tax shall be the rate specified for those years by Section 23151."]
  -- CA:23504@RTC23504.19711304
  | .move23504 =>
    ["Where a corporation formerly subject to tax under Chapter 2 (commencing with Section 23101) becomes subject to tax under Chapter 3 (commencing with Section 23501), the tax for the year in which the change occurs will be assessed under Chapter 2 (commencing with Section 23101) and not under Chapter 3 (commencing with Section 23501). For years subsequent to the year in which the change occurs, the tax will be assessed under Chapter 3 (commencing with Section 23501)."]
  -- CA:23154@RTC23154.199549817
  | .levy23154 =>
    ["The tax imposed under this chapter is in lieu of all ad valorem taxes and assessments of every kind and nature upon the general corporate franchises of the corporations taxable under this chapter but is not in lieu of any taxes or assessments upon real property interests not otherwise exempted from taxation or assessment, that are created by special franchises owned, held, or used by those corporations. All those real property interests, not otherwise exempted from taxation or assessment that are created by those special franchises shall be assessed annually by the board, at their actual value, in the same manner as is provided for the assessment of other property to be assessed by that board under Section 19 of Article XIII of the California Constitution, and shall be subject to taxation to the same extent and in the same manner as other property assessed under that constitutional provision by the board. For purposes of assessing a real property interest pursuant to the preceding sentence, the value of intangible assets or rights shall not enhance or be reflected in the value of that real property interest, except that the real property interest may be assessed and valued by assuming the presence of intangible assets and rights necessary to put the real property interest to beneficial or productive use."]
  -- CA:23155@RTC23155.1977552
  | .posting23155 =>
    ["In the event that taxes, interest and penalties have been or shall be assessed against, paid by or collected from a taxpayer under a subdivision of Section 23151.1, which assessment, payment or collection should have been made under a different subdivision, such taxes, interest and penalties shall be considered as having been assessed, paid or collected under such different subdivision as of the date or dates they were made."]
  -- CA:23182@RTC23182.200154327
  | .retained23182 =>
    ["The tax imposed under this part upon banks and financial corporations is in lieu of all other taxes and licenses, state, county and municipal, upon the said banks and financial corporations except taxes upon their real property, local utility user taxes, sales and use taxes, state energy resources surcharge, state emergency telephone users surcharge, and motor vehicle and other vehicle registration license fees and any other tax or license fee imposed by the state upon vehicles, motor vehicles or the operation thereof.",
    "The changes in this section made by the 1979–80 Legislature with respect to sales and use taxes apply to taxable years beginning on and after January 1, 1980, and the remaining changes apply to taxable years beginning on and after January 1, 1981."]
  -- CA:23187@RTC23187.1949557
  | .receipt23187 =>
    ["Upon the request of a taxpayer under this chapter, the tax-collecting officer of a county, city, or other political subdivision of this State, shall furnish an official receipt for real and personal property taxes paid to him setting forth a description of such property, the assessed valuation thereof, the rate of tax, the amount of taxes paid, and the beginning and ending of the year for which the taxes are paid."]
  -- CA:23188@RTC23188.20004153
  | .posting23188 =>
    ["In the event that taxes, interest, or penalties have been or shall be assessed against, paid by, or collected from a taxpayer under a subdivision of Section 23181 or 23183.1, which assessment, payment, or collection should have been made under a different subdivision of those sections, the taxes, interest, or penalties shall be considered as having been assessed, paid, or collected under that different subdivision as of the date or dates they were made."]
  -- CA:23503@RTC23503.1949557
  | .offset23503 =>
    ["There shall be offset against the tax hereby imposed for any period the amount of any tax imposed on the taxpayer under Chapter 2 for the same period. In the event that taxes, interest and penalties have been or shall be assessed against, paid by or collected from a taxpayer under this chapter, which assessment, payment or collection should have been made under Chapter 2, such taxes, interest and penalties shall be considered as having been assessed, paid or collected under Chapter 2 as of the date or dates they were made."]
  -- CA:23331@RTC23331.2022617131
  | .filed23331 =>
    ["(a) For the purposes of this article, the effective date of dissolution of a corporation is the date on which the certified copy of the court decree, judgment, or order declaring the corporation duly wound up and dissolved is filed in the office of the Secretary of State or the date on which the certificate of winding up, if necessary, and the certificate of dissolution are filed in the office of the Secretary of State. For the purposes of this article, the effective date of withdrawal of a foreign corporation is the date on which the certificate of withdrawal is filed in the office of the Secretary of State.",
    "(b) The Secretary of State shall, through an information program and by forms and instructions provided to taxpayers, recommend that all documents required by this article to be filed with the Secretary of State be sent, if mailed, by certified mail with return receipt requested. The Secretary of State shall also provide the taxpayers a filing response within 21 days of receipt."]
  -- CA:23332@RTC23332.201241929
  | .final23332 =>
    ["(a) Except in the case of a taxpayer subject to the provisions of Section 23222a, any taxpayer which is dissolved or withdraws from the state during any taxable year shall pay a tax only for the months of the taxable year which precede the effective date of the dissolution or withdrawal, according to or measured by (1) the net income of the preceding income year or (2) a percentage of net income determined by ascertaining the ratio which the months of the taxable year, preceding the effective date of dissolution or withdrawal, bears to the months of the income year, whichever is the lesser amount. The taxes levied under this chapter shall not be subject to abatement or refund because of the cessation of business or corporate existence of any taxpayer pursuant to a reorganization, consolidation, or merger (as defined by Section 23251). In any event, each corporation shall pay a tax not subject to offset for the period in an amount equal to the minimum tax prescribed by Section 23153.",
    "(b) The provisions of subdivision (a) shall be applied only with respect to taxpayers which dissolve or withdraw before January 1, 1973. On and after that date, the tax for the taxable year in which the taxpayer ceases doing business, dissolves, or withdraws shall be determined under the appropriate provisions of Section 23151.1, 23153, 23181, or 23183, whichever is applicable.",
    "(c) (1) A corporation shall not be subject to the minimum franchise tax imposed by this chapter for a taxable year if the corporation does all of the following:",
    "(A) Files a timely final franchise tax return for a taxable year with the Franchise Tax Board.",
    "(B) Does not do business in this state after the end of the taxable year for which the final franchise tax return was filed.",
    "(C) (i) In the case of a corporation other than a corporation described in clause (ii), files a certificate of dissolution or surrender with the Secretary of State, in accordance with Sections 1809, 1905, 2112, 6615, 8615, and 12635 of the Corporations Code and Section 3126 of the Financial Code, before the end of the 12-month period beginning with the date the final franchise tax return was filed.",
    "(ii) In the case of a limited liability company that is a corporation pursuant to subdivision (c) of Section 23038, files a certificate of cancellation with the Secretary of State, in accordance with Section 17707.02 or 17708.07 of the Corporations Code, before the end of the 12-month period beginning with the date the final franchise tax return was filed.",
    "(2) For purposes of this subdivision, a “final franchise tax return” is a return filed pursuant to Section 18601 on or before the due date of the return, as extended, that the taxpayer designates in the manner prescribed by the Franchise Tax Board as the taxpayer’s final franchise tax return for purposes of the tax imposed under this chapter. A final franchise tax return for purposes of the tax imposed under this chapter is a return filed pursuant to Section 18601 where the taxpayer is not required to file a subsequent return to reflect the imposition of tax under this chapter."]
  -- CA:23332.5@RTC23332.5.199760570
  | .finance233325 =>
    ["If a financial corporation ceases doing business, dissolves, or withdraws from the state during any taxable year, the tax for the taxable year during which cessation of doing business, dissolution or withdrawal occurs shall be computed as prescribed by subdivision (b) or (d) of Section 23183, 23183.1, or 23183.2."]
  -- CA:23333@RTC23333.19933137
  | .pending23333 =>
    ["(a) A taxpayer subject to Section 23186 shall, if it dissolves or withdraws prior to the date the rate is determined under Section 23186, pay a tax under Section 23332 at the maximum rate prescribed by Section 23186. If the rate is subsequently determined to be less than the maximum prescribed by Section 23186, a refund shall, within 30 days of that determination, be made as prescribed by Chapter 6 (commencing with Section 19301) of Part 10.2.",
    "(b) That part of the tax thus determined which is in excess of the rate specified in Section 23151 shall be collected as a demand for second installment under Chapter 4 (commencing with Section 19001) of Part 10.2."]
  -- CA:23335@RTC23335.200677357
  | .help23335 =>
    ["(a) Any return filed pursuant to Section 18601 that the taxpayer designates in the appropriate place on the form provided by the Franchise Tax Board as the taxpayer’s final franchise tax return as the result of a dissolution or withdrawal shall be treated as a request for information on how to properly dissolve or withdraw.",
    "(b) If a taxpayer has filed a return as described in subdivision (a), the Franchise Tax Board shall provide the taxpayer with information regarding all documents that are required by this article to be filed with the Franchise Tax Board and the Secretary of State."]
  -- US:6425
  | .early6425 =>
    ["A corporation may, after the close of the taxable year and on or before the 15th day of the fourth month thereafter, and before the day on which it files a return for such taxable year, file an application for an adjustment of an overpayment by it of estimated income tax for such taxable year. An application under this subsection shall not constitute a claim for credit or refund.",
    "An application under this subsection shall be verified in the manner prescribed by section 6065 in the case of a return of the taxpayer, and shall be filed in the manner and form required by regulations prescribed by the Secretary. The application shall set forth—",
    "the estimated income tax paid by the corporation during the taxable year,",
    "the amount which, at the time of filing the application, the corporation estimates as its income tax liability for the taxable year,",
    "the amount of the adjustment, and",
    "such other information for purposes of carrying out the provisions of this section as may be required by such regulations.",
    "Within a period of 45 days from the date on which an application for an adjustment is filed under subsection (a), the Secretary shall make, to the extent he deems practicable in such period, a limited examination of the application to discover omissions and errors therein, and shall determine the amount of the adjustment upon the basis of the application and the examination; except that the Secretary may disallow, without further action, any application which he finds contains material omissions or errors which he deems cannot be corrected within such 45 days.",
    "The Secretary, within the 45-day period referred to in paragraph (1), may credit the amount of the adjustment against any liability in respect of an internal revenue tax on the part of the corporation and shall refund the remainder to the corporation.",
    "No application under this section shall be allowed unless the amount of the adjustment equals or exceeds (A) 10 percent of the amount estimated by the corporation on its application as its income tax liability for the taxable year, and (B) $500.",
    "For purposes of this title (other than section 6655), any adjustment under this section shall be treated as a reduction, in the estimated income tax paid, made on the day the credit is allowed or the refund is paid.",
    "For purposes of this section and section 6655(h) (relating to excessive adjustment)—",
    "The term “income tax liability” means the excess of—",
    "the sum of—",
    "the tax imposed by section 11 or subchapter L of chapter 1, whichever is applicable, plus",
    "the tax imposed by section 55, plus",
    "the tax imposed by section 59A, over",
    "the credits against tax provided by part IV of subchapter A of chapter 1.",
    "The amount of an adjustment under this section is equal to the excess of—",
    "the estimated income tax paid by the corporation during the taxable year, over",
    "the amount which, at the time of filing the application, the corporation estimates as its income tax liability for the taxable year.",
    "If the corporation seeking an adjustment under this section paid its estimated income tax on a consolidated basis or expects to make a consolidated return for the taxable year, this section shall apply only to such extent and subject to such conditions, limitations, and exceptions as the Secretary may by regulations prescribe."]
  -- CA:19021@RTC19021.199760519
  | .bank19021 =>
    ["In the case of taxpayers subject to the tax imposed by Article 3 (commencing with Section 23181) of Chapter 2 of Part 11, there shall be due and payable on or before the 15th day of the third month following the close of the preceding year from each taxpayer a percentage of its net income as disclosed by its return which is equal to the rate applicable to corporations subject to the tax imposed by Article 2 (commencing with Section 23151) of Chapter 2 of Part 11 plus the personal property tax rate equivalent included in the bank and financial corporation tax rate determination by the Franchise Tax Board pursuant to Sections 23186 and 23186.1. The payment required by this section shall not be less than the minimum tax specified in Section 23153."]
  -- CA:19023@RTC19023.200318529
  | .amount19023 =>
    ["For purposes of this article, in the case of a corporation or an organization described in Section 23731, the term “estimated tax” means the amount which the corporation or organization described in Section 23731 estimates as the amount of the tax imposed by Part 11 (commencing with Section 23001) and the amount of its liability for the tax of each wholly owned subsidiary under Section 23800.5; but in no event shall the estimated tax of a corporation subject to the tax imposed by Article 2 (commencing with Section 23151) of Chapter 2 of Part 11 be less than the minimum tax prescribed in Section 23153."]
  -- CA:19025@RTC19025.2009152
  | .dates19025 =>
    ["(a) If the amount of estimated tax does not exceed the minimum tax specified by Section 23153, the entire amount of the estimated tax shall be due and payable on or before the 15th day of the fourth month of the taxable year.",
    "(b) Except as provided in subdivision (c), if the amount of estimated tax exceeds the minimum tax specified by Section 23153, the amount payable shall be paid in installments as follows:",
    "If the requirements | The following percentages of the estimated tax shall be paid on the 15th day of the— of this subdivision are first met— | 4th month | 6th month | 9th month | 12th month Before the 1st day of the 4th month of the taxable year | 30 (but not less than the minimum tax provided in Section 23153 and any tax under Section 23800.5) | 40 | 0 | 30 After the last day of the 3rd month and before the 1st day of the 6th month of the taxable year | __ | 60 | 0 | 40 After the last day of the 5th month and before the 1st day of the 9th month of the taxable year | __ | __ | 70 | 30 After the last day of the 8th month and before the 1st day of the 12th month of the taxable year | __ | __ | __ | 100",
    "(c) If a wholly owned subsidiary is first subject to tax under Section 23800.5 after the last day of the third month of the taxable year of owner, the amount of the next installment of estimated tax under subdivision (b) after the wholly owned subsidiary is subject to tax under Section 23800.5 shall not be less than the amount of the tax of the wholly owned subsidiary under Section 23800.5 and an amount equal to that amount shall be due and payable on the date the installment is required to be paid. For purposes of determining which installment is the next installment of estimated tax under subdivision (b), subdivision (b) shall be modified by substituting “includes the tax of a wholly owned subsidiary under Section 23800.5” for “exceeds the minimum tax specified by Section 23153.”",
    "(d) The amendments made to this section by Section 1 of Chapter 1 of the First Extraordinary Session of the Statutes of 2008 shall apply to installments due for each taxable year beginning on or after January 1, 2009, and before January 1, 2010.",
    "(e) The amendments made to this section by the act adding this subdivision shall apply to installments due for each taxable year beginning on or after January 1, 2010."]
  -- CA:19026@RTC19026.200086211
  | .revise19026 =>
    ["If, after paying any installment of estimated tax required by subdivision (b) of Section 19025, the taxpayer makes a new estimate, the amount of each remaining installment (if any) shall be the amount which would have been payable if the new estimate had been made when the first estimate for the taxable year was made, increased or decreased (as the case may be) by the amount computed by dividing—",
    "(a) The difference between—",
    "(1) The amount of estimated tax required to be paid before the date on which the new estimate is made, and",
    "(2) The amount of estimated tax which would have been required to be paid before that date if the new estimate had been made when the first estimate was made, by",
    "(b) The number of installments remaining to be paid on or after the date on which the new estimate is made."]
  -- CA:19027@RTC19027.200086212
  | .initial19027 =>
    ["The application of this article to taxable years of less than 12 months shall be in accordance with regulations prescribed by the Franchise Tax Board."]
  -- CA:19150@RTC19150.200086228
  | .penalty19150 =>
    ["The application of Sections 19142 to 19151, inclusive, to taxable years of less than 12 months shall be in accordance with regulations prescribed by the Franchise Tax Board."]
  -- US:6655
  | .underpaid6655 =>
    ["Except as otherwise provided in this section, in the case of any underpayment of estimated tax by a corporation, there shall be added to the tax under chapter 1 for the taxable year an amount determined by applying—",
    "the underpayment rate established under section 6621,",
    "to the amount of the underpayment,",
    "for the period of the underpayment.",
    "For purposes of subsection (a)—",
    "The amount of the underpayment shall be the excess of—",
    "the required installment, over",
    "the amount (if any) of the installment paid on or before the due date for the installment.",
    "The period of the underpayment shall run from the due date for the installment to whichever of the following dates is the earlier—",
    "the 15th day of the 4th month following the close of the taxable year, or",
    "with respect to any portion of the underpayment, the date on which such portion is paid.",
    "For purposes of paragraph (2)(B), a payment of estimated tax shall be credited against unpaid required installments in the order in which such installments are required to be paid.",
    "For purposes of this section—",
    "There shall be 4 required installments for each taxable year.",
    "In the case of the following required installments: The due date is: 1st April 15 2nd June 15 3rd September 15 4th December 15.",
    "For purposes of this section—",
    "Except as otherwise provided in this section, the amount of any required installment shall be 25 percent of the required annual payment.",
    "Except as otherwise provided in this subsection, the term “required annual payment” means the lesser of—",
    "100 percent of the tax shown on the return for the taxable year (or, if no return is filed, 100 percent of the tax for such year), or",
    "100 percent of the tax shown on the return of the corporation for the preceding taxable year.",
    "Clause (ii) shall not apply if the preceding taxable year was not a taxable year of 12 months, or the corporation did not file a return for such preceding taxable year showing a liability for tax.",
    "Except as provided in subparagraph (B), clause (ii) of paragraph (1)(B) shall not apply in the case of a large corporation.",
    "Subparagraph (A) shall not apply for purposes of determining the amount of the 1st required installment for any taxable year. Any reduction in such 1st installment by reason of the preceding sentence shall be recaptured by increasing the amount of the next required installment determined under paragraph (1) by the amount of such reduction.",
    "In the case of any required installment, if the corporation establishes that the annualized income installment or the adjusted seasonal installment is less than the amount determined under subsection (d)(1) (as modified by paragraphs (2) and (3) of subsection (d))—",
    "the amount of such required installment shall be the annualized income installment (or, if lesser, the adjusted seasonal installment), and",
    "any reduction in a required installment resulting from the application of this paragraph shall be recaptured by increasing the amount of the next required installment determined under subsection (d)(1) (as so modified) by the amount of such reduction (and by increasing subsequent required installments to the extent that the reduction has not previously been recaptured under this subparagraph).",
    "In the case of any required installment, the annualized income installment is the excess (if any) of—",
    "an amount equal to the applicable percentage of the tax for the taxable year computed by placing on an annualized basis the taxable income, adjusted financial statement income (as defined in section 56A), and modified taxable income—",
    "for the first 3 months of the taxable year, in the case of the 1st required installment,",
    "for the first 3 months of the taxable year, in the case of the 2nd required installment,",
    "for the first 6 months of the taxable year in the case of the 3rd required installment, and",
    "for the first 9 months of the taxable year, in the case of the 4th required installment, over",
    "the aggregate amount of any prior required installments for the taxable year.",
    "For purposes of this paragraph—",
    "The taxable income, adjusted financial statement income (as defined in section 56A), and modified taxable income shall be placed on an annualized basis under regulations prescribed by the Secretary.",
    "In the case of the following required installments: The applicable percentage is: 1st 25 2nd 50 3rd 75 4th 100.",
    "The term “modified taxable income” has the meaning given such term by section 59A(c)(1).",
    "If the taxpayer makes an election under this clause—",
    "subclause (I) of subparagraph (A)(i) shall be applied by substituting “2 months” for “3 months”,",
    "subclause (II) of subparagraph (A)(i) shall be applied by substituting “4 months” for “3 months”,",
    "subclause (III) of subparagraph (A)(i) shall be applied by substituting “7 months” for “6 months”, and",
    "subclause (IV) of subparagraph (A)(i) shall be applied by substituting “10 months” for “9 months”.",
    "If the taxpayer makes an election under this clause—",
    "subclause (II) of subparagraph (A)(i) shall be applied by substituting “5 months” for “3 months”,",
    "subclause (III) of subparagraph (A)(i) shall be applied by substituting “8 months” for “6 months”, and",
    "subclause (IV) of subparagraph (A)(i) shall be applied by substituting “11 months” for “9 months”.",
    "An election under clause (i) or (ii) shall apply to the taxable year for which made and such an election shall be effective only if made on or before the date required for the payment of the first required installment for such taxable year.",
    "In the case of any required installment, the amount of the adjusted seasonal installment is the excess (if any) of—",
    "100 percent of the amount determined under subparagraph (C), over",
    "the aggregate amount of all prior required installments for the taxable year.",
    "This paragraph shall apply only if the base period percentage for any 6 consecutive months of the taxable year equals or exceeds 70 percent.",
    "The amount determined under this subparagraph for any installment shall be determined in the following manner—",
    "take the taxable income for all months during the taxable year preceding the filing month,",
    "divide such amount by the base period percentage for all months during the taxable year preceding the filing month,",
    "determine the tax on the amount determined under clause (ii), and",
    "multiply the tax computed under clause (iii) by the base period percentage for the filing month and all months during the taxable year preceding the filing month.",
    "For purposes of this paragraph—",
    "The base period percentage for any period of months shall be the average percent which the taxable income for the corresponding months in each of the 3 preceding taxable years bears to the taxable income for the 3 preceding taxable years.",
    "The term “filing month” means the month in which the installment is required to be paid.",
    "The Secretary may by regulations provide for the determination of the base period percentage in the case of reorganizations, new corporations, and other similar circumstances.",
    "Any amounts required to be included in gross income under section 951(a) (and credits properly allocable thereto) shall be taken into account in computing any annualized income installment under paragraph (2) in a manner similar to the manner under which partnership income inclusions (and credits properly allocable thereto) are taken into account.",
    "If a taxpayer elects to have this subparagraph apply for any taxable year—",
    "subparagraph (A) shall not apply, and",
    "for purposes of computing any annualized income installment for such taxable year, the taxpayer shall be treated as having received ratably during such taxable year items of income and credit described in subparagraph (A) in an amount equal to 115 percent of the amount of such items shown on the return of the taxpayer for the preceding taxable year (the second preceding taxable year in the case of the first and second required installments for such taxable year).",
    "If a taxpayer making the election under clause (i) is a noncontrolling shareholder of a corporation, clause (i)(II) shall be applied with respect to items of such corporation by substituting “100 percent” for “115 percent”.",
    "For purposes of subclause (I), the term “noncontrolling shareholder” means, with respect to any corporation, a shareholder which (as of the beginning of the taxable year for which the installment is being made) does not own (within the meaning of section 958(a)), and is not treated as owning (within the meaning of section 958(b)), more than 50 percent (by vote or value) of the stock in the corporation.",
    "Any dividend received from a closely held real estate investment trust by any person which owns (after application of subsection (d)(5) of section 856) 10 percent or more (by vote or value) of the stock or beneficial interests in the trust shall be taken into account in computing annualized income installments under paragraph (2) in a manner similar to the manner under which partnership income inclusions are taken into account.",
    "For purposes of subparagraph (A), the term “closely held real estate investment trust” means a real estate investment trust with respect to which 5 or fewer persons own (after application of subsection (d)(5) of section 856) 50 percent or more (by vote or value) of the stock or beneficial interests in the trust.",
    "No addition to tax shall be imposed under subsection (a) for any taxable year if the tax shown on the return for such taxable year (or, if no return is filed, the tax) is less than $500.",
    "For purposes of this section, the term “tax” means the excess of—",
    "the sum of—",
    "the tax imposed by section 11 or subchapter L of chapter 1, whichever applies,",
    "the tax imposed by section 55,",
    "the tax imposed by section 59A, plus",
    "the tax imposed by section 887, over",
    "the credits against tax provided by part IV of subchapter A of chapter 1.",
    "For purposes of the preceding sentence, in the case of a foreign corporation subject to taxation under section 11 or 1201(a), or under subchapter L of chapter 1, the tax imposed by section 881 shall be treated as a tax imposed by section 11.",
    "For purposes of this section, the term “large corporation” means any corporation if such corporation (or any predecessor corporation) had taxable income of $1,000,000 or more for any taxable year during the testing period.",
    "For purposes of subparagraph (A), the term “testing period” means the 3 taxable years immediately preceding the taxable year involved.",
    "For purposes of applying subparagraph (A) to any taxable year in the testing period with respect to corporations which are component members of a controlled group of corporations for such taxable year, the $1,000,000 amount specified in subparagraph (A) shall be divided among such members under rules similar to the rules of section 1561.",
    "For purposes of subparagraph (A), taxable income shall be determined without regard to any amount carried to the taxable year under section 172 or 1212(a).",
    "For purposes of this section—",
    "Any organization subject to the tax imposed by section 511, and any private foundation, shall be treated as a corporation subject to tax under section 11.",
    "Any tax imposed by section 511, and any tax imposed by section 1 or 4940 on a private foundation, shall be treated as a tax imposed by section 11.",
    "Any reference to taxable income shall be treated as including a reference to unrelated business taxable income or net investment income (as the case may be).",
    "In the case of any organization described in subparagraph (A), subsection (b)(2)(A) shall be applied by substituting “5th month” for “4th month”, subsection (e)(2)(A) shall be applied by substituting “2 months” for “3 months” in clause (i)(I), the election under clause (i) of subsection (e)(2)(C) may be made separately for each installment, and clause (ii) of subsection (e)(2)(C) shall not apply. In the case of a private foundation, subsection (c)(2) shall be applied by substituting “May 15” for “April 15”.",
    "In the case of an S corporation, for purposes of this section—",
    "The following taxes shall be treated as imposed by section 11:",
    "The tax imposed by section 1374(a).",
    "The tax imposed by section 1375(a).",
    "Any tax for which the S corporation is liable by reason of section 1371(d)(2).",
    "Paragraph (2) of subsection (d) shall not apply.",
    "Clause (ii) of subsection (d)(1)(B) shall be applied as if it read as follows:",
    "the sum of—",
    "the amount determined under clause (i) by only taking into account the taxes referred to in clauses (i) and (iii) of subsection (g)(4)(A), and",
    "100 percent of the tax imposed by section 1375(a) which was shown on the return of the corporation for the preceding taxable year.”",
    "The requirement in the last sentence of subsection (d)(1)(B) that the return for the preceding taxable year show a liability for tax shall not apply.",
    "Subsection (b)(2)(A) shall be applied by substituting “3rd month” for “4th month”.",
    "Any reference in subsection (e) to taxable income shall be treated as including a reference to the net recognized built-in gain or the excess passive income (as the case may be).",
    "If the amount of an adjustment under section 6425 made before the 15th day of the 4th month following the close of the taxable year is excessive, there shall be added to the tax under chapter 1 for the taxable year an amount determined at the underpayment rate established under section 6621 upon the excessive amount from the date on which the credit is allowed or the refund is paid to such 15th day.",
    "For purposes of paragraph (1), the excessive amount is equal to the amount of the adjustment or (if smaller) the amount by which—",
    "the income tax liability (as defined in section 6425(c)) for the taxable year as shown on the return for the taxable year, exceeds",
    "the estimated income tax paid during the taxable year, reduced by the amount of the adjustment.",
    "In applying this section to a taxable year beginning on any date other than January 1, there shall be substituted, for the months specified in this section, the months which correspond thereto.",
    "This section shall be applied to taxable years of less than 12 months in accordance with regulations prescribed by the Secretary.",
    "The Secretary shall prescribe such regulations as may be necessary to carry out the purposes of this section."]
  -- CA:19142@RTC19142.20052428
  | .addition19142 =>
    ["(a) Except as provided in Sections 19147 and 19148 and subdivision (b), in the case of any underpayment of tax imposed under Part 11 (commencing with Section 23001) there shall be added to the tax for the taxable year an amount determined at the rate established under Section 19521 on the amount of the underpayment for the period of the underpayment.",
    "(b) (1) No addition to tax shall be imposed under this section to the extent that the underpayment was created or increased by any provision of law that is chaptered during and operative for the taxable year of the underpayment.",
    "(2) Notwithstanding Section 18415, this subdivision applies to penalties imposed on and after January 1, 2005."]
  -- CA:19144@RTC19144.202523169
  | .measured19144 =>
    ["(a) For the purposes of Section 19142, the amount of the underpayment shall be the excess of the amount calculated in paragraph (1) over the amount calculated in paragraph (2).",
    "(1) (A) The amount of the installment that would be required to be paid if the estimated tax were equal to the applicable percentage of the tax shown on the return for the taxable year.",
    "(B) If no return was filed, the applicable percentage of the tax for that year.",
    "(2) The amount, if any, of the installment paid on or before the last date prescribed for payment.",
    "(b) For purposes of this section, the “applicable percentage” shall be as follows:",
    "(1) For taxable years beginning before January 1, 1998, 95 percent.",
    "(2) For taxable years beginning on or after January 1, 1998, 100 percent."]
  -- CA:19145@RTC19145.200086225
  | .cutoff19145 =>
    ["For purposes of Section 19142, the period of the underpayment shall run from the date the installment was required to be made to whichever of the following dates is the earlier:",
    "(a) The 15th day of the third month following the close of the taxable year, except in the case of an organization described in Section 23731 subject to the tax imposed under Section 23731, in which case “fifth” shall be substituted for “third.”",
    "(b) With respect to any portion of the underpayment, the date on which that portion is paid. For purposes of this subdivision, a payment of estimated tax on any installment date shall be considered a payment of any previous underpayment only to the extent the payment exceeds the amount of the installment determined under subdivision (a) of Section 19144 for the installment date."]
  -- CA:19147@RTC19147.200141
  | .safe19147 =>
    ["(a) Notwithstanding Sections 19142 to 19145, inclusive, the addition to the tax with respect to any underpayment of any installment shall not be imposed if the total amount of all payments of estimated tax paid on or before the last date prescribed for the payment of the installment equals or exceeds the amount which would have been required to be paid on or before that date if the estimated tax were whichever of the following is the lesser:",
    "(1) (A) The tax shown on the return of the taxpayer for the preceding taxable year if a return showing a liability for tax was filed by the taxpayer for the preceding year and that preceding year was a year of 12 months. The tax shown on the return, in the case of the tax imposed by Article 3 (commencing with Section 23181) of Chapter 2 of Part 11, means the amount of tax shown on the return for the taxable year as prescribed in Section 19021.",
    "(B) In the case of a large corporation, subparagraph (A) shall not apply, except as provided in clauses (i) and (ii).",
    "(i) Subparagraph (A) shall apply for purposes of determining the amount of the first required installment for any taxable year.",
    "(ii) Any reduction in the first required installment by reason of clause (i) shall be recaptured by increasing the amount of the next required installment by the amount of that reduction.",
    "(2) (A) An amount equal to the applicable percentage specified in Section 19144 of the tax for the taxable year computed by placing on an annualized basis the taxable income:",
    "(i) For the first three months of the taxable year, in the case of the installment required to be paid in the fourth month.",
    "(ii) For the first three months of the taxable year, in the case of the installment required to be paid in the sixth month.",
    "(iii) For the first six months of the taxable year, in the case of the installment required to be paid in the ninth month.",
    "(iv) For the first nine months of the taxable year, in the case of the installment required to be paid in the 12th month of the taxable year.",
    "(B) (i) If the taxpayer makes an election under this clause, each of the following shall apply:",
    "(I) Clause (i) of subparagraph (A) shall be applied by substituting “two months” for “three months.”",
    "(II) Clause (ii) of subparagraph (A) shall be applied by substituting “four months” for “three months.”",
    "(III) Clause (iii) of subparagraph (A) shall be applied by substituting “seven months” for “six months.”",
    "(IV) Clause (iv) of subparagraph (A) shall be applied by substituting “ten months” for “nine months.”",
    "(ii) If the taxpayer makes an election under this clause, each of the following shall apply:",
    "(I) Clause (ii) of subparagraph (A) shall be applied by substituting “five months” for “three months.”",
    "(II) Clause (iii) of subparagraph (A) shall be applied by substituting “eight months” for “six months.”",
    "(III) Clause (iv) of subparagraph (A) shall be applied by substituting “eleven months” for “nine months.”",
    "(iii) An election under clause (i) or (ii) shall apply to the taxable year for which the election is made and shall be effective only if the election is made on or before the date required for the payment of the first required installment for that taxable year.",
    "(iv) This subparagraph shall apply to taxable years beginning on or after January 1, 1997.",
    "(C) For purposes of this paragraph, the taxable income shall be placed on an annualized basis in the following manner:",
    "(i) Multiply by 12 the taxable income referred to in subparagraph (A).",
    "(ii) Divide the resulting amount by the number of months in the taxable year referred to in subparagraph (A).",
    "“Taxable income” as used in this paragraph means “net income” includable in the measure of tax or “alternative minimum taxable income” (as defined by Section 23455).",
    "(D) In the case of any corporation which is subject to the tax imposed under Section 23731, any reference to taxable income shall be treated as including a reference to unrelated business taxable income and, except in the case of an election under subparagraph (B), each of the following shall apply:",
    "(i) Clause (i) of subparagraph (A) shall be applied by substituting “two months” for “three months.”",
    "(ii) Clause (ii) of subparagraph (A) shall be applied by substituting “four months” for “three months.”",
    "(iii) Clause (iii) of subparagraph (A) shall be applied by substituting “seven months” for “six months.”",
    "(iv) Clause (iv) of subparagraph (A) shall be applied by substituting “ten months” for “nine months.”",
    "(3) The applicable percentage specified in Section 19144 or more of the tax for the taxable year was paid by withholding of tax pursuant to Section 18662.",
    "(4) The applicable percentage specified in Section 19144 or more of the net income for the taxable year consists of items from which an amount was withheld pursuant to Section 18662, the amount of the first installment under Section 19025 equals at least the minimum franchise tax specified in Section 23153, and the amount of any installment under Section 19025 includes an amount equal to the applicable tax under Section 23800.5.",
    "(b) (1) For purposes of this section, “large corporation” means any corporation if that corporation (or any predecessor corporation) had taxable income (computed without regard to net operating loss deductions) of one million dollars ($1,000,000) or more for any taxable year during the testing period.",
    "(2) For purposes of this subdivision, “testing period” means the three taxable years immediately preceding the taxable year involved.",
    "(c) (1) Any dividend received from a closely held real estate investment trust by any person that owns (after application of Sections 856(d)(5) and 856(l)(3)(B) of the Internal Revenue Code) 10 percent or more (by vote or value) of the stock or beneficial interests in the trust shall be taken into account in computing annualized income installments under paragraph (2) of subdivision (a) in a manner similar to the manner under which partnership income inclusions are taken into account.",
    "(2) For purposes of paragraph (1), the term “closely held real estate investment trust” means a real estate investment trust with respect to which five or fewer persons own (after application of Sections 856(d)(5) and 856(l)(3)(B) of the Internal Revenue Code) 50 percent or more (by vote or value) of the stock or beneficial interests in the trust.",
    "(3) The amendments made to this section by the act adding this subdivision shall apply to estimated tax payments due on or after January 1, 2001."]
  -- CA:19148@RTC19148.200086227
  | .seasonal19148 =>
    ["(a) Notwithstanding Sections 19142 to 19147, inclusive, the addition to the tax with respect to any underpayment of any installment shall not be imposed if the total amount of all payments of estimated tax made on or before the last date prescribed for the payment of that installment equals or exceeds the applicable percentage specified in Section 19144 of the amount determined under subdivision (b).",
    "(b) The amount determined under this subdivision for any installment shall be determined in the following manner:",
    "(1) Take the net income for all months during the taxable year preceding the filing month.",
    "(2) Divide that amount by the base period percentage for all months during the taxable year preceding the filing month.",
    "(3) Determine the tax on the amount determined under paragraph (2).",
    "(4) Multiply the tax computed under paragraph (3) by the base period percentage for the filing months and all months during the taxable year preceding the filing month.",
    "(c) For purposes of this subdivision:",
    "(1) The base period percentage for any period of months shall be the average percent which the net income for the corresponding months in each of the three preceding taxable years bears to the net income for the three preceding taxable years.",
    "(2) “Filing month” means the month in which the installment is required to be paid.",
    "(3) This subdivision shall only apply if the base period percentage for any six consecutive months of the taxable year equals or exceeds 70 percent.",
    "(4) The Franchise Tax Board may by regulations provide for the determination of the base period percentage in the case of reorganizations, new corporations, and other similar circumstances."]
  -- CA:19149@RTC19149.1998722
  | .limited19149 =>
    ["(a) Notwithstanding any other provision of Sections 19142 to 19151, inclusive, if the amount of estimated tax due and payable under Section 19025 is only the minimum franchise tax imposed by Section 23153 and, if applicable, the tax of a wholly owned subsidiary under Section 23800.5, then the addition to the tax with respect to any underpayment of any installment imposed by Section 19142 shall be calculated only on the basis of the amount of the minimum franchise tax and the amount of the tax of each wholly owned subsidiary.",
    "(b) This section shall not apply to a large corporation as defined in subdivision (b) of Section 19147."]
  -- CA:19151@RTC19151.199998775.3
  | .revoked19151 =>
    ["Notwithstanding Sections 19142 to 19150, inclusive, the addition to the tax with respect to underpayment of any installment shall not be imposed on an exempt organization described in Section 23731 whose exemption is retroactively revoked unless the organization described in Section 23731 has notice that the estimated tax should have been paid. The denial of the organization’s exemption application or the revocation of its exemption by the Internal Revenue Service normally satisfies the notice requirement."]
  -- US:357
  | .liens357 =>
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
  -- US:368
  | .forms368 =>
    ["For purposes of parts I and II and this part, the term “reorganization” means—",
    "a statutory merger or consolidation;",
    "the acquisition by one corporation, in exchange solely for all or a part of its voting stock (or in exchange solely for all or a part of the voting stock of a corporation which is in control of the acquiring corporation), of stock of another corporation if, immediately after the acquisition, the acquiring corporation has control of such other corporation (whether or not such acquiring corporation had control immediately before the acquisition);",
    "the acquisition by one corporation, in exchange solely for all or a part of its voting stock (or in exchange solely for all or a part of the voting stock of a corporation which is in control of the acquiring corporation), of substantially all of the properties of another corporation, but in determining whether the exchange is solely for stock the assumption by the acquiring corporation of a liability of the other shall be disregarded;",
    "a transfer by a corporation of all or a part of its assets to another corporation if immediately after the transfer the transferor, or one or more of its shareholders (including persons who were shareholders immediately before the transfer), or any combination thereof, is in control of the corporation to which the assets are transferred; but only if, in pursuance of the plan, stock or securities of the corporation to which the assets are transferred are distributed in a transaction which qualifies under section 354, 355, or 356;",
    "a recapitalization;",
    "a mere change in identity, form, or place of organization of one corporation, however effected; or",
    "a transfer by a corporation of all or part of its assets to another corporation in a title 11 or similar case; but only if, in pursuance of the plan, stock or securities of the corporation to which the assets are transferred are distributed in a transaction which qualifies under section 354, 355, or 356.",
    "If a transaction is described in both paragraph (1)(C) and paragraph (1)(D), then, for purposes of this subchapter (other than for purposes of subparagraph (C)), such transaction shall be treated as described only in paragraph (1)(D).",
    "If—",
    "one corporation acquires substantially all of the properties of another corporation,",
    "the acquisition would qualify under paragraph (1)(C) but for the fact that the acquiring corporation exchanges money or other property in addition to voting stock, and",
    "the acquiring corporation acquires, solely for voting stock described in paragraph (1)(C), property of the other corporation having a fair market value which is at least 80 percent of the fair market value of all of the property of the other corporation,",
    "then such acquisition shall (subject to subparagraph (A) of this paragraph) be treated as qualifying under paragraph (1)(C). Solely for the purpose of determining whether clause (iii) of the preceding sentence applies, the amount of any liability assumed by the acquiring corporation shall be treated as money paid for the property.",
    "A transaction otherwise qualifying under paragraph (1)(A), (1)(B), or (1)(C) shall not be disqualified by reason of the fact that part or all of the assets or stock which were acquired in the transaction are transferred to a corporation controlled by the corporation acquiring such assets or stock. A similar rule shall apply to a transaction otherwise qualifying under paragraph (1)(G) where the requirements of subparagraphs (A) and (B) of section 354(b)(1) are met with respect to the acquisition of the assets.",
    "The acquisition by one corporation, in exchange for stock of a corporation (referred to in this subparagraph as “controlling corporation”) which is in control of the acquiring corporation, of substantially all of the properties of another corporation shall not disqualify a transaction under paragraph (1)(A) or (1)(G) if—",
    "no stock of the acquiring corporation is used in the transaction, and",
    "in the case of a transaction under paragraph (1)(A), such transaction would have qualified under paragraph (1)(A) had the merger been into the controlling corporation.",
    "A transaction otherwise qualifying under paragraph (1)(A) shall not be disqualified by reason of the fact that stock of a corporation (referred to in this subparagraph as the “controlling corporation”) which before the merger was in control of the merged corporation is used in the transaction, if—",
    "after the transaction, the corporation surviving the merger holds substantially all of its properties and of the properties of the merged corporation (other than stock of the controlling corporation distributed in the transaction); and",
    "in the transaction, former shareholders of the surviving corporation exchanged, for an amount of voting stock of the controlling corporation, an amount of stock in the surviving corporation which constitutes control of such corporation.",
    "If immediately before a transaction described in paragraph (1) (other than subparagraph (E) thereof), 2 or more parties to the transaction were investment companies, then the transaction shall not be considered to be a reorganization with respect to any such investment company (and its shareholders and security holders) unless it was a regulated investment company, a real estate investment trust, or a corporation which meets the requirements of clause (ii).",
    "A corporation meets the requirements of this clause if not more than 25 percent of the value of its total assets is invested in the stock and securities of any one issuer, and not more than 50 percent of the value of its total assets is invested in the stock and securities of 5 or fewer issuers. For purposes of this clause, all members of a controlled group of corporations (within the meaning of section 1563(a)) shall be treated as one issuer. For purposes of this clause, a person holding stock in a regulated investment company, a real estate investment trust, or an investment company which meets the requirements of this clause shall, except as provided in regulations, be treated as holding its proportionate share of the assets held by such company or trust.",
    "For purposes of this subparagraph the term “investment company” means a regulated investment company, a real estate investment trust, or a corporation 50 percent or more of the value of whose total assets are stock and securities and 80 percent or more of the value of whose total assets are assets held for investment. In making the 50-percent and 80-percent determinations under the preceding sentence, stock and securities in any subsidiary corporation shall be disregarded and the parent corporation shall be deemed to own its ratable share of the subsidiary’s assets, and a corporation shall be considered a subsidiary if the parent owns 50 percent or more of the combined voting power of all classes of stock entitled to vote, or 50 percent or more of the total value of shares of all classes of stock outstanding.",
    "For purposes of this subparagraph, in determining total assets there shall be excluded cash and cash items (including receivables). Government securities, and, under regulations prescribed by the Secretary, assets acquired (through incurring indebtedness or otherwise) for purposes of meeting the requirements of clause (ii) or ceasing to be an investment company.",
    "This subparagraph shall not apply if the stock of each investment company is owned substantially by the same persons in the same proportions.",
    "If an investment company which does not meet the requirements of clause (ii) acquires assets of another corporation, clause (i) shall be applied to such investment company and its shareholders and security holders as though its assets had been acquired by such other corporation. If such investment company acquires stock of another corporation in a reorganization described in section 368(a)(1)(B), clause (i) shall be applied to the shareholders of such investment company as though they had exchanged with such other corporation all of their stock in such company for stock having a fair market value equal to the fair market value of their stock of such investment company immediately after the exchange. For purposes of section 1001, the deemed acquisition or exchange referred to in the two preceding sentences shall be treated as a sale or exchange of property by the corporation and by the shareholders and security holders to which clause (i) is applied.",
    "For purposes of clauses (ii) and (iii), the term “securities” includes obligations of State and local governments, commodity futures contracts, shares of regulated investment companies and real estate investment trusts, and other investments constituting a security within the meaning of the Investment Company Act of 1940 ( 15 U.S.C. 80a–2(a)(36) ).",
    "Repealed. Pub. L. 98–369, div. A, title I, § 174(b)(5)(D) , July 18, 1984 , 98 Stat. 707 ]",
    "A transaction shall fail to meet the requirements of paragraph (1)(C) unless the acquired corporation distributes the stock, securities, and other properties it receives, as well as its other properties, in pursuance of the plan of reorganization. For purposes of the preceding sentence, if the acquired corporation is liquidated pursuant to the plan of reorganization, any distribution to its creditors in connection with such liquidation shall be treated as pursuant to the plan of reorganization.",
    "The Secretary may waive the application of clause (i) to any transaction subject to any conditions the Secretary may prescribe.",
    "For purposes of determining whether a transaction qualifies under paragraph (1)(D)—",
    "in the case of a transaction with respect to which the requirements of subparagraphs (A) and (B) of section 354(b)(1) are met, the term “control” has the meaning given such term by section 304(c), and",
    "in the case of a transaction with respect to which the requirements of section 355 (or so much of section 356 as relates to section 355) are met, the fact that the shareholders of the distributing corporation dispose of part or all of the distributed stock, or the fact that the corporation whose stock was distributed issues additional stock, shall not be taken into account.",
    "For purposes of this part, the term “title 11 or similar case” means—",
    "a case under title 11 of the United States Code, or",
    "a receivership, foreclosure, or similar proceeding in a Federal or State court.",
    "In applying paragraph (1)(G), a transfer of the assets of a corporation shall be treated as made in a title 11 or similar case if and only if—",
    "any party to the reorganization is under the jurisdiction of the court in such case, and",
    "the transfer is pursuant to a plan of reorganization approved by the court.",
    "If a transaction would (but for this subparagraph) qualify both—",
    "under subparagraph (G) of paragraph (1), and",
    "under any other subparagraph of paragraph (1) or under section 332 or 351,",
    "then, for purposes of this subchapter (other than section 357(c)(1)), such transaction shall be treated as qualifying only under subparagraph (G) of paragraph (1).",
    "For purposes of subparagraphs (A) and (B), in the case of a receivership, foreclosure, or similar proceeding before a Federal or State agency involving a financial institution referred to in section 581 or 591, the agency shall be treated as a court.",
    "In the case of a title 11 or similar case, the requirement of clause (ii) of paragraph (2)(E) shall be treated as met if—",
    "no former shareholder of the surviving corporation received any consideration for his stock, and",
    "the former creditors of the surviving corporation exchanged, for an amount of voting stock of the controlling corporation, debt of the surviving corporation which had a fair market value equal to 80 percent or more of the total fair market value of the debt of the surviving corporation.",
    "For purposes of this part, the term “a party to a reorganization” includes—",
    "a corporation resulting from a reorganization, and",
    "both corporations, in the case of a reorganization resulting from the acquisition by one corporation of stock or properties of another.",
    "In the case of a reorganization qualifying under paragraph (1)(B) or (1)(C) of subsection (a), if the stock exchanged for the stock or properties is stock of a corporation which is in control of the acquiring corporation, the term “a party to a reorganization” includes the corporation so controlling the acquiring corporation. In the case of a reorganization qualifying under paragraph (1)(A), (1)(B), (1)(C), or (1)(G) of subsection (a) by reason of paragraph (2)(C) of subsection (a), the term “a party to a reorganization” includes the corporation controlling the corporation to which the acquired assets or stock are transferred. In the case of a reorganization qualifying under paragraph (1)(A) or (1)(G) of subsection (a) by reason of paragraph (2)(D) of that subsection, the term “a party to a reorganization” includes the controlling corporation referred to in such paragraph (2)(D). In the case of a reorganization qualifying under subsection (a)(1)(A) by reason of subsection (a)(2)(E), the term “party to a reorganization” includes the controlling corporation referred to in subsection (a)(2)(E).",
    "For purposes of part I (other than section 304), part II, this part, and part V, the term “control” means the ownership of stock possessing at least 80 percent of the total combined voting power of all classes of stock entitled to vote and at least 80 percent of the total number of shares of all other classes of stock of the corporation."]
  -- CA:23251@RTC23251.198493826.2
  | .borrowed23251 =>
    ["The term “reorganization,” as used in this chapter, shall have the same meaning as that term is defined in Section 368 of the Internal Revenue Code."]
  -- US:381
  | .predecessor381 =>
    ["In the case of the acquisition of assets of a corporation by another corporation—",
    "in a distribution to such other corporation to which section 332 (relating to liquidations of subsidiaries) applies; or",
    "in a transfer to which section 361 (relating to nonrecognition of gain or loss to corporations) applies, but only if the transfer is in connection with a reorganization described in subparagraph (A), (C), (D), (F), or (G) of section 368(a)(1),",
    "the acquiring corporation shall succeed to and take into account, as of the close of the day of distribution or transfer, the items described in subsection (c) of the distributor or transferor corporation, subject to the conditions and limitations specified in subsections (b) and (c). For purposes of the preceding sentence, a reorganization shall be treated as meeting the requirements of subparagraph (D) or (G) of section 368(a)(1) only if the requirements of subparagraphs (A) and (B) of section 354(b)(1) are met.",
    "Except in the case of an acquisition in connection with a reorganization described in subparagraph (F) of section 368(a)(1)—",
    "The taxable year of the distributor or transferor corporation shall end on the date of distribution or transfer.",
    "For purposes of this section, the date of distribution or transfer shall be the day on which the distribution or transfer is completed; except that, under regulations prescribed by the Secretary, the date when substantially all of the property has been distributed or transferred may be used if the distributor or transferor corporation ceases all operations, other than liquidating activities, after such date.",
    "The corporation acquiring property in a distribution or transfer described in subsection (a) shall not be entitled to carry back a net operating loss or a net capital loss for a taxable year ending after the date of distribution or transfer to a taxable year of the distributor or transferor corporation.",
    "The items referred to in subsection (a) are:",
    "The net operating loss carryovers determined under section 172, subject to the following conditions and limitations:",
    "The taxable year of the acquiring corporation to which the net operating loss carryovers of the distributor or transferor corporation are first carried shall be the first taxable year ending after the date of distribution or transfer.",
    "In determining the net operating loss deduction, the portion of such deduction attributable to the net operating loss carryovers of the distributor or transferor corporation to the first taxable year of the acquiring corporation ending after the date of distribution or transfer shall be limited to an amount which bears the same ratio to the taxable income (determined without regard to a net operating loss deduction) of the acquiring corporation in such taxable year as the number of days in the taxable year after the date of distribution or transfer bears to the total number of days in the taxable year.",
    "For the purpose of determining the amount of the net operating loss carryovers under section 172(b)(2), a net operating loss for a taxable year (hereinafter in this subparagraph referred to as the “loss year”) of a distributor or transferor corporation which ends on or before the end of a loss year of the acquiring corporation shall be considered to be a net operating loss for a year prior to such loss year of the acquiring corporation. For the same purpose, the taxable income for a “prior taxable year” (as the term is used in section 172(b)(2)) shall be computed as provided in such section; except that, if the date of distribution or transfer is on a day other than the last day of a taxable year of the acquiring corporation—",
    "such taxable year shall (for the purpose of this subparagraph only) be considered to be 2 taxable years (hereinafter in this subparagraph referred to as the “pre-acquisition part year” and the “post-acquisition part year”);",
    "the pre-acquisition part year shall begin on the same day as such taxable year begins and shall end on the date of distribution or transfer;",
    "the post-acquisition part year shall begin on the day following the date of distribution or transfer and shall end on the same day as the end of such taxable year;",
    "the taxable income for such taxable year (computed with the modifications specified in section 172(b)(2)(A) but without a net operating loss deduction) shall be divided between the pre-acquisition part year and the post-acquisition part year in proportion to the number of days in each;",
    "the net operating loss deduction for the pre-acquisition part year shall be determined as provided in section 172(b)(2)(B), 1 1 See References in Text note below. but without regard to a net operating loss year of the distributor or transferor corporation; and",
    "the net operating loss deduction for the post-acquisition part year shall be determined as provided in section 172(b)(2)(B). 1",
    "In the case of a distribution or transfer described in subsection (a)—",
    "the earnings and profits or deficit in earnings and profits, as the case may be, of the distributor or transferor corporation shall, subject to subparagraph (B), be deemed to have been received or incurred by the acquiring corporation as of the close of the date of the distribution or transfer; and",
    "a deficit in earnings and profits of the distributor, transferor, or acquiring corporation shall be used only to offset earnings and profits accumulated after the date of transfer. For this purpose, the earnings and profits for the taxable year of the acquiring corporation in which the distribution or transfer occurs shall be deemed to have been accumulated after such distribution or transfer in an amount which bears the same ratio to the undistributed earnings and profits of the acquiring corporation for such taxable year (computed without regard to any earnings and profits received from the distributor or transferor corporation, as described in subparagraph (A) of this paragraph) as the number of days in the taxable year after the date of distribution or transfer bears to the total number of days in the taxable year.",
    "The capital loss carryover determined under section 1212, subject to the following conditions and limitations:",
    "The taxable year of the acquiring corporation to which the capital loss carryover of the distributor or transferor corporation is first carried shall be the first taxable year ending after the date of distribution or transfer.",
    "The capital loss carryover shall be a short-term capital loss in the taxable year determined under subparagraph (A) but shall be limited to an amount which bears the same ratio to the capital gain net income (determined without regard to a short-term capital loss attributable to capital loss carryover), if any, of the acquiring corporation in such taxable year as the number of days in the taxable year after the date of distribution or transfer bears to the total number of days in the taxable year.",
    "For purposes of determining the amount of such capital loss carryover to taxable years following the taxable year determined under subparagraph (A), the capital gain net income in the taxable year determined under subparagraph (A) shall be considered to be an amount equal to the amount determined under subparagraph (B).",
    "The acquiring corporation shall use the method of accounting used by the distributor or transferor corporation on the date of distribution or transfer unless different methods were used by several distributor or transferor corporations or by a distributor or transferor corporation and the acquiring corporation. If different methods were used, the acquiring corporation shall use the method or combination of methods of computing taxable income adopted pursuant to regulations prescribed by the Secretary.",
    "In any case in which inventories are received by the acquiring corporation, such inventories shall be taken by such corporation (in determining its income) on the same basis on which such inventories were taken by the distributor or transferor corporation, unless different methods were used by several distributor or transferor corporations or by a distributor or transferor corporation and the acquiring corporation. If different methods were used, the acquiring corporation shall use the method or combination of methods of taking inventory adopted pursuant to regulations prescribed by the Secretary.",
    "The acquiring corporation shall be treated as the distributor or transferor corporation for purposes of computing the depreciation allowance under sections 167 and 168 on property acquired in a distribution or transfer with respect to so much of the basis in the hands of the acquiring corporation as does not exceed the adjusted basis in the hands of the distributor or transferor corporation.",
    "",
    "If the acquiring corporation acquires installment obligations (the income from which the distributor or transferor corporation reports on the installment basis under section 453) the acquiring corporation shall, for purposes of section 453, be treated as if it were the distributor or transferor corporation.",
    "If the acquiring corporation assumes liability for bonds of the distributor or transferor corporation issued at a discount or premium, the acquiring corporation shall be treated as the distributor or transferor corporation after the date of distribution or transfer for purposes of determining the amount of amortization allowable or includible with respect to such discount or premium.",
    "The acquiring corporation shall be entitled to deduct, as if it were the distributor or transferor corporation, expenses deferred under section 616 (relating to certain development expenditures) if the distributor or transferor corporation has so elected.",
    "The acquiring corporation shall be considered to be the distributor or transferor corporation after the date of distribution or transfer for the purpose of determining the amounts deductible under section 404 with respect to pension plans, employees’ annuity plans, and stock bonus and profit-sharing plans.",
    "If the acquiring corporation is entitled to the recovery of any amounts previously deducted by (or allowable as credits to) the distributor or transferor corporation, the acquiring corporation shall succeed to the treatment under section 111 which would apply to such amounts in the hands of the distributor or transferor corporation.",
    "The acquiring corporation shall be treated as the distributor or transferor corporation after the date of distribution or transfer for purposes of applying section 1033.",
    "The dividend carryover (described in section 564) to taxable years ending after the date of distribution or transfer.",
    "",
    "If the acquiring corporation—",
    "assumes an obligation of the distributor or transferor corporation which, after the date of the distribution or transfer, gives rise to a liability, and",
    "such liability, if paid or accrued by the distributor or transferor corporation, would have been deductible in computing its taxable income,",
    "the acquiring corporation shall be entitled to deduct such items when paid or accrued, as the case may be, as if such corporation were the distributor or transferor corporation. This paragraph shall not apply if such obligations are reflected in the amount of stock, securities, or property transferred by the acquiring corporation to the transferor corporation for the property of the transferor corporation.",
    "If the acquiring corporation pays a deficiency dividend (as defined in section 547(d)) with respect to the distributor or transferor corporation, such distributor or transferor corporation shall, with respect to such payments, be entitled to the deficiency dividend deduction provided in section 547.",
    "The acquiring corporation shall be considered to be the distributor or transferor corporation for the purpose of determining the applicability of section 613(c)(3) (relating to extraction of ores or minerals from the ground).",
    "Contributions made in the taxable year ending on the date of distribution or transfer and the 4 prior taxable years by the distributor or transferor corporation in excess of the amount deductible under section 170(b)(2) for such taxable years shall be deductible by the acquiring corporation for its taxable years which begin after the date of distribution or transfer, subject to the limitations imposed in section 170(b)(2). In applying the preceding sentence, each taxable year of the distributor or transferor corporation beginning on or before the date of distribution or transfer shall be treated as a prior taxable year with reference to the acquiring corporation’s taxable years beginning after such date.",
    "The carryover of disallowed business interest described in section 163(j)(2) to taxable years ending after the date of distribution or transfer.",
    "",
    "If the acquiring corporation is an insurance company taxable under subchapter L, there shall be taken into account (to the extent proper to carry out the purposes of this section and of subchapter L, and under such regulations as may be prescribed by the Secretary) the items required to be taken into account for purposes of subchapter L in respect of the distributor or transferor corporation.",
    "If the acquiring corporation pays a deficiency dividend (as defined in section 860(f)) with respect to the distributor or transferor corporation, such distributor or transferor corporation shall, with respect to such payments, be entitled to the deficiency dividend deduction provided in section 860.",
    "The acquiring corporation shall take into account (to the extent proper to carry out the purposes of this section and section 38, and under such regulations as may be prescribed by the Secretary) the items required to be taken into account for purposes of section 38 in respect of the distributor or transferor corporation.",
    "The acquiring corporation shall take into account (to the extent proper to carry out the purposes of this section and section 53, and under such regulations as may be prescribed by the Secretary) the items required to be taken into account for purposes of section 53 in respect of the distributor or transferor corporation.",
    "The acquiring corporation shall take into account (to the extent proper to carry out the purposes of this section and subchapter U, and under such regulations as may be prescribed by the Secretary) the items required to be taken into account for purposes of subchapter U in respect of the distributor or transferor corporation."]
  -- CA:23253@RTC23253.200086256
  | .transferYear23253 =>
    ["Section 381(b) of the Internal Revenue Code, relating to operating rules, shall apply in determining the close of the taxable year. If a short period year is required by use of Section 381(b) of the Internal Revenue Code, the transferor’s short year tax shall be computed using the provisions of Section 23151.1 for general corporations or Section 23181 for banks and financial corporations."]
  -- CA:24471@RTC24471.199111782
  | .substituted24471 =>
    ["Section 381(c) of the Internal Revenue Code, relating to items of the distributor or transferor corporation, is modified to provide that, in lieu of paragraph (24), relating to credit under Section 38, and paragraph (25), relating to credit under Section 53, the acquiring corporation shall take into account (to the extent proper to carry out the purposes of Section 381 of the Internal Revenue Code) the items required to be taken into account for purposes of each credit allowable under this part with respect to the distributor or transferor corporation."]
  -- CA:24471.5@RTC24471.5.2025231108
  | .blocked244715 =>
    ["Section 381(c)(20) of the Internal Revenue Code, relating to carryforward of disallowed business interest, shall not apply."]
  -- CA:17322.5@RTC17322.5.202523147
  | .blocked173225 =>
    ["Section 381(c)(20) of the Internal Revenue Code, relating to carryforward of disallowed business interest, shall not apply."]
  -- US:382
  | .limited382 =>
    ["The amount of the taxable income of any new loss corporation for any post-change year which may be offset by pre-change losses shall not exceed the section 382 limitation for such year.",
    "For purposes of this section—",
    "Except as otherwise provided in this section, the section 382 limitation for any post-change year is an amount equal to—",
    "the value of the old loss corporation, multiplied by",
    "the long-term tax-exempt rate.",
    "If the section 382 limitation for any post-change year exceeds the taxable income of the new loss corporation for such year which was offset by pre-change losses, the section 382 limitation for the next post-change year shall be increased by the amount of such excess.",
    "In the case of any post-change year which includes the change date—",
    "Subsection (a) shall not apply to the portion of the taxable income for such year which is allocable to the period in such year on or before the change date. Except as provided in subsection (h)(5) and in regulations, taxable income shall be allocated ratably to each day in the year.",
    "For purposes of applying the limitation of subsection (a) to the remainder of the taxable income for such year, the section 382 limitation shall be an amount which bears the same ratio to such limitation (determined without regard to this paragraph) as—",
    "the number of days in such year after the change date, bears to",
    "the total number of days in such year.",
    "Except as provided in paragraph (2), if the new loss corporation does not continue the business enterprise of the old loss corporation at all times during the 2-year period beginning on the change date, the section 382 limitation for any post-change year shall be zero.",
    "The section 382 limitation for any post-change year shall not be less than the sum of—",
    "any increase in such limitation under—",
    "subsection (h)(1)(A) for recognized built-in gains for such year, and",
    "subsection (h)(1)(C) for gain recognized by reason of an election under section 338, plus",
    "any increase in such limitation under subsection (b)(2) for amounts described in subparagraph (A) which are carried forward to such year.",
    "For purposes of this section—",
    "The term “pre-change loss” means—",
    "any net operating loss carryforward of the old loss corporation to the taxable year ending with the ownership change or in which the change date occurs, and",
    "the net operating loss of the old loss corporation for the taxable year in which the ownership change occurs to the extent such loss is allocable to the period in such year on or before the change date.",
    "Except as provided in subsection (h)(5) and in regulations, the net operating loss shall, for purposes of subparagraph (B), be allocated ratably to each day in the year.",
    "The term “post-change year” means any taxable year ending after the change date.",
    "The term “pre-change loss” shall include any carryover of disallowed interest described in section 163(j)(2) under rules similar to the rules of paragraph (1).",
    "For purposes of this section—",
    "Except as otherwise provided in this subsection, the value of the old loss corporation is the value of the stock of such corporation (including any stock described in section 1504(a)(4)) immediately before the ownership change.",
    "If a redemption or other corporate contraction occurs in connection with an ownership change, the value under paragraph (1) shall be determined after taking such redemption or other corporate contraction into account.",
    "Except as otherwise provided in regulations, in determining the value of any old loss corporation which is a foreign corporation, there shall be taken into account only items treated as connected with the conduct of a trade or business in the United States.",
    "For purposes of this section—",
    "The long-term tax-exempt rate shall be the highest of the adjusted Federal long-term rates in effect for any month in the 3-calendar-month period ending with the calendar month in which the change date occurs.",
    "For purposes of paragraph (1), the term “adjusted Federal long-term rate” means the Federal long-term rate determined under section 1274(d), except that—",
    "paragraphs (2) and (3) thereof shall not apply, and",
    "such rate shall be properly adjusted for differences between rates on long-term taxable and tax-exempt obligations.",
    "For purposes of this section—",
    "There is an ownership change if, immediately after any owner shift involving a 5-percent shareholder or any equity structure shift—",
    "the percentage of the stock of the loss corporation owned by 1 or more 5-percent shareholders has increased by more than 50 percentage points, over",
    "the lowest percentage of stock of the loss corporation (or any predecessor corporation) owned by such shareholders at any time during the testing period.",
    "There is an owner shift involving a 5-percent shareholder if—",
    "there is any change in the respective ownership of stock of a corporation, and",
    "such change affects the percentage of stock of such corporation owned by any person who is a 5-percent shareholder before or after such change.",
    "The term “equity structure shift” means any reorganization (within the meaning of section 368). Such term shall not include—",
    "any reorganization described in subparagraph (D) or (G) of section 368(a)(1) unless the requirements of section 354(b)(1) are met, and",
    "any reorganization described in subparagraph (F) of section 368(a)(1).",
    "To the extent provided in regulations, the term “equity structure shift” includes taxable reorganization-type transactions, public offerings, and similar transactions.",
    "Except as provided in subparagraphs (B)(i) and (C), in determining whether an ownership change has occurred, all stock owned by shareholders of a corporation who are not 5-percent shareholders of such corporation shall be treated as stock owned by 1 5-percent shareholder of such corporation.",
    "For purposes of determining whether an equity structure shift (or subsequent transaction) is an ownership change—",
    "Subparagraph (A) shall be applied separately with respect to each group of shareholders (immediately before such equity structure shift) of each corporation which was a party to the reorganization involved in such equity structure shift.",
    "Unless a different proportion is established, acquisitions of stock after such equity structure shift shall be treated as being made proportionately from all shareholders immediately before such acquisition.",
    "Except as provided in regulations, rules similar to the rules of subparagraph (B) shall apply in determining whether there has been an owner shift involving a 5-percent shareholder and whether such shift (or subsequent transaction) results in an ownership change.",
    "If any stock held by a 50-percent shareholder is treated by such shareholder as becoming worthless during any taxable year of such shareholder and such stock is held by such shareholder as of the close of such taxable year, for purposes of determining whether an ownership change occurs after the close of such taxable year, such shareholder—",
    "shall be treated as having acquired such stock on the 1st day of his 1st succeeding taxable year, and",
    "shall not be treated as having owned such stock during any prior period.",
    "For purposes of the preceding sentence, the term “50-percent shareholder” means any person owning 50 percent or more of the stock of the corporation at any time during the 3-year period ending on the last day of the taxable year with respect to which the stock was so treated.",
    "For purposes of this section—",
    "If the old loss corporation has a net unrealized built-in gain, the section 382 limitation for any recognition period taxable year shall be increased by the recognized built-in gains for such taxable year.",
    "The increase under clause (i) for any recognition period taxable year shall not exceed—",
    "the net unrealized built-in gain, reduced by",
    "recognized built-in gains for prior years ending in the recognition period.",
    "If the old loss corporation has a net unrealized built-in loss, the recognized built-in loss for any recognition period taxable year shall be subject to limitation under this section in the same manner as if such loss were a pre-change loss.",
    "Clause (i) shall apply to recognized built-in losses for any recognition period taxable year only to the extent such losses do not exceed—",
    "the net unrealized built-in loss, reduced by",
    "recognized built-in losses for prior taxable years ending in the recognition period.",
    "If an election under section 338 is made in connection with an ownership change and the net unrealized built-in gain is zero by reason of paragraph (3)(B), then, with respect to such change, the section 382 limitation for the post-change year in which gain is recognized by reason of such election shall be increased by the lesser of—",
    "the recognized built-in gains by reason of such election, or",
    "the net unrealized built-in gain (determined without regard to paragraph (3)(B)).",
    "The term “recognized built-in gain” means any gain recognized during the recognition period on the disposition of any asset to the extent the new loss corporation establishes that—",
    "such asset was held by the old loss corporation immediately before the change date, and",
    "such gain does not exceed the excess of—",
    "the fair market value of such asset on the change date, over",
    "the adjusted basis of such asset on such date.",
    "The term “recognized built-in loss” means any loss recognized during the recognition period on the disposition of any asset except to the extent the new loss corporation establishes that—",
    "such asset was not held by the old loss corporation immediately before the change date, or",
    "such loss exceeds the excess of—",
    "the adjusted basis of such asset on the change date, over",
    "the fair market value of such asset on such date.",
    "Such term includes any amount allowable as depreciation, amortization, or depletion for any period within the recognition period except to the extent the new loss corporation establishes that the amount so allowable is not attributable to the excess described in clause (ii).",
    "The terms “net unrealized built-in gain” and “net unrealized built-in loss” mean, with respect to any old loss corporation, the amount by which—",
    "the fair market value of the assets of such corporation immediately before an ownership change is more or less, respectively, than",
    "the aggregate adjusted basis of such assets at such time.",
    "If a redemption or other corporate contraction occurs in connection with an ownership change, to the extent provided in regulations, determinations under clause (i) shall be made after taking such redemption or other corporate contraction into account.",
    "If the amount of the net unrealized built-in gain or net unrealized built-in loss (determined without regard to this subparagraph) of any old loss corporation is not greater than the lesser of—",
    "15 percent of the amount determined for purposes of subparagraph (A)(i)(I), or",
    "$10,000,000,",
    "the net unrealized built-in gain or net unrealized built-in loss shall be zero.",
    "In computing any net unrealized built-in gain or net unrealized built-in loss under clause (i), except as provided in regulations, there shall not be taken into account—",
    "any cash or cash item, or",
    "any marketable security which has a value which does not substantially differ from adjusted basis.",
    "If a deduction for any portion of a recognized built-in loss is disallowed for any post-change year, such portion—",
    "shall be carried forward to subsequent taxable years under rules similar to the rules for the carrying forward of net operating losses (or to the extent the amount so disallowed is attributable to capital losses, under rules similar to the rules for the carrying forward of net capital losses), but",
    "shall be subject to limitation under this section in the same manner as a pre-change loss.",
    "For purposes of subsection (b)(3)—",
    "in applying subparagraph (A) thereof, taxable income shall be computed without regard to recognized built-in gains to the extent such gains increased the section 382 limitation for the year (or recognized built-in losses to the extent such losses are treated as pre-change losses), and gain described in paragraph (1)(C), for the year, and",
    "in applying subparagraph (B) thereof, the section 382 limitation shall be computed without regard to recognized built-in gains, and gain described in paragraph (1)(C), for the year.",
    "Any item of income which is properly taken into account during the recognition period but which is attributable to periods before the change date shall be treated as a recognized built-in gain for the taxable year in which it is properly taken into account.",
    "Any amount which is allowable as a deduction during the recognition period (determined without regard to any carryover) but which is attributable to periods before the change date shall be treated as a recognized built-in loss for the taxable year for which it is allowable as a deduction.",
    "The amount of the net unrealized built-in gain or loss shall be properly adjusted for amounts which would be treated as recognized built-in gains or losses under this paragraph if such amounts were properly taken into account (or allowable as a deduction) during the recognition period.",
    "The term “recognition period” means, with respect to any ownership change, the 5-year period beginning on the change date.",
    "The term “recognition period taxable year” means any taxable year any portion of which is in the recognition period.",
    "If 80 percent or more in value of the stock of a corporation is acquired in 1 transaction (or in a series of related transactions during any 12-month period), for purposes of determining the net unrealized built-in loss, the fair market value of the assets of such corporation shall not exceed the grossed up amount paid for such stock properly adjusted for indebtedness of the corporation and other relevant items.",
    "The Secretary shall prescribe such regulations as may be necessary to carry out the purposes of this subsection where property held on the change date was acquired (or is subsequently transferred) in a transaction where gain or loss is not recognized (in whole or in part).",
    "For purposes of this section—",
    "Except as otherwise provided in this section, the testing period is the 3-year period ending on the day of any owner shift involving a 5-percent shareholder or equity structure shift.",
    "If there has been an ownership change under this section, the testing period for determining whether a 2nd ownership change has occurred shall not begin before the 1st day following the change date for such earlier ownership change.",
    "The testing period shall not begin before the earlier of the 1st day of the 1st taxable year from which there is a carryforward of a loss or of an excess credit to the 1st post-change year or the taxable year in which the transaction being tested occurs. Except as provided in regulations, this paragraph shall not apply to any loss corporation which has a net unrealized built-in loss (determined after application of subsection (h)(3)(B)).",
    "For purposes of this section, the change date is—",
    "in the case where the last component of an ownership change is an owner shift involving a 5-percent shareholder, the date on which such shift occurs, and",
    "in the case where the last component of an ownership change is an equity structure shift, the date of the reorganization.",
    "For purposes of this section—",
    "The term “loss corporation” means a corporation entitled to use a net operating loss carryover or having a net operating loss for the taxable year in which the ownership change occurs. Such term shall include any corporation entitled to use a carryforward of disallowed interest described in section 381(c)(20). Except to the extent provided in regulations, such term includes any corporation with a net unrealized built-in loss.",
    "The term “old loss corporation” means any corporation—",
    "with respect to which there is an ownership change, and",
    "which (before the ownership change) was a loss corporation.",
    "The term “new loss corporation” means a corporation which (after an ownership change) is a loss corporation. Nothing in this section shall be treated as implying that the same corporation may not be both the old loss corporation and the new loss corporation.",
    "Taxable income shall be computed with the modifications set forth in section 172(d).",
    "The term “value” means fair market value.",
    "Except as provided in regulations and subsection (e), the term “stock” means stock other than stock described in section 1504(a)(4).",
    "The Secretary shall prescribe such regulations as may be necessary—",
    "to treat warrants, options, contracts to acquire stock, convertible debt interests, and other similar interests as stock, and",
    "to treat stock as not stock.",
    "Determinations of the percentage of stock of any corporation held by any person shall be made on the basis of value.",
    "The term “5-percent shareholder” means any person holding 5 percent or more of the stock of the corporation at any time during the testing period.",
    "For purposes of this section—",
    "Any capital contribution received by an old loss corporation as part of a plan a principal purpose of which is to avoid or increase any limitation under this section shall not be taken into account for purposes of this section.",
    "For purposes of subparagraph (A), any capital contribution made during the 2-year period ending on the change date shall, except as provided in regulations, be treated as part of a plan described in subparagraph (A).",
    "In the case of any pre-change loss for any taxable year (hereinafter in this subparagraph referred to as the “loss year”) subject to limitation under this section, for purposes of determining under the 2nd sentence of section 172(b)(2) the amount of such loss which may be carried to any taxable year, taxable income for any taxable year shall be treated as not greater than—",
    "the section 382 limitation for such taxable year, reduced by",
    "the unused pre-change losses for taxable years preceding the loss year.",
    "Similar rules shall apply in the case of any credit or loss subject to limitation under section 383.",
    "In any case in which—",
    "a pre-change loss of a loss corporation for any taxable year is subject to a section 382 limitation, and",
    "a net operating loss of such corporation from such taxable year is not subject to such limitation,",
    "taxable income shall be treated as having been offset first by the loss subject to such limitation.",
    "Section 318 (relating to constructive ownership of stock) shall apply in determining ownership of stock, except that—",
    "paragraphs (1) and (5)(B) of section 318(a) shall not apply and an individual and all members of his family described in paragraph (1) of section 318(a) shall be treated as 1 individual for purposes of applying this section,",
    "paragraph (2) of section 318(a) shall be applied—",
    "without regard to the 50-percent limitation contained in subparagraph (C) thereof, and",
    "except as provided in regulations, by treating stock attributed thereunder as no longer being held by the entity from which attributed,",
    "paragraph (3) of section 318(a) shall be applied only to the extent provided in regulations,",
    "except to the extent provided in regulations, an option to acquire stock shall be treated as exercised if such exercise results in an ownership change, and",
    "in attributing stock from an entity under paragraph (2) of section 318(a), there shall not be taken into account—",
    "in the case of attribution from a corporation, stock which is not treated as stock for purposes of this section, or",
    "in the case of attribution from another entity, an interest in such entity similar to stock described in subclause (I).",
    "A rule similar to the rule of clause (iv) shall apply in the case of any contingent purchase, warrant, convertible debt, put, stock subject to a risk of forfeiture, contract to acquire stock, or similar interests.",
    "If—",
    "the basis of any stock in the hands of any person is determined—",
    "under section 1014 (relating to property acquired from a decedent),",
    "section 1015 (relating to property acquired by a gift or transfer in trust), or",
    "section 1041(b)(2) (relating to transfers of property between spouses or incident to divorce),",
    "stock is received by any person in satisfaction of a right to receive a pecuniary bequest, or",
    "stock is acquired by a person pursuant to any divorce or separation instrument (within the meaning of section 121(d)(3)(C)),",
    "such person shall be treated as owning such stock during the period such stock was owned by the person from whom it was acquired.",
    "Except as provided in regulations, any change in proportionate ownership which is attributable solely to fluctuations in the relative fair market values of different classes of stock shall not be taken into account.",
    "If, immediately after an ownership change, the new loss corporation has substantial nonbusiness assets, the value of the old loss corporation shall be reduced by the excess (if any) of—",
    "the fair market value of the nonbusiness assets of the old loss corporation, over",
    "the nonbusiness asset share of indebtedness for which such corporation is liable.",
    "For purposes of subparagraph (A)—",
    "The old loss corporation shall be treated as having substantial nonbusiness assets if at least ⅓ of the value of the total assets of such corporation consists of nonbusiness assets.",
    "A regulated investment company to which part I of subchapter M applies, a real estate investment trust to which part II of subchapter M applies, or a REMIC to which part IV of subchapter M applies, shall not be treated as a new loss corporation having substantial nonbusiness assets.",
    "For purposes of this paragraph, the term “nonbusiness assets” means assets held for investment.",
    "For purposes of this paragraph, the nonbusiness asset share of the indebtedness of the corporation is an amount which bears the same ratio to such indebtedness as—",
    "the fair market value of the nonbusiness assets of the corporation, bears to",
    "the fair market value of all assets of such corporation.",
    "For purposes of this paragraph, stock and securities in any subsidiary corporation shall be disregarded and the parent corporation shall be deemed to own its ratable share of the subsidiary’s assets. For purposes of the preceding sentence, a corporation shall be treated as a subsidiary if the parent owns 50 percent or more of the combined voting power of all classes of stock entitled to vote, and 50 percent or more of the total value of shares of all classes of stock.",
    "Subsection (a) shall not apply to any ownership change if—",
    "the old loss corporation is (immediately before such ownership change) under the jurisdiction of the court in a title 11 or similar case, and",
    "the shareholders and creditors of the old loss corporation (determined immediately before such ownership change) own (after such ownership change and as a result of being shareholders or creditors immediately before such change) stock of the new loss corporation (or stock of a controlling corporation if also in bankruptcy) which meets the requirements of section 1504(a)(2) (determined by substituting “50 percent” for “80 percent” each place it appears).",
    "In any case to which subparagraph (A) applies, the pre-change losses and excess credits (within the meaning of section 383(a)(2)) which may be carried to a post-change year shall be computed as if no deduction was allowable under this chapter for the interest paid or accrued by the old loss corporation on indebtedness which was converted into stock pursuant to title 11 or similar case during—",
    "any taxable year ending during the 3-year period preceding the taxable year in which the ownership change occurs, and",
    "the period of the taxable year in which the ownership change occurs on or before the change date.",
    "In applying section 108(e)(8) to any case to which subparagraph (A) applies, there shall not be taken into account any indebtedness for interest described in subparagraph (B).",
    "If, during the 2-year period immediately following an ownership change to which this paragraph applies, an ownership change of the new loss corporation occurs, this paragraph shall not apply and the section 382 limitation with respect to the 2nd ownership change for any post-change year ending after the change date of the 2nd ownership change shall be zero.",
    "For purposes of subparagraph (A)(ii), stock transferred to a creditor shall be taken into account only to the extent such stock is transferred in satisfaction of indebtedness and only if such indebtedness—",
    "was held by the creditor at least 18 months before the date of the filing of the title 11 or similar case, or",
    "arose in the ordinary course of the trade or business of the old loss corporation and is held by the person who at all times held the beneficial interest in such indebtedness.",
    "For purposes of this paragraph, the term “title 11 or similar case” has the meaning given such term by section 368(a)(3)(A).",
    "A new loss corporation may elect, subject to such terms and conditions as the Secretary may prescribe, not to have the provisions of this paragraph apply.",
    "If paragraph (5) does not apply to any reorganization described in subparagraph (G) of section 368(a)(1) or any exchange of debt for stock in a title 11 or similar case (as defined in section 368(a)(3)(A)), the value under subsection (e) shall reflect the increase (if any) in value of the old loss corporation resulting from any surrender or cancellation of creditors’ claims in the transaction.",
    "The Secretary shall by regulation provide for the application of this section to the alternative tax net operating loss deduction under section 56(d).",
    "Except as provided in regulations, any entity and any predecessor or successor entities of such entity shall be treated as 1 entity.",
    "The Secretary shall prescribe such regulations as may be necessary or appropriate to carry out the purposes of this section and section 383, including (but not limited to) regulations—",
    "providing for the application of this section and section 383 where an ownership change with respect to the old loss corporation is followed by an ownership change with respect to the new loss corporation, and",
    "providing for the application of this section and section 383 in the case of a short taxable year,",
    "providing for such adjustments to the application of this section and section 383 as is necessary to prevent the avoidance of the purposes of this section and section 383, including the avoidance of such purposes through the use of related persons, pass-thru entities, or other intermediaries,",
    "providing for the application of subsection (g)(4) where there is only 1 corporation involved, and",
    "providing, in the case of any group of corporations described in section 1563(a) (determined by substituting “50 percent” for “80 percent” each place it appears and determined without regard to paragraph (4) thereof), appropriate adjustments to value, built-in gain or loss, and other items so that items are not omitted or taken into account more than once.",
    "The limitation contained in subsection (a) shall not apply in the case of an ownership change which is pursuant to a restructuring plan of a taxpayer which—",
    "is required under a loan agreement or a commitment for a line of credit entered into with the Department of the Treasury under the Emergency Economic Stabilization Act of 2008, and",
    "is intended to result in a rationalization of the costs, capitalization, and capacity with respect to the manufacturing workforce of, and suppliers to, the taxpayer and its subsidiaries.",
    "Paragraph (1) shall not apply in the case of any subsequent ownership change unless such ownership change is described in such paragraph.",
    "Paragraph (1) shall not apply in the case of any ownership change if, immediately after such ownership change, any person (other than a voluntary employees’ beneficiary association under section 501(c)(9)) owns stock of the new loss corporation possessing 50 percent or more of the total combined voting power of all classes of stock entitled to vote, or of the total value of the stock of such corporation.",
    "Related persons shall be treated as a single person for purposes of this paragraph.",
    "For purposes of clause (i), a person shall be treated as related to another person if—",
    "such person bears a relationship to such other person described in section 267(b) or 707(b), or",
    "such persons are members of a group of persons acting in concert."]
  -- CA:24459@RTC24459.2025231105
  | .california24459 =>
    ["(a) Section 382(n) of the Internal Revenue Code, relating to special rule for certain ownership changes, shall not apply.",
    "(b) Section 382(d)(3) of the Internal Revenue Code, relating to application to carryforward of disallowed interest, shall not apply.",
    "(c) The amendments made by Section 13301(b)(3) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) to Section 382(k)(1) of the Internal Revenue Code, relating to loss corporation, shall not apply."]
  -- CA:17323@RTC17323.202523148
  | .california17323 =>
    ["(a) Section 382(n) of the Internal Revenue Code, relating to special rule for certain ownership changes, shall not apply.",
    "(b) Section 382(d)(3) of the Internal Revenue Code, relating to application to carryforward of disallowed interest, shall not apply.",
    "(c) The amendments made by Section 13301(b)(3) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) to Section 382(k)(1) of the Internal Revenue Code, relating to loss corporation, shall not apply."]
  -- CA:24458@RTC24458.20094011
  | .bank24458 =>
    ["Internal Revenue Service Notice 2008-83, 2008-42 I.R.B. 905, issued on October 20, 2008, relating to the treatment of deductions under Section 382(h) of the Internal Revenue Code following an ownership change, shall not be applicable for purposes of taxes imposed under Part 11 (commencing with Section 23001) of Division 2, of this code with respect to any ownership change occurring at any time."]
  -- CA:24472@RTC24472.200154339
  | .discharge24472 =>
    ["The amendments to Section 382 of the Internal Revenue Code made by Section 13226 of the Revenue Reconciliation Act of 1993 (P.L. 103-66), relating to modifications of discharge of indebtedness provisions, shall apply to discharges occurring on or after January 1, 1996, in taxable years beginning on or after January 1, 1996."]
  -- US:383
  | .excess383 =>
    ["Under regulations, if an ownership change occurs with respect to a corporation, the amount of any excess credit for any taxable year which may be used in any post-change year shall be limited to an amount determined on the basis of the tax liability which is attributable to so much of the taxable income as does not exceed the section 382 limitation for such post-change year to the extent available after the application of section 382 and subsections (b) and (c) of this section.",
    "For purposes of paragraph (1), the term “excess credit” means—",
    "any unused general business credit of the corporation under section 39, and",
    "any unused minimum tax credit of the corporation under section 53.",
    "If an ownership change occurs with respect to a corporation, the amount of any net capital loss under section 1212 for any taxable year before the 1st post-change year which may be used in any post-change year shall be limited under regulations which shall be based on the principles applicable under section 382. Such regulations shall provide that any such net capital loss used in a post-change year shall reduce the section 382 limitation which is applied to pre-change losses under section 382 for such year.",
    "If an ownership change occurs with respect to a corporation, the amount of any excess foreign taxes under section 904(c) for any taxable year before the 1st post-change taxable year shall be limited under regulations which shall be consistent with purposes of this section and section 382.",
    "For purposes of this section, rules similar to the rules of subsections (b)(3) and (d)(1)(B) of section 382 shall apply.",
    "Terms used in this section shall have the same respective meanings as when used in section 382, except that appropriate adjustments shall be made to take into account that the limitations of this section apply to credits and net capital losses."]
  -- US:384
  | .crossed384 =>
    ["If—",
    "a corporation acquires directly (or through 1 or more other corporations) control of another corporation, or",
    "the assets of a corporation are acquired by another corporation in a reorganization described in subparagraph (A), (C), or (D) of section 368(a)(1), and",
    "either of such corporations is a gain corporation,",
    "income for any recognition period taxable year (to the extent attributable to recognized built-in gains) shall not be offset by any preacquisition loss (other than a preacquisition loss of the gain corporation).",
    "Subsection (a) shall not apply to the preacquisition loss of any corporation if such corporation and the gain corporation were members of the same controlled group at all times during the 5-year period ending on the acquisition date.",
    "For purposes of this subsection, the term “controlled group” means a controlled group of corporations (as defined in section 1563(a)); except that—",
    "“more than 50 percent” shall be substituted for “at least 80 percent” each place it appears,",
    "the ownership requirements of section 1563(a) must be met both with respect to voting power and value, and",
    "the determination shall be made without regard to subsection (a)(4) of section 1563.",
    "If either of the corporations referred to in paragraph (1) was not in existence throughout the 5-year period referred to in paragraph (1), the period during which such corporation was in existence (or if both, the shorter of such periods) shall be substituted for such 5-year period.",
    "For purposes of this section—",
    "The term “recognized built-in gain” means any gain recognized during the recognition period on the disposition of any asset except to the extent the gain corporation (or, in any case described in subsection (a)(1)(B), the acquiring corporation) establishes that—",
    "such asset was not held by the gain corporation on the acquisition date, or",
    "such gain exceeds the excess (if any) of—",
    "the fair market value of such asset on the acquisition date, over",
    "the adjusted basis of such asset on such date.",
    "Any item of income which is properly taken into account for any recognition period taxable year but which is attributable to periods before the acquisition date shall be treated as a recognized built-in gain for the taxable year in which it is properly taken into account and shall be taken into account in determining the amount of the net unrealized built-in gain.",
    "The amount of the recognized built-in gains for any recognition period taxable year shall not exceed—",
    "the net unrealized built-in gain, reduced by",
    "the recognized built-in gains for prior years ending in the recognition period which (but for this section) would have been offset by preacquisition losses.",
    "The term “acquisition date” means—",
    "in any case described in subsection (a)(1)(A), the date on which the acquisition of control occurs, or",
    "in any case described in subsection (a)(1)(B), the date of the transfer in the reorganization.",
    "The term “preacquisition loss” means—",
    "any net operating loss carryforward to the taxable year in which the acquisition date occurs, and",
    "any net operating loss for the taxable year in which the acquisition date occurs to the extent such loss is allocable to the period in such year on or before the acquisition date.",
    "Except as provided in regulations, the net operating loss shall, for purposes of clause (ii), be allocated ratably to each day in the year.",
    "In the case of a corporation with a net unrealized built-in loss, the term “preacquisition loss” includes any recognized built-in loss.",
    "The term “gain corporation” means any corporation with a net unrealized built-in gain.",
    "The term “control” means ownership of stock in a corporation which meets the requirements of section 1504(a)(2).",
    "Except as provided in regulations and except for purposes of subsection (b), all corporations which are members of the same affiliated group immediately before the acquisition date shall be treated as 1 corporation. To the extent provided in regulations, section 1504 shall be applied without regard to subsection (b) thereof for purposes of the preceding sentence.",
    "Any reference in this section to a corporation shall include a reference to any predecessor or successor thereof.",
    "Except as provided in regulations, the terms “net unrealized built-in gain”, “net unrealized built-in loss”, “recognized built-in loss”, “recognition period”, and “recognition period taxable year”, have the same respective meanings as when used in section 382(h), except that the acquisition date shall be taken into account in lieu of the change date.",
    "Rules similar to the rules of subsection (a) shall also apply in the case of any excess credit (as defined in section 383(a)(2)) or net capital loss.",
    "If any preacquisition loss may not offset a recognized built-in gain by reason of this section, such gain shall not be taken into account in determining under section 172(b)(2) the amount of such loss which may be carried to other taxable years. A similar rule shall apply in the case of any excess credit or net capital loss limited by reason of subsection (d).",
    "In any case in which—",
    "a preacquisition loss for any taxable year is subject to limitation under subsection (a), and",
    "a net operating loss from such taxable year is not subject to such limitation,",
    "taxable income shall be treated as having been offset 1st by the loss subject to such limitation.",
    "The Secretary shall prescribe such regulations as may be necessary to carry out the purposes of this section, including regulations to ensure that the purposes of this section may not be circumvented through—",
    "the use of any provision of law or regulations (including subchapter K of this chapter), or",
    "contributions of property to a corporation."]
  -- CA:24481@RTC24481.199111782
  | .local24481 =>
    ["Section 383 of the Internal Revenue Code, relating to special limitations on certain excess credits, etc., is modified to apply to credits allowable under Chapter 3.5 (commencing with Section 23601), and the minimum tax credit allowable under Section 23453."]
  -- US:248
  | .organizationUS =>
    ["If a corporation elects the application of this subsection (in accordance with regulations prescribed by the Secretary) with respect to any organizational expenditures—",
    "the corporation shall be allowed a deduction for the taxable year in which the corporation begins business in an amount equal to the lesser of—",
    "the amount of organizational expenditures with respect to the taxpayer, or",
    "$5,000, reduced (but not below zero) by the amount by which such organizational expenditures exceed $50,000, and",
    "the remainder of such organizational expenditures shall be allowed as a deduction ratably over the 180-month period beginning with the month in which the corporation begins business.",
    "The term “organizational expenditures” means any expenditure which—",
    "is incident to the creation of the corporation;",
    "is chargeable to capital account; and",
    "is of a character which, if expended incident to the creation of a corporation having a limited life, would be amortizable over such life.",
    "The election provided by subsection (a) may be made for any taxable year but only if made not later than the time prescribed by law for filing the return for such taxable year (including extensions thereof). The period so elected shall be adhered to in computing the taxable income of the corporation for the taxable year for which the election is made and all subsequent taxable years."]
  -- US:249
  | .conversionUS =>
    ["No deduction shall be allowed to the issuing corporation for any premium paid or incurred upon the repurchase of a bond, debenture, note, or certificate or other evidence of indebtedness which is convertible into the stock of the issuing corporation, or a corporation in the same parent-subsidiary controlled group (within the meaning of section 1563(a)(1)) as the issuing corporation, to the extent the repurchase price exceeds an amount equal to the adjusted issue price plus a normal call premium on bonds or other evidences of indebtedness which are not convertible. The preceding sentence shall not apply to the extent that the corporation can demonstrate to the satisfaction of the Secretary that such excess is attributable to the cost of borrowing and is not attributable to the conversion feature.",
    "For purposes of subsection (a), the adjusted issue price is the issue price (as defined in sections 1273(b) and 1274) increased by any amount of discount deducted before repurchase, or decreased by any amount of premium included in gross income before repurchase by the issuing corporation."]
  -- CA:24407@RTC24407.200569166
  | .organizationCA =>
    ["(a) The organizational expenditures of a corporation may, at the election of the corporation (made in accordance with regulations prescribed by the Franchise Tax Board), be treated as deferred expenses. In computing net income, the deferred expenses remaining, if any, after the application of subdivision (b) shall be allowed as a deduction ratably over that period of not less than 180 months as may be selected by the corporation (beginning with the month in which the corporation begins business).",
    "(b) (1) The corporation shall be allowed a deduction for the deferred expenses under subdivision (a) in an amount equal to the lesser of either of the following:",
    "(A) The amount of organizational expenditures of the taxpayer that are treated as deferred expenses under subdivision (a).",
    "(B) Five thousand dollars ($5,000), reduced, but not below zero, by an amount equal to the excess of the amount of the taxpayer’s organizational expenditures treated as deferred expenses under subdivision (a) over fifty thousand dollars ($50,000).",
    "(2) The deduction under paragraph (1) shall be allowed in the taxable year in which the first month of the period specified in subdivision (a) occurs.",
    "(c) The amendments made to this section by the act adding this subdivision shall apply to amounts paid or incurred on or after January 1, 2005."]
  -- CA:24408@RTC24408.199760592
  | .definitionCA =>
    ["The term “organizational expenditures” means any expenditure that meets all of the following requirements:",
    "(a) Is incident to the creation of the corporation.",
    "(b) Is chargeable to capital account.",
    "(c) Is of a character which, if expended incident to the creation of a corporation having a limited life, would be amortizable over that life."]
  -- CA:24409@RTC24409.2000862156
  | .electionCA =>
    ["The election provided by Section 24407 may be made for any taxable year beginning after December 31, 1960, but only if made not later than the time prescribed by law for filing the return for that taxable year (including extensions thereof). The period so elected shall be adhered to in computing the income of the corporation for the taxable year for which the election is made and all subsequent taxable years. The election shall apply only with respect to the expenditures paid or incurred on or after June 23, 1961."]
  -- CA:24439@RTC24439.201535933
  | .conversionCA =>
    ["(a) No deduction shall be allowed to the issuing corporation for any premium paid or incurred upon the repurchase of a bond, debenture, note, or certificate or other evidence of indebtedness which is convertible into the stock of the issuing corporation, or a corporation in the same parent-subsidiary controlled group, within the meaning of Section 1563(a)(1) of the Internal Revenue Code, relating to parent-subsidiary controlled group, as the issuing corporation, to the extent the repurchase price exceeds an amount equal to the adjusted issue price plus a normal call premium on bonds or other evidences of indebtedness which are not convertible. The preceding sentence shall not apply to the extent that the corporation can demonstrate to the satisfaction of the Franchise Tax Board that such excess is attributable to the cost of borrowing and is not attributable to the conversion feature.",
    "(b) For purposes of subdivision (a), the adjusted issue price is the issue price, as defined in Sections 1273(b) and 1274 of the Internal Revenue Code, increased by any amount of discount deducted before repurchase, or, in the case of bonds or other evidences of indebtedness issued after February 28, 1913, decreased by any amount of premium included in gross income before repurchase by the issuing corporation.",
    "(c) The provisions of this section shall not apply to a convertible bond or other convertible evidence of indebtedness repurchased pursuant to a binding obligation incurred on or before April 22, 1969, to repurchase such bond or other evidence of indebtedness at a specified call premium, but no inference shall be drawn from the fact that this section does not apply to the repurchase of such convertible bond or other convertible evidence of indebtedness.",
    "(d) The amendments made to this section by the act adding this subdivision shall apply to repurchases on or after January 1, 2015."]
  -- US:318
  | .constructive =>
    ["For purposes of those provisions of this subchapter to which the rules contained in this section are expressly made applicable—",
    "An individual shall be considered as owning the stock owned, directly or indirectly, by or for—",
    "his spouse (other than a spouse who is legally separated from the individual under a decree of divorce or separate maintenance), and",
    "his children, grandchildren, and parents.",
    "For purposes of subparagraph (A)(ii), a legally adopted child of an individual shall be treated as a child of such individual by blood.",
    "Stock owned, directly or indirectly, by or for a partnership or estate shall be considered as owned proportionately by its partners or beneficiaries.",
    "Stock owned, directly or indirectly, by or for a trust (other than an employees’ trust described in section 401(a) which is exempt from tax under section 501(a)) shall be considered as owned by its beneficiaries in proportion to the actuarial interest of such beneficiaries in such trust.",
    "Stock owned, directly or indirectly, by or for any portion of a trust of which a person is considered the owner under subpart E of part I of subchapter J (relating to grantors and others treated as substantial owners) shall be considered as owned by such person.",
    "If 50 percent or more in value of the stock in a corporation is owned, directly or indirectly, by or for any person, such person shall be considered as owning the stock owned, directly or indirectly, by or for such corporation, in that proportion which the value of the stock which such person so owns bears to the value of all the stock in such corporation.",
    "Stock owned, directly or indirectly, by or for a partner or a beneficiary of an estate shall be considered as owned by the partnership or estate.",
    "Stock owned, directly or indirectly, by or for a beneficiary of a trust (other than an employees’ trust described in section 401(a) which is exempt from tax under section 501(a)) shall be considered as owned by the trust, unless such beneficiary’s interest in the trust is a remote contingent interest. For purposes of this clause, a contingent interest of a beneficiary in a trust shall be considered remote if, under the maximum exercise of discretion by the trustee in favor of such beneficiary, the value of such interest, computed actuarially, is 5 percent or less of the value of the trust property.",
    "Stock owned, directly or indirectly, by or for a person who is considered the owner of any portion of a trust under subpart E of part I of subchapter J (relating to grantors and others treated as substantial owners) shall be considered as owned by the trust.",
    "If 50 percent or more in value of the stock in a corporation is owned, directly or indirectly, by or for any person, such corporation shall be considered as owning the stock owned, directly or indirectly, by or for such person.",
    "If any person has an option to acquire stock, such stock shall be considered as owned by such person. For purposes of this paragraph, an option to acquire such an option, and each one of a series of such options, shall be considered as an option to acquire such stock.",
    "Except as provided in subparagraphs (B) and (C), stock constructively owned by a person by reason of the application of paragraph (1), (2), (3), or (4), shall, for purposes of applying paragraphs (1), (2), (3), and (4), be considered as actually owned by such person.",
    "Stock constructively owned by an individual by reason of the application of paragraph (1) shall not be considered as owned by him for purposes of again applying paragraph (1) in order to make another the constructive owner of such stock.",
    "Stock constructively owned by a partnership, estate, trust, or corporation by reason of the application of paragraph (3) shall not be considered as owned by it for purposes of applying paragraph (2) in order to make another the constructive owner of such stock.",
    "For purposes of this paragraph, if stock may be considered as owned by an individual under paragraph (1) or (4), it shall be considered as owned by him under paragraph (4).",
    "For purposes of this subsection—",
    "an S corporation shall be treated as a partnership, and",
    "any shareholder of the S corporation shall be treated as a partner of such partnership.",
    "The preceding sentence shall not apply for purposes of determining whether stock in the S corporation is constructively owned by any person.",
    "For provisions to which the rules contained in subsection (a) apply, see—",
    "section 302 (relating to redemption of stock);",
    "section 304 (relating to redemption by related corporations);",
    "section 306(b)(1)(A) (relating to disposition of section 306 stock);",
    "section 338(h)(3) (defining purchase);",
    "section 382( l )(3) (relating to special limitations on net operating loss carryovers);",
    "section 856(d) (relating to definition of rents from real property in the case of real estate investment trusts);",
    "section 958(b) (relating to constructive ownership rules with respect to controlled foreign corporations); and",
    "section 6038(e)(2) (relating to information with respect to certain foreign corporations)."]
end TaxLaw.CorporateEarningsLaw
