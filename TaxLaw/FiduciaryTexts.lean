import TaxLaw.IncorporatingAnEstateRule
namespace TaxLaw.FiduciaryLaw
open Lean
-- Compare complete normalized bodies. Only the listed questions have semantics here.
inductive Code where
  | taxable
  | trustee
  | interest
  | credit
  | estate
  | sTrust
  | calendar
  | simpleDNI
  | simpleIn
  | tierDNI
  | tierIn
  | definition
  | special
  | election
  | flow
  | revocable
  | revocableCA
  | funeralF
  | funeralS
  | recipient
  | exemption
  | charity
  | charitableCA
  | remainder
  | unrelated
  | delayed
  | thenAndNow
  | noAdditional
  | unused
  | oldest
  | partialTax
  | interestYear
  | attributed
  | parties
  | retained
  | powers
  | borrowed
  | recover
  | enjoy
  | holder
  | swap
  | foreignTrust
  | foreignTransfer
  | alaska
  | victim
  | stateDeduction
  | noAlaska
  | foreignCA
  | restrictions
  | prohibited
  | planTest
  | partyTest
  | restored
  | security
  | employer
  | exemptPlan
  | separateTax
  | pooled
  | declaration
  | applyJ
  | fundCA
  | former682
  | earlierCA
  deriving DecidableEq,Repr,ToJson,FromJson
def Code.words : Code → List String
  -- CA:17742@RTC17742.198348859
  | .taxable =>
    ["(a) Except as otherwise provided in this chapter, the income of an estate or trust is taxable to the estate or trust. The tax applies to the entire taxable income of an estate, if the decedent was a resident, regardless of the residence of the fiduciary or beneficiary, and to the entire taxable income of a trust, if the fiduciary or beneficiary (other than a beneficiary whose interest in such trust is contingent) is a resident, regardless of the residence of the settlor.",
     "(b) For purposes of this article the residence of a corporate fiduciary of a trust means the place where the corporation transacts the major portion of its administration of the trust."]
  -- CA:17743@RTC17743.198348859
  | .trustee =>
    ["Where the taxability of income under this chapter depends on the residence of the fiduciary and there are two or more fiduciaries for the trust, the income taxable under Section 17742 shall be apportioned according to the number of fiduciaries resident in this state pursuant to rules and regulations prescribed by the Franchise Tax Board."]
  -- CA:17744@RTC17744.198348859
  | .interest =>
    ["Where the taxability of income under this chapter depends on the residence of the beneficiary and there are two or more beneficiaries of the trust, the income taxable under Section 17742 shall be apportioned according to the number and interest of beneficiaries resident in this state pursuant to rules and regulations prescribed by the Franchise Tax Board."]
  -- CA:17733@RTC17733.200569137.5
  | .credit =>
    ["(a) An estate shall be allowed a credit of ten dollars ($10) against the tax imposed under Section 17041, less any amounts imposed under paragraph (1) of subdivision (d) or paragraph (1) of subdivision (e), or both, of Section 17560.",
     "(b) (1) Except as provided in paragraph (2), a trust shall be allowed a credit of one dollar ($1) against the tax imposed under Section 17041, less any amounts imposed under paragraph (1) of subdivision (d) or paragraph (1) of subdivision (e), or both, of Section 17560.",
     "(2) (A) A disability trust, as defined in Section 642(b)(2)(C) of the Internal Revenue Code, shall be allowed a credit in an amount equal to the personal exemption credit authorized for a single individual pursuant to subdivision (a) of Section 17054.",
     "(B) The credit authorized by subparagraph (A) shall be subject to the credit reduction provisions of Section 17054.1. For purposes of making the adjustments required by Section 17054.1, the adjusted gross income of the disability trust shall be computed in accordance with Section 67(e) of the Internal Revenue Code, relating to determination of adjusted gross income in case of estates and trusts.",
     "(C) This paragraph applies to taxable years beginning on or after January 1, 2004.",
     "(c) The credits allowed by this section shall be in lieu of the credits allowed under Section 17054 (relating to credit for personal exemption)."]
  -- US:641
  | .estate =>
    ["The tax imposed by section 1(e) shall apply to the taxable income of estates or of any kind of property held in trust, including—",
     "income accumulated in trust for the benefit of unborn or unascertained persons or persons with contingent interests, and income accumulated or held for future distribution under the terms of the will or trust;",
     "income which is to be distributed currently by the fiduciary to the beneficiaries, and income collected by a guardian of an infant which is to be held or distributed as the court may direct;",
     "income received by estates of deceased persons during the period of administration or settlement of the estate; and",
     "income which, in the discretion of the fiduciary, may be either distributed to the beneficiaries or accumulated.",
     "The taxable income of an estate or trust shall be computed in the same manner as in the case of an individual, except as otherwise provided in this part. The tax shall be computed on such taxable income and shall be paid by the fiduciary. For purposes of this subsection, a foreign trust or foreign estate shall be treated as a nonresident alien individual who is not present in the United States at any time.",
     "For purposes of this chapter—",
     "the portion of any electing small business trust which consists of stock in 1 or more S corporations shall be treated as a separate trust, and",
     "the amount of the tax imposed by this chapter on such separate trust shall be determined with the modifications of paragraph (2).",
     "For purposes of paragraph (1), the modifications of this paragraph are the following:",
     "Except as provided in section 1(h), the amount of the tax imposed by section 1(e) shall be determined by using the highest rate of tax set forth in section 1(e).",
     "The exemption amount under section 55(d) shall be zero.",
     "The only items of income, loss, deduction, or credit to be taken into account are the following:",
     "The items required to be taken into account under section 1366.",
     "Any gain or loss from the disposition of stock in an S corporation.",
     "To the extent provided in regulations, State or local income taxes or administrative expenses to the extent allocable to items described in clauses (i) and (ii).",
     "Any interest expense paid or accrued on indebtedness incurred to acquire stock in an S corporation.",
     "No deduction or credit shall be allowed for any amount not described in this paragraph, and no item described in this paragraph shall be apportioned to any beneficiary.",
     "No amount shall be allowed under paragraph (1) or (2) of section 1211(b).",
     "Section 642(c) shall not apply.",
     "For purposes of section 170(b)(1)(G), adjusted gross income shall be computed in the same manner as in the case of an individual, except that the deductions for costs which are paid or incurred in connection with the administration of the trust and which would not have been incurred if the property were not held in such trust shall be treated as allowable in arriving at adjusted gross income.",
     "For purposes of determining—",
     "the amount of the tax imposed by this chapter on the portion of any electing small business trust not treated as a separate trust under paragraph (1), and",
     "the distributable net income of the entire trust,",
     "the items referred to in paragraph (2)(C) shall be excluded. Except as provided in the preceding sentence, this subsection shall not affect the taxation of any distribution from the trust.",
     "If a portion of an electing small business trust ceases to be treated as a separate trust under paragraph (1), any carryover or excess deduction of the separate trust which is referred to in section 642(h) shall be taken into account by the entire trust.",
     "For purposes of this subsection, the term “electing small business trust” has the meaning given such term by section 1361(e)(1)."]
  -- CA:17731.5@RTC17731.5.20023526
  | .sTrust =>
    ["(a) Section 641(c)(2)(A) of the Internal Revenue Code is modified to read: “The amount of the tax imposed by subdivision (e) of Section 17041 shall be determined by using the highest rate of tax applicable to an individual under subdivision (a) of Section 17041.”",
     "(b) Section 641(c)(2)(B) of the Internal Revenue Code is modified to read: “The credit allowed under subdivision (b) of Section 17733 shall be zero.”"]
  -- US:644
  | .calendar =>
    ["For purposes of this subtitle, the taxable year of any trust shall be the calendar year.",
     "Subsection (a) shall not apply to a trust exempt from taxation under section 501(a) or to a trust described in section 4947(a)(1)."]
  -- US:651
  | .simpleDNI =>
    ["In the case of any trust the terms of which—",
     "provide that all of its income is required to be distributed currently, and",
     "do not provide that any amounts are to be paid, permanently set aside, or used for the purposes specified in section 642(c) (relating to deduction for charitable, etc., purposes),",
     "there shall be allowed as a deduction in computing the taxable income of the trust the amount of the income for the taxable year which is required to be distributed currently. This section shall not apply in any taxable year in which the trust distributes amounts other than amounts of income described in paragraph (1).",
     "If the amount of income required to be distributed currently exceeds the distributable net income of the trust for the taxable year, the deduction shall be limited to the amount of the distributable net income. For this purpose, the computation of distributable net income shall not include items of income which are not included in the gross income of the trust and the deductions allocable thereto."]
  -- US:652
  | .simpleIn =>
    ["Subject to subsection (b), the amount of income for the taxable year required to be distributed currently by a trust described in section 651 shall be included in the gross income of the beneficiaries to whom the income is required to be distributed, whether distributed or not. If such amount exceeds the distributable net income, there shall be included in the gross income of each beneficiary an amount which bears the same ratio to distributable net income as the amount of income required to be distributed to such beneficiary bears to the amount of income required to be distributed to all beneficiaries.",
     "The amounts specified in subsection (a) shall have the same character in the hands of the beneficiary as in the hands of the trust. For this purpose, the amounts shall be treated as consisting of the same proportion of each class of items entering into the computation of distributable net income of the trust as the total of each class bears to the total distributable net income of the trust, unless the terms of the trust specifically allocate different classes of income to different beneficiaries. In the application of the preceding sentence, the items of deduction entering into the computation of distributable net income shall be allocated among the items of distributable net income in accordance with regulations prescribed by the Secretary.",
     "If the taxable year of a beneficiary is different from that of the trust, the amount which the beneficiary is required to include in gross income in accordance with the provisions of this section shall be based upon the amount of income of the trust for any taxable year or years of the trust ending within or with his taxable year."]
  -- US:661
  | .tierDNI =>
    ["In any taxable year there shall be allowed as a deduction in computing the taxable income of an estate or trust (other than a trust to which subpart B applies), the sum of—",
     "any amount of income for such taxable year required to be distributed currently (including any amount required to be distributed which may be paid out of income or corpus to the extent such amount is paid out of income for such taxable year); and",
     "any other amounts properly paid or credited or required to be distributed for such taxable year;",
     "but such deduction shall not exceed the distributable net income of the estate or trust.",
     "The amount determined under subsection (a) shall be treated as consisting of the same proportion of each class of items entering into the computation of distributable net income of the estate or trust as the total of each class bears to the total distributable net income of the estate or trust in the absence of the allocation of different classes of income under the specific terms of the governing instrument. In the application of the preceding sentence, the items of deduction entering into the computation of distributable net income (including the deduction allowed under section 642(c)) shall be allocated among the items of distributable net income in accordance with regulations prescribed by the Secretary.",
     "No deduction shall be allowed under subsection (a) in respect of any portion of the amount allowed as a deduction under that subsection (without regard to this subsection) which is treated under subsection (b) as consisting of any item of distributable net income which is not included in the gross income of the estate or trust."]
  -- US:662
  | .tierIn =>
    ["Subject to subsection (b), there shall be included in the gross income of a beneficiary to whom an amount specified in section 661(a) is paid, credited, or required to be distributed (by an estate or trust described in section 661), the sum of the following amounts:",
     "The amount of income for the taxable year required to be distributed currently to such beneficiary, whether distributed or not. If the amount of income required to be distributed currently to all beneficiaries exceeds the distributable net income (computed without the deduction allowed by section 642(c), relating to deduction for charitable, etc., purposes) of the estate or trust, then, in lieu of the amount provided in the preceding sentence, there shall be included in the gross income of the beneficiary an amount which bears the same ratio to distributable net income (as so computed) as the amount of income required to be distributed currently to such beneficiary bears to the amount required to be distributed currently to all beneficiaries. For purposes of this section, the phrase “the amount of income for the taxable year required to be distributed currently” includes any amount required to be paid out of income or corpus to the extent such amount is paid out of income for such taxable year.",
     "All other amounts properly paid, credited, or required to be distributed to such beneficiary for the taxable year. If the sum of—",
     "the amount of income for the taxable year required to be distributed currently to all beneficiaries, and",
     "all other amounts properly paid, credited, or required to be distributed to all beneficiaries",
     "exceeds the distributable net income of the estate or trust, then, in lieu of the amount provided in the preceding sentence, there shall be included in the gross income of the beneficiary an amount which bears the same ratio to distributable net income (reduced by the amounts specified in (A)) as the other amounts properly paid, credited or required to be distributed to the beneficiary bear to the other amounts properly paid, credited, or required to be distributed to all beneficiaries.",
     "The amounts determined under subsection (a) shall have the same character in the hands of the beneficiary as in the hands of the estate or trust. For this purpose, the amounts shall be treated as consisting of the same proportion of each class of items entering into the computation of distributable net income as the total of each class bears to the total distributable net income of the estate or trust unless the terms of the governing instrument specifically allocate different classes of income to different beneficiaries. In the application of the preceding sentence, the items of deduction entering into the computation of distributable net income (including the deduction allowed under section 642(c)) shall be allocated among the items of distributable net income in accordance with regulations prescribed by the Secretary. In the application of this subsection to the amount determined under paragraph (1) of subsection (a), distributable net income shall be computed without regard to any portion of the deduction under section 642(c) which is not attributable to income of the taxable year.",
     "If the taxable year of a beneficiary is different from that of the estate or trust, the amount to be included in the gross income of the beneficiary shall be based on the distributable net income of the estate or trust and the amounts properly paid, credited, or required to be distributed to the beneficiary during any taxable year or years of the estate or trust ending within or with his taxable year."]
  -- US:643
  | .definition =>
    ["For purposes of this part, the term “distributable net income” means, with respect to any taxable year, the taxable income of the estate or trust computed with the following modifications—",
     "No deduction shall be taken under sections 651 and 661 (relating to additional deductions).",
     "No deduction shall be taken under section 642(b) (relating to deduction for personal exemptions).",
     "Gains from the sale or exchange of capital assets shall be excluded to the extent that such gains are allocated to corpus and are not (A) paid, credited, or required to be distributed to any beneficiary during the taxable year, or (B) paid, permanently set aside, or to be used for the purposes specified in section 642(c). Losses from the sale or exchange of capital assets shall be excluded, except to the extent such losses are taken into account in determining the amount of gains from the sale or exchange of capital assets which are paid, credited, or required to be distributed to any beneficiary during the taxable year. The exclusion under section 1202 shall not be taken into account.",
     "For purposes only of subpart B (relating to trusts which distribute current income only), there shall be excluded those items of gross income constituting extraordinary dividends or taxable stock dividends which the fiduciary, acting in good faith, does not pay or credit to any beneficiary by reason of his determination that such dividends are allocable to corpus under the terms of the governing instrument and applicable local law.",
     "There shall be included any tax-exempt interest to which section 103 applies, reduced by any amounts which would be deductible in respect of disbursements allocable to such interest but for the provisions of section 265 (relating to disallowance of certain deductions).",
     "In the case of a foreign trust—",
     "There shall be included the amounts of gross income from sources without the United States, reduced by any amounts which would be deductible in respect of disbursements allocable to such income but for the provisions of section 265(a)(1) (relating to disallowance of certain deductions).",
     "Gross income from sources within the United States shall be determined without regard to section 894 (relating to income exempt under treaty).",
     "Paragraph (3) shall not apply to a foreign trust. In the case of such a trust, there shall be included gains from the sale or exchange of capital assets, reduced by losses from such sales or exchanges to the extent such losses do not exceed gains from such sales or exchanges.",
     "The Secretary shall prescribe such regulations as may be necessary or appropriate to carry out the purposes of this part, including regulations to prevent avoidance of such purposes.",
     "If the estate or trust is allowed a deduction under section 642(c), the amount of the modifications specified in paragraphs (5) and (6) shall be reduced to the extent that the amount of income which is paid, permanently set aside, or to be used for the purposes specified in section 642(c) is deemed to consist of items specified in those paragraphs. For this purpose, such amount shall (in the absence of specific provisions in the governing instrument) be deemed to consist of the same proportion of each class of items of income of the estate or trust as the total of each class bears to the total of all classes.",
     "For purposes of this subpart and subparts B, C, and D, the term “income”, when not preceded by the words “taxable”, “distributable net”, “undistributed net”, or “gross”, means the amount of income of the estate or trust for the taxable year determined under the terms of the governing instrument and applicable local law. Items of gross income constituting extraordinary dividends or taxable stock dividends which the fiduciary, acting in good faith, determines to be allocable to corpus under the terms of the governing instrument and applicable local law shall not be considered income.",
     "For purposes of this part, the term “beneficiary” includes heir, legatee, devisee.",
     "Except to the extent otherwise provided in regulations, this subchapter shall be applied with respect to payments subject to withholding under section 3406—",
     "by allocating between the estate or trust and its beneficiaries any credit allowable under section 31(c) (on the basis of their respective shares of any such payment taken into account under this subchapter),",
     "by treating each beneficiary to whom such credit is allocated as if an amount equal to such credit has been paid to him by the estate or trust, and",
     "by allowing the estate or trust a deduction in an amount equal to the credit so allocated to beneficiaries.",
     "The basis of any property received by a beneficiary in a distribution from an estate or trust shall be—",
     "the adjusted basis of such property in the hands of the estate or trust immediately before the distribution, adjusted for",
     "any gain or loss recognized to the estate or trust on the distribution.",
     "In the case of any distribution of property (other than cash), the amount taken into account under sections 661(a)(2) and 662(a)(2) shall be the lesser of—",
     "the basis of such property in the hands of the beneficiary (as determined under paragraph (1)), or",
     "the fair market value of such prop­erty.",
     "In the case of any distribution of property (other than cash) to which an election under this paragraph applies—",
     "paragraph (2) shall not apply,",
     "gain or loss shall be recognized by the estate or trust in the same manner as if such property had been sold to the distributee at its fair market value, and",
     "the amount taken into account under sections 661(a)(2) and 662(a)(2) shall be the fair market value of such property.",
     "Any election under this paragraph shall apply to all distributions made by the estate or trust during a taxable year and shall be made on the return of such estate or trust for such taxable year.",
     "Any such election, once made, may be revoked only with the consent of the Secretary.",
     "This subsection shall not apply to any distribution described in section 663(a).",
     "For purposes of this subchapter, under regulations prescribed by the Secretary, 2 or more trusts shall be treated as 1 trust if—",
     "such trusts have substantially the same grantor or grantors and substantially the same primary beneficiary or beneficiaries, and",
     "a principal purpose of such trusts is the avoidance of the tax imposed by this chapter.",
     "For purposes of the preceding sentence, a husband and wife shall be treated as 1 person.",
     "In the case of a trust—",
     "the trustee may elect to treat any portion of a payment of estimated tax made by such trust for any taxable year of the trust as a payment made by a beneficiary of such trust,",
     "any amount so treated shall be treated as paid or credited to the beneficiary on the last day of such taxable year, and",
     "for purposes of subtitle F, the amount so treated—",
     "shall not be treated as a payment of estimated tax made by the trust, but",
     "shall be treated as a payment of estimated tax made by such beneficiary on January 15 following the taxable year.",
     "An election under paragraph (1) shall be made on or before the 65th day after the close of the taxable year of the trust and in such manner as the Secretary may prescribe.",
     "In the case of a taxable year reasonably expected to be the last taxable year of an estate—",
     "any reference in this subsection to a trust shall be treated as including a reference to an estate, and",
     "the fiduciary of the estate shall be treated as the trustee.",
     "For purposes of this part, any amount paid to a United States person which is derived directly or indirectly from a foreign trust of which the payor is not the grantor shall be deemed in the year of payment to have been directly paid by the foreign trust to such United States person.",
     "For purposes of subparts B, C, and D—",
     "Except as provided in regulations, if a foreign trust makes a loan of cash or marketable securities (or permits the use of any other trust property) directly or indirectly to or by—",
     "any grantor or beneficiary of such trust who is a United States person, or",
     "any United States person not described in subparagraph (A) who is related to such grantor or beneficiary,",
     "the amount of such loan (or the fair market value of the use of such property) shall be treated as a distribution by such trust to such grantor or beneficiary (as the case may be).",
     "For purposes of this subsection—",
     "The term “cash” includes foreign currencies and cash equivalents.",
     "A person is related to another person if the relationship between such persons would result in a disallowance of losses under section 267 or 707(b). In applying section 267 for purposes of the preceding sentence, section 267(c)(4) shall be applied as if the family of an individual includes the spouses of the members of the family.",
     "If any person described in paragraph (1)(B) is related to more than one person, the grantor or beneficiary to whom the treatment under this subsection applies shall be determined under regulations prescribed by the Secretary.",
     "The term “United States person” does not include any entity exempt from tax under this chapter.",
     "Any trust which is treated under this subsection as making a distribution shall be treated as not described in section 651.",
     "In the case of the use of any trust property other than a loan of cash or marketable securities, paragraph (1) shall not apply to the extent that the trust is paid the fair market value of such use within a reasonable period of time of such use.",
     "If any loan (or use of property) is taken into account under paragraph (1), any subsequent transaction between the trust and the original borrower regarding the principal of the loan (by way of complete or partial repayment, satisfaction, cancellation, discharge, or otherwise) or the return of such property shall be disregarded for purposes of this title."]
  -- US:663
  | .special =>
    ["There shall not be included as amounts falling within section 661(a) or 662(a)—",
     "Any amount which, under the terms of the governing instrument, is properly paid or credited as a gift or bequest of a specific sum of money or of specific property and which is paid or credited all at once or in not more than 3 installments. For this purpose an amount which can be paid or credited only from the income of the estate or trust shall not be considered as a gift or bequest of a specific sum of money.",
     "Any amount paid or permanently set aside or otherwise qualifying for the deduction provided in section 642(c) (computed without regard to sections 508(d), 681, and 4948(c)(4)).",
     "Any amount paid, credited, or distributed in the taxable year, if section 651 or section 661 applied to such amount for a preceding taxable year of an estate or trust because credited or required to be distributed in such preceding taxable year.",
     "If within the first 65 days of any taxable year of an estate or a trust, an amount is properly paid or credited, such amount shall be considered paid or credited on the last day of the preceding taxable year.",
     "Paragraph (1) shall apply with respect to any taxable year of an estate or a trust only if the executor of such estate or the fiduciary of such trust (as the case may be) elects, in such manner and at such time as the Secretary prescribes by regulations, to have paragraph (1) apply for such taxable year.",
     "For the sole purpose of determining the amount of distributable net income in the application of sections 661 and 662, in the case of a single trust having more than one beneficiary, substantially separate and independent shares of different beneficiaries in the trust shall be treated as separate trusts. Rules similar to the rules of the preceding provisions of this subsection shall apply to treat substantially separate and independent shares of different beneficiaries in an estate having more than 1 beneficiary as separate estates. The existence of such substantially separate and independent shares and the manner of treatment as separate trusts or estates, including the application of subpart D, shall be determined in accordance with regulations prescribed by the Secretary."]
  -- CA:17752@RTC17752.199832234
  | .election =>
    ["Section 663 of the Internal Revenue Code, relating to special rules applicable to Sections 661 and 662, is modified as follows:",
     "(a) Section 663(b) of the Internal Revenue Code, relating to distributions in the first 65 days of the taxable year, is modified as follows:",
     "(1) An election under Section 663(b) of the Internal Revenue Code for federal purposes shall be treated for purposes of this part as an election made by the executor of the estate or the fiduciary of the trust, as the case may be, under Section 663(b) of the Internal Revenue Code for state purposes and a separate election under paragraph (3) of subdivision (e) of Section 17024.5 shall not be allowed.",
     "(2) If the executor of the estate or the fiduciary of the trust, as the case may be, fails to make an election under Section 663(b) of the Internal Revenue Code for federal purposes with respect to an amount properly paid or credited within 65 days of the taxable year, that amount shall not be considered for purposes of this part as having been paid or credited on the last day of the preceding taxable year, an election under Section 663(b) of the Internal Revenue Code for state purposes with respect to that amount shall not be allowed, and a separate election under paragraph (3) of subdivision (e) of Section 17024.5 shall not be allowed with respect to that amount.",
     "(b) Section 663(c) of the Internal Revenue Code, relating to separate shares treated as separate estates or trusts, is modified as follows:",
     "(1) An election under Section 663(c) of the Internal Revenue Code for federal purposes shall be treated for purposes of this part as an election made by the executor of the estate or the fiduciary of the trust, as the case may be, under Section 663(c) of the Internal Revenue Code for state purposes and a separate election under paragraph (3) of subdivision (e) of Section 17024.5 shall not be allowed.",
     "(2) If the executor of the estate or the fiduciary of the trust, as the case may be, fails to make an election under Section 663(c) of the Internal Revenue Code for federal purposes with respect to separate shares treated as separate estates or trusts, an election under Section 663(c) of the Internal Revenue Code for state purposes shall not be allowed, and a separate election under paragraph (3) of subdivision (e) of Section 17024.5 shall not be allowed."]
  -- CA:17734@RTC17734.200192016
  | .flow =>
    ["For purposes of computing “taxable income of a nonresident or part-year resident” under paragraph (1) of subdivision (i) of Section 17041, in the case of a nonresident beneficiary, income and deduction derived through an estate or trust shall be included in that computation only to the extent that the income or deduction is derived by the estate or trust from sources within this state."]
  -- US:645
  | .revocable =>
    ["For purposes of this subtitle, if both the executor (if any) of an estate and the trustee of a qualified revocable trust elect the treatment provided in this section, such trust shall be treated and taxed as part of such estate (and not as a separate trust) for all taxable years of the estate ending after the date of the decedent’s death and before the applicable date.",
     "For purposes of subsection (a)—",
     "The term “qualified revocable trust” means any trust (or portion thereof) which was treated under section 676 as owned by the decedent of the estate referred to in subsection (a) by reason of a power in the grantor (determined without regard to section 672(e)).",
     "The term “applicable date” means—",
     "if no return of tax imposed by chapter 11 is required to be filed, the date which is 2 years after the date of the decedent’s death, and",
     "if such a return is required to be filed, the date which is 6 months after the date of the final determination of the liability for tax imposed by chapter 11.",
     "The election under subsection (a) shall be made not later than the time prescribed for filing the return of tax imposed by this chapter for the first taxable year of the estate (determined with regard to extensions) and, once made, shall be irrevocable."]
  -- CA:17751@RTC17751.20023527
  | .revocableCA =>
    ["Section 645 of the Internal Revenue Code, relating to certain revocable trusts treated as part of estate, is modified as follows:",
     "(a) An election under Section 645(a) of the Internal Revenue Code for federal purposes shall be treated for purposes of this part as an election made by the executor, if any, of the estate and the trustee of the qualified revocable trust under Section 645(a) of the Internal Revenue Code for state purposes and a separate election under paragraph (3) of subdivision (e) of Section 17024.5 shall not be allowed.",
     "(b) If the executor, if any, of the estate and the trustee of a qualified revocable trust fail to make an election under Section 645(a) of the Internal Revenue Code for federal purposes with respect to that qualified revocable trust, that trust shall be treated and taxed for purposes of this part as a separate trust, an election under Section 645(a) of the Internal Revenue Code for state purposes with respect to that trust shall not be allowed, and a separate election under paragraph (3) of subdivision (e) of Section 17024.5 shall not be allowed with respect to that trust."]
  -- US:685
  | .funeralF =>
    ["In the case of a qualified funeral trust—",
     "subparts B, C, D, and E shall not apply, and",
     "no deduction shall be allowed by section 642(b).",
     "For purposes of this subsection, the term “qualified funeral trust” means any trust (other than a foreign trust) if—",
     "the trust arises as a result of a contract with a person engaged in the trade or business of providing funeral or burial services or property necessary to provide such services,",
     "the sole purpose of the trust is to hold, invest, and reinvest funds in the trust and to use such funds solely to make payments for such services or property for the benefit of the beneficiaries of the trust,",
     "the only beneficiaries of such trust are individuals with respect to whom such services or property are to be provided at their death under contracts described in paragraph (1),",
     "the only contributions to the trust are contributions by or for the benefit of such beneficiaries,",
     "the trustee elects the application of this subsection, and",
     "the trust would (but for the election described in paragraph (5)) be treated as owned under subpart E by the purchasers of the contracts described in paragraph (1).",
     "A trust shall not fail to be treated as meeting the requirement of paragraph (6) by reason of the death of an individual but only during the 60-day period beginning on the date of such death.",
     "Section 1(e) shall be applied to each qualified funeral trust by treating each beneficiary’s interest in each such trust as a separate trust.",
     "No gain or loss shall be recognized to a purchaser of a contract described in subsection (b)(1) by reason of any payment from such trust to such purchaser by reason of cancellation of such contract. If any payment referred to in the preceding sentence consists of property other than money, the basis of such property in the hands of such purchaser shall be the same as the trust’s basis in such property immediately before the payment.",
     "The Secretary may prescribe rules for simplified reporting of all trusts having a single trustee and of trusts terminated during the year."]
  -- CA:17760.5@RTC17760.5.199832235
  | .funeralS =>
    ["Section 685 of the Internal Revenue Code, relating to treatment of funeral trusts, is modified as follows:",
     "(a) Section 685(a) of the Internal Revenue Code is modified to read: In the case of a qualified funeral trust—",
     "(1) Subparts B, C, D, and E of Subchapter J of Chapter 1 of Subtitle A of the Internal Revenue Code shall not apply.",
     "(2) No credit for personal exemption shall be allowed under Section 17054 or Section 17733.",
     "(b) Section 685(b) of the Internal Revenue Code is modified as follows:",
     "(1) An election under Section 685(b)(5) of the Internal Revenue Code for federal purposes shall be treated for purposes of this part as an election made by the trustee of the qualified funeral trust under Section 685(b)(5) of the Internal Revenue Code for state purposes and a separate election under paragraph (3) of subdivision (e) of Section 17024.5 shall not be allowed.",
     "(2) If the trustee of a qualified funeral trust fails to make an election under Section 685(b)(5) of the Internal Revenue Code for federal purposes with respect to a qualified funeral trust, that trust shall be treated for purposes of this part as owned under Subpart E of the Internal Revenue Code by the purchasers of the contracts described in Section 685(b)(1) of the Internal Revenue Code, an election under Section 685(b)(5) of the Internal Revenue Code for state purposes with respect to that trust shall not be allowed, and a separate election under paragraph (3) of subdivision (e) of Section 17024.5 shall not be allowed with respect to that trust.",
     "(c) Section 685(d) of the Internal Revenue Code is modified to read: Subdivision (e) of Section 17041 shall be applied to each qualified funeral trust by treating each beneficiary’s interest in each qualified funeral trust as a separate trust.",
     "(d) The Franchise Tax Board may, by forms and instructions, provide rules for simplified reporting of all trusts having a single trustee consistent with the rules prescribed by the Secretary of the Treasury under Section 685 of the Internal Revenue Code.",
     "(e) This section shall apply to taxable years ending after August 5, 1997.",
     "(f) The amendments made to this section by the act adding this subdivision shall apply to taxable years beginning on or after January 1, 1998."]
  -- CA:17737@RTC17737.202623626
  | .recipient =>
    ["(a) For purposes of computing the taxable income of the estate or trust and the taxable income of a spouse to whom Section 682(a) of the Internal Revenue Code, relating to income of an estate or trust in the case of divorce, etc., as it read on January 1, 2015, applies, that spouse shall be considered as the beneficiary for purposes of this chapter.",
     "(b) Subdivision (a) shall not apply for any divorce or separation instrument executed after December 31, 2025, or for any divorce or separation instrument executed on or before December 31, 2025, and modified after that date, if the modification expressly provides that the amendments made by this subdivision apply to such modification."]
  -- US:642
  | .exemption =>
    ["An estate or trust shall be allowed the credit against tax for taxes imposed by foreign countries and possessions of the United States, to the extent allowed by section 901, only in respect of so much of the taxes described in such section as is not properly allocable under such section to the beneficiaries.",
     "An estate shall be allowed a deduction of $600.",
     "Except as otherwise provided in this paragraph, a trust shall be allowed a deduction of $100.",
     "A trust which, under its governing instrument, is required to distribute all of its income currently shall be allowed a deduction of $300.",
     "A qualified disability trust shall be allowed a deduction equal to the exemption amount under section 151(d), determined—",
     "by treating such trust as an individual described in section 68(b)(1)(C), 1 1 See References in Text note below. and",
     "by applying section 67(e) (without the reference to section 642(b)) for purposes of determining the adjusted gross income of the trust.",
     "For purposes of clause (i), the term “qualified disability trust” means any trust if—",
     "such trust is a disability trust described in subsection (c)(2)(B)(iv) of section 1917 of the Social Security Act ( 42 U.S.C. 1396p ), and",
     "all of the beneficiaries of the trust as of the close of the taxable year are determined by the Commissioner of Social Security to have been disabled (within the meaning of section 1614(a)(3) of the Social Security Act, 42 U.S.C. 1382c(a)(3) ) for some portion of such year.",
     "A trust shall not fail to meet the requirements of subclause (II) merely because the corpus of the trust may revert to a person who is not so disabled after the trust ceases to have any beneficiary who is so disabled.",
     "In the case of any taxable year in which the exemption amount under section 151(d) is zero, clause (i) shall be applied by substituting “$4,150” for “the exemption amount under section 151(d)”.",
     "In the case of any taxable year beginning in a calendar year after 2018, the $4,150 2 2 So in original. amount in subparagraph (A) shall be increased in the same manner as provided in section 6334(d)(4)(C).",
     "The deductions allowed by this subsection shall be in lieu of the deductions allowed under section 151 (relating to deduction for personal exemption).",
     "In the case of an estate or trust (other than a trust meeting the specifications of subpart B), there shall be allowed as a deduction in computing its taxable income (in lieu of the deduction allowed by section 170(a), relating to deduction for charitable, etc., contributions and gifts) any amount of the gross income, without limitation, which pursuant to the terms of the governing instrument is, during the taxable year, paid for a purpose specified in section 170(c) (determined without regard to section 170(c)(2)(A)). If a charitable contribution is paid after the close of such taxable year and on or before the last day of the year following the close of such taxable year, then the trustee or administrator may elect to treat such contribution as paid during such taxable year. The election shall be made at such time and in such manner as the Secretary prescribes by regulations.",
     "In the case of an estate, and in the case of a trust (other than a trust meeting the specifications of subpart B) required by the terms of its governing instrument to set aside amounts which was—",
     "created on or before October 9, 1969 , if—",
     "an irrevocable remainder interest is transferred to or for the use of an organization described in section 170(c), or",
     "the grantor is at all times after October 9, 1969 , under a mental disability to change the terms of the trust; or",
     "established by a will executed on or before October 9, 1969 , if—",
     "the testator dies before October 9, 1972 , without having republished the will after October 9, 1969 , by codicil or otherwise,",
     "the testator at no time after October 9, 1969 , had the right to change the portions of the will which pertain to the trust, or",
     "the will is not republished by codicil or otherwise before October 9, 1972 , and the testator is on such date and at all times thereafter under a mental disability to republish the will by codicil or otherwise,",
     "there shall also be allowed as a deduction in computing its taxable income any amount of the gross income, without limitation, which pursuant to the terms of the governing instrument is, during the taxable year, permanently set aside for a purpose specified in section 170(c), or is to be used exclusively for religious, charitable, scientific, literary, or educational purposes, or for the prevention of cruelty to children or animals, or for the establishment, acquisition, maintenance, or operation of a public cemetery not operated for profit. In the case of a trust, the preceding sentence shall apply only to gross income earned with respect to amounts transferred to the trust before October 9, 1969 , or transferred under a will to which subparagraph (B) applies.",
     "In the case of a pooled income fund (as defined in paragraph (5)), there shall also be allowed as a deduction in computing its taxable income any amount of the gross income attributable to gain from the sale of a capital asset held for more than 1 year, without limitation, which pursuant to the terms of the governing instrument is, during the taxable year, permanently set aside for a purpose specified in section 170(c).",
     "To the extent that the amount otherwise allowable as a deduction under this subsection consists of gain described in section 1202(a), proper adjustment shall be made for any exclusion allowable to the estate or trust under section 1202. In the case of a trust, the deduction allowed by this subsection shall be subject to section 681 (relating to unrelated business income).",
     "For purposes of paragraph (3), a pooled income fund is a trust—",
     "to which each donor transfers property, contributing an irrevocable remainder interest in such property to or for the use of an organization described in section 170(b)(1)(A) (other than in clauses (vii) or (viii)), and retaining an income interest for the life of one or more beneficiaries (living at the time of such transfer),",
     "in which the property transferred by each donor is commingled with property transferred by other donors who have made or make similar transfers,",
     "which cannot have investments in securities which are exempt from the taxes imposed by this subtitle,",
     "which includes only amounts received from transfers which meet the requirements of this paragraph,",
     "which is maintained by the organization to which the remainder interest is contributed and of which no donor or beneficiary of an income interest is a trustee, and",
     "from which each beneficiary of an income interest receives income, for each year for which he is entitled to receive the income interest referred to in subparagraph (A), determined by the rate of return earned by the trust for such year.",
     "For purposes of determining the amount of any charitable contribution allowable by reason of a transfer of property to a pooled fund, the value of the income interest shall be determined on the basis of the highest rate of return earned by the fund for any of the 3 taxable years immediately preceding the taxable year of the fund in which the transfer is made. In the case of funds in existence less than 3 taxable years preceding the taxable year of the fund in which a transfer is made the rate of return shall be deemed to be 6 percent per annum, except that the Secretary may prescribe a different rate of return.",
     "In the case of a private foundation which is not exempt from taxation under section 501(a) for the taxable year, the provisions of this subsection shall not apply and the provisions of section 170 shall apply.",
     "The benefit of the deduction for net operating losses provided by section 172 shall be allowed to estates and trusts under regulations prescribed by the Secretary.",
     "An estate or trust shall be allowed the deduction for depreciation and depletion only to the extent not allowable to beneficiaries under sections 167(d) and 611(b).",
     "The benefit of the deductions for amortization provided by sections 169 and 197 shall be allowed to estates and trusts in the same manner as in the case of an individual. The allowable deduction shall be apportioned between the income beneficiaries and the fiduciary under regulations prescribed by the Secretary.",
     "Amounts allowable under section 2053 or 2054 as a deduction in computing the taxable estate of a decedent shall not be allowed as a deduction (or as an offset against the sales price of property in determining gain or loss) in computing the taxable income of the estate or of any other person, unless there is filed, within the time and in the manner and form prescribed by the Secretary, a statement that the amounts have not been allowed as deductions under section 2053 or 2054 and a waiver of the right to have such amounts allowed at any time as deductions under section 2053 or 2054. Rules similar to the rules of the preceding sentence shall apply to amounts which may be taken into account under section 2621(a)(2) or 2622(b). This subsection shall not apply with respect to deductions allowed under part II (relating to income in respect of decedents).",
     "If on the termination of an estate or trust, the estate or trust has—",
     "a net operating loss carryover under section 172 or a capital loss carryover under section 1212, or",
     "for the last taxable year of the estate or trust deductions (other than the deductions allowed under subsections (b) or (c)) in excess of gross income for such year,",
     "then such carryover or such excess shall be allowed as a deduction, in accordance with regulations prescribed by the Secretary, to the beneficiaries succeeding to the property of the estate or trust.",
     "In the case of a cemetery perpetual care fund which—",
     "was created pursuant to local law by a taxable cemetery corporation for the care and maintenance of cemetery property, and",
     "is treated for the taxable year as a trust for purposes of this subchapter,",
     "any amount distributed by such fund for the care and maintenance of gravesites which have been purchased from the cemetery corporation before the beginning of the taxable year of the trust and with respect to which there is an obligation to furnish care and maintenance shall be considered to be a distribution solely for purposes of sections 651 and 661, but only to the extent that the aggregate amount so distributed during the taxable year does not exceed $5 multiplied by the aggregate number of such gravesites."]
  -- US:681
  | .charity =>
    ["In computing the deduction allowable under section 642(c) to a trust, no amount otherwise allowable under section 642(c) as a deduction shall be allowed as a deduction with respect to income of the taxable year which is allocable to its unrelated business income for such year. For purposes of the preceding sentence, the term “unrelated business income” means an amount equal to the amount which, if such trust were exempt from tax under section 501(a) by reason of section 501(c)(3), would be computed as its unrelated business taxable income under section 512 (relating to income derived from certain business activities and from certain property acquired with borrowed funds).",
     "For disallowance of certain charitable, etc., deductions otherwise allowable under section 642(c), see sections 508(d) and 4948(c)(4)."]
  -- CA:17736@RTC17736.201892195
  | .charitableCA =>
    ["(a) Section 642(c)(2) of the Internal Revenue Code is modified for purposes of this part by substituting “December 31, 1970” for “October 9, 1969” throughout that paragraph.",
     "(b) In the case of a trust, the deduction allowed by Section 642(c) of the Internal Revenue Code is subject to Section 681 of the Internal Revenue Code, relating to limitation on charitable deduction."]
  -- CA:17755@RTC17755.20144784
  | .remainder =>
    ["For taxable years beginning on or after January 1, 2014, Section 664(c)(2) of the Internal Revenue Code, relating to excise tax, shall not apply and, in lieu thereof, the unrelated business taxable income, as defined in Section 23732, of every charitable remainder annuity trust or charitable remainder unitrust shall be subject to tax under Section 17651."]
  -- CA:17651@RTC17651.199998744
  | .unrelated =>
    ["(a) There is hereby imposed for each taxable year on the unrelated business taxable income (as defined in Section 23732) of every trust a tax computed as provided in subdivision (e) of Section 17041. In making that computation for purposes of this section, the term “taxable income” as used in subdivisions (a) and (e) of Section 17041 shall be read as “unrelated business taxable income” as defined in Section 23732.",
     "(b) The tax imposed by subdivision (a) shall apply in the case of any trust which is exempt, except as provided in this article, from taxation under this part by reason of Section 17631 and which, if it were not for such exemption, would be subject to Chapter 9 (commencing with Section 17731) relating to estates, trusts, beneficiaries, and decedents."]
  -- CA:17745@RTC17745.198348859
  | .delayed =>
    ["(a) If, for any reason, the taxes imposed on income of a trust which is taxable to the trust because the fiduciary or beneficiary is a resident of this state are not paid when due and remain unpaid when that income is distributable to the beneficiary, or in case the income is distributable to the beneficiary before the taxes are due, if the taxes are not paid when due, such income shall be taxable to the beneficiary when distributable to him except that in the case of a nonresident beneficiary such income shall be taxable only to the extent it is derived from sources within this state.",
     "(b) If no taxes have been paid on the current or accumulated income of the trust because the resident beneficiary’s interest in the trust was contingent such income shall be taxable to the beneficiary when distributed or distributable to him or her.",
     "(c) The tax on that income which is taxable to the beneficiary under subdivisions (a) or (b) is a tax on the receipt of that income distributed or on the constructive receipt of that distributable income. For purposes of this section income accumulated by a trust continues to be income even though the trust provides that the income (ordinary or capital) shall become a part of the corpus.",
     "(d) The tax attributable to the inclusion of that income in the gross income of that beneficiary for the year that income is distributed or distributable under subdivision (b) shall be the aggregate of the taxes which would have been attributable to that income had it been included in the gross income of that beneficiary ratably for the year of distribution and the five preceding taxable years, or for the period that the trust accumulated or acquired income for that contingent beneficiary, whichever period is the shorter.",
     "(e) In the event that a person is a resident beneficiary during the period of accumulation, and leaves this state within 12 months prior to the date of distribution of accumulated income and returns to the state within 12 months after distribution, it shall be presumed that the beneficiary continued to be a resident of this state throughout the time of distribution.",
     "(f) The Franchise Tax Board shall prescribe such regulations as it deems necessary for the application of this section."]
  -- CA:17745.1@RTC17745.1.198348859
  | .thenAndNow =>
    ["The amendments of Sections 17742 and 17745 made at the 1963 Regular Session of the Legislature shall be applicable only with respect to taxable years beginning after December 31, 1962. Whether or not the income of a trust which is or was accumulated or is or was accumulated and distributed or accumulated and distributable is taxable by California for the years prior to 1963 shall be determined as if Sections 17742 and 17745 had not been amended at the 1963 Regular Session of the Legislature and without inferences drawn from the fact that such amendments were not made applicable with respect to taxable years beginning before January 1, 1963."]
  -- CA:17779@RTC17779.198348859
  | .noAdditional =>
    ["Sections 665 to 668, inclusive, of the Internal Revenue Code shall not apply to distributions described in subdivision (b) of Section 17745."]
  -- US:665
  | .unused =>
    ["For purposes of this subpart, the term “undistributed net income” for any taxable year means the amount by which distributable net income of the trust for such taxable year exceeds the sum of—",
     "the amounts for such taxable year specified in paragraphs (1) and (2) of section 661(a), and",
     "the amount of taxes imposed on the trust attributable to such distributable net income.",
     "For purposes of this subpart, except as provided in subsection (c), the term “accumulation distribution” means, for any taxable year of the trust, the amount by which—",
     "the amounts specified in paragraph (2) of section 661(a) for such taxable year, exceed",
     "distributable net income for such year reduced (but not below zero) by the amounts specified in paragraph (1) of section 661(a).",
     "For purposes of section 667 (other than subsection (c) thereof, relating to multiple trusts), the amounts specified in paragraph (2) of section 661(a) shall not include amounts properly paid, credited, or required to be distributed to a beneficiary from a trust (other than a foreign trust) as income accumulated before the birth of such beneficiary or before such beneficiary attains the age of 21. If the amounts properly paid, credited, or required to be distributed by the trust for the taxable year do not exceed the income of the trust for such year, there shall be no accumulation distribution for such year.",
     "For purposes of this subpart—",
     "In the case of a qualified trust, any distribution in any taxable year beginning after the date of the enactment of this subsection shall be computed without regard to any undistributed net income.",
     "For purposes of this subsection, the term “qualified trust” means any trust other than—",
     "a foreign trust (or, except as provided in regulations, a domestic trust which at any time was a foreign trust), or",
     "a trust created before March 1, 1984 , unless it is established that the trust would not be aggregated with other trusts under section 643(f) if such section applied to such trust.",
     "For purposes of this subpart—",
     "The term “taxes imposed on the trust” means the amount of the taxes which are imposed for any taxable year of the trust under this chapter (without regard to this subpart or part IV of subchapter A) and which, under regulations prescribed by the Secretary, are properly allocable to the undistributed portions of distributable net income and gains in excess of losses from sales or exchanges of capital assets. The amount determined in the preceding sentence shall be reduced by any amount of such taxes deemed distributed under section 666(b) and (c) to any beneficiary.",
     "In the case of any foreign trust, the term “taxes imposed on the trust” includes the amount, reduced as provided in the last sentence of paragraph (1), of any income, war profits, and excess profits taxes imposed by any foreign country or possession of the United States on such foreign trust which, as determined under paragraph (1), are so properly allocable. Under rules or regulations prescribed by the Secretary, in the case of any foreign trust of which the settlor or another person would be treated as owner of any portion of the trust under subpart E but for section 672(f), the term “taxes imposed on the trust” includes the allocable amount of any income, war profits, and excess profits taxes imposed by any foreign country or possession of the United States on the settlor or such other person in respect of trust income.",
     "For purposes of this subpart—",
     "In the case of a foreign trust created by a United States person, the term “preceding taxable year” does not include any taxable year of the trust to which this part does not apply.",
     "In the case of a preceding taxable year with respect to which a trust qualified, without regard to this subpart, under the provisions of subpart B, for purposes of the application of this subpart to such trust for such taxable year, such trust shall, in accordance with regulations prescribed by the Secretary, be treated as a trust to which subpart C applies."]
  -- US:666
  | .oldest =>
    ["In the case of a trust which is subject to subpart C, the amount of the accumulation distribution of such trust for a taxable year shall be deemed to be an amount within the meaning of paragraph (2) of section 661(a) distributed on the last day of each of the preceding taxable years, commencing with the earliest of such years, to the extent that such amount exceeds the total of any undistributed net income for all earlier preceding taxable years. The amount deemed to be distributed in any such preceding taxable year under the preceding sentence shall not exceed the undistributed net income for such preceding taxable year. For purposes of this subsection, undistributed net income for each of such preceding taxable years shall be computed without regard to such accumulation distribution and without regard to any accumulation distribution determined for any succeeding taxable year.",
     "If any portion of an accumulation distribution for any taxable year is deemed under subsection (a) to be an amount within the meaning of paragraph (2) of section 661(a) distributed on the last day of any preceding taxable year, and such portion of such distribution is not less than the undistributed net income for such preceding taxable year, the trust shall be deemed to have distributed on the last day of such preceding taxable year an additional amount within the meaning of paragraph (2) of section 661(a). Such additional amount shall be equal to the taxes (other than the tax imposed by section 55) imposed on the trust for such preceding taxable year attributable to the undistributed net income. For purposes of this subsection, the undistributed net income and the taxes imposed on the trust for such preceding taxable year attributable to such undistributed net income shall be computed without regard to such accumulation distribution and without regard to any accumulation distribution determined for any succeeding taxable year.",
     "If any portion of an accumulation distribution for any taxable year is deemed under subsection (a) to be an amount within the meaning of paragraph (2) of section 661(a) distributed on the last day of any preceding taxable year and such portion of the accumulation distribution is less than the undistributed net income for such preceding taxable year, the trust shall be deemed to have distributed on the last day of such preceding taxable year an additional amount within the meaning of paragraph (2) of section 661(a). Such additional amount shall be equal to the taxes (other than the tax imposed by section 55) imposed on the trust for such taxable year attributable to the undistributed net income multiplied by the ratio of the portion of the accumulation distribution to the undistributed net income of the trust for such year. For purposes of this subsection, the undistributed net income and the taxes imposed on the trust for such preceding taxable year attributable to such undistributed net income shall be computed without regard to the accumulation distribution and without regard to any accumulation distribution determined for any succeeding taxable year.",
     "If adequate records are not available to determine the proper application of this subpart to an amount distributed by a trust, such amount shall be deemed to be an accumulation distribution consisting of undistributed net income earned during the earliest preceding taxable year of the trust in which it can be established that the trust was in existence.",
     "No refund or credit shall be allowed to a trust or a beneficiary of such trust for any preceding taxable year by reason of a distribution deemed to have been made by such trust in such year under this section."]
  -- US:667
  | .partialTax =>
    ["The total of the amounts which are treated under section 666 as having been distributed by a trust in a preceding taxable year shall be included in the income of a beneficiary of the trust when paid, credited, or required to be distributed to the extent that such total would have been included in the income of such beneficiary under section 662(a)(2) (and, with respect to any tax-exempt interest to which section 103 applies, under section 662(b)) if such total had been paid to such beneficiary on the last day of such preceding taxable year. The tax imposed by this subtitle on a beneficiary for a taxable year in which any such amount is included in his income shall be determined only as provided in this section and shall consist of the sum of—",
     "a partial tax computed on the taxable income reduced by an amount equal to the total of such amounts, at the rate and in the manner as if this section had not been enacted,",
     "a partial tax determined as provided in subsection (b) of this section, and",
     "in the case of a foreign trust, the interest charge determined as provided in section 668.",
     "The partial tax imposed by subsection (a)(2) shall be determined.",
     "by determining the number of preceding taxable years of the trust on the last day of which an amount is deemed under section 666(a) to have been distributed,",
     "by taking from the 5 taxable years immediately preceding the year of the accumulation distribution the 1 taxable year for which the beneficiary’s taxable income was the highest and the 1 taxable year for which his taxable income was the lowest,",
     "by adding to the beneficiary’s taxable income for each of the 3 taxable years remaining after the application of subparagraph (B) an amount determined by dividing the amount deemed distributed under section 666 and required to be included in income under subsection (a) by the number of preceding taxable years determined under subparagraph (A), and",
     "by determining the average increase in tax for the 3 taxable years referred to in subparagraph (C) resulting from the application of such subparagraph.",
     "The partial tax imposed by subsection (a)(2) shall be the excess (if any) of the average increase in tax determined under subparagraph (D), multiplied by the number of preceding taxable years determined under subparagraph (A), over the amount of taxes (other than the amount of taxes described in section 665(d)(2)) deemed distributed to the beneficiary under sections 666(b) and (c).",
     "For purposes of paragraph (1), the taxable income of the beneficiary for any taxable year shall be deemed to be not less than zero.",
     "For purposes of paragraph (1), if the amount of the undistributed net income deemed distributed in any preceding taxable year of the trust is less than 25 percent of the amount of the accumulation distribution divided by the number of preceding taxable years to which the accumulation distribution is allocated under section 666(a), the number of preceding taxable years of the trust with respect to which an amount is deemed distributed to a beneficiary under section 666(a) shall be determined without regard to such year.",
     "In computing the partial tax under paragraph (1) for any beneficiary, the income of such beneficiary for each of his prior taxable years shall include amounts previously deemed distributed to such beneficiary in such year under section 666 as a result of prior accumulation distributions (whether from the same or another trust).",
     "In the case of accumulation distributions made from more than one trust which are includible in the income of a beneficiary in the same taxable year, the distributions shall be deemed to have been made consecutively in whichever order the beneficiary shall determine.",
     "The partial tax shall be reduced by an amount which is equal to the pre-death portion of the partial tax multiplied by a fraction—",
     "the numerator of which is that portion of the tax imposed by chapter 11 or 13, as the case may be, which is attributable (on a proportionate basis) to amounts included in the accumulation distribution, and",
     "the denominator of which is the amount of the accumulation distribution which is subject to the tax imposed by chapter 11 or 13, as the case may be.",
     "For purposes of this paragraph, the term “partial tax” means the partial tax imposed by subsection (a)(2) determined under this subsection without regard to this paragraph.",
     "For purposes of this paragraph, the pre-death portion of the partial tax shall be an amount which bears the same ratio to the partial tax as the portion of the accumulation distribution which is attributable to the period before the date of the death of the decedent or the date of the generation-skipping transfer bears to the total accumulation distribution.",
     "If, in the same prior taxable year of the beneficiary in which any part of the accumulation distribution from a trust (hereinafter in this paragraph referred to as “third trust”) is deemed under section 666(a) to have been distributed to such beneficiary, some part of prior distributions by each of 2 or more other trusts is deemed under section 666(a) to have been distributed to such beneficiary, then subsections (b) and (c) of section 666 shall not apply with respect to such part of the accumulation distribution from such third trust.",
     "For purposes of paragraph (1), an accumulation distribution from a trust to a beneficiary shall be taken into account only if such distribution, when added to any prior accumulation distributions from such trust which are deemed under section 666(a) to have been distributed to such beneficiary for the same prior taxable year of the beneficiary, equals or exceeds $1,000.",
     "In determining the increase in tax under subsection (b)(1)(D) for any computation year, the taxes described in section 665(d)(2) which are deemed distributed under section 666(b) or (c) and added under subsection (b)(1)(C) to the taxable income of the beneficiary for any computation year shall, except as provided in subparagraphs (B) and (C), be treated as a credit against the increase in tax for such computation year under subsection (b)(1)(D).",
     "If the beneficiary did not choose the benefits of subpart A of part III of subchapter N with respect to the computation year, the beneficiary may in lieu of treating the amounts described in subparagraph (A) (without regard to subparagraph (C)) as a credit may treat such amounts as a deduction in computing the beneficiary’s taxable income under subsection (b)(1)(C) for the computation year.",
     "For purposes of determining under subparagraph (A) the amount treated as a credit for any computation year, the limitations under subpart A of part III of subchapter N shall be applied separately with respect to amounts added under subsection (b)(1)(C) to the taxable income of the beneficiary for such computation year. For purposes of computing the increase in tax under subsection (b)(1)(D) for any computation year for which the beneficiary did not choose the benefits of subpart A of part III of subchapter N, the beneficiary shall be treated as having chosen such benefits for such computation year.",
     "The items of income, deduction, and credit of the Trust shall retain their character (subject to the application of section 904(f)(5)) to the extent necessary to apply this paragraph.",
     "For purposes of this paragraph, the term “computation year” means any of the three taxable years remaining after application of subsection (b)(1)(B).",
     "In the case of a distribution from a trust to a nonresident alien individual or to a foreign corporation, the first sentence of subsection (a) shall be applied as if the reference to the determination of character under section 662(b) applied to all amounts instead of just to tax-exempt interest."]
  -- US:668
  | .interestYear =>
    ["For purposes of the tax determined under section 667(a)—",
     "The interest charge determined under this section with respect to any distribution is the amount of interest which would be determined on the partial tax computed under section 667(b) for the period described in paragraph (2) using the rates and the method under section 6621 applicable to underpayments of tax.",
     "For purposes of paragraph (1), the period described in this paragraph is the period which begins on the date which is the applicable number of years before the date of the distribution and which ends on the date of the distribution.",
     "For purposes of paragraph (2)—",
     "The applicable number of years with respect to a distribution is the number determined by dividing—",
     "the sum of the products described in subparagraph (B) with respect to each undistributed income year, by",
     "the aggregate undistributed net income.",
     "The quotient determined under the preceding sentence shall be rounded under procedures prescribed by the Secretary.",
     "For purposes of subparagraph (A), the product described in this subparagraph with respect to any undistributed income year is the product of—",
     "the undistributed net income for such year, and",
     "the sum of the number of taxable years between such year and the taxable year of the distribution (counting in each case the undistributed income year but not counting the taxable year of the distribution).",
     "For purposes of this subsection, the term “undistributed income year” means any prior taxable year of the trust for which there is undistributed net income, other than a taxable year during all of which the beneficiary receiving the distribution was not a citizen or resident of the United States.",
     "Notwithstanding section 666, for purposes of this subsection, an accumulation distribution from the trust shall be treated as reducing proportionately the undistributed net income for undistributed income years.",
     "Interest for the portion of the period described in paragraph (2) which occurs before January 1, 1996 , shall be determined—",
     "by using an interest rate of 6 percent, and",
     "without compounding until January 1, 1996 .",
     "The total amount of the interest charge shall not, when added to the total partial tax computed under section 667(b), exceed the amount of the accumulation distribution (other than the amount of tax deemed distributed by section 666(b) or (c)) in respect of which such partial tax was determined.",
     "The interest charge determined under this section shall not be allowed as a deduction for purposes of any tax imposed by this title."]
  -- US:671
  | .attributed =>
    ["Where it is specified in this subpart that the grantor or another person shall be treated as the owner of any portion of a trust, there shall then be included in computing the taxable income and credits of the grantor or the other person those items of income, deductions, and credits against tax of the trust which are attributable to that portion of the trust to the extent that such items would be taken into account under this chapter in computing taxable income or credits against the tax of an individual. Any remaining portion of the trust shall be subject to subparts A through D. No items of a trust shall be included in computing the taxable income and credits of the grantor or of any other person solely on the grounds of his dominion and control over the trust under section 61 (relating to definition of gross income) or any other provision of this title, except as specified in this subpart."]
  -- US:672
  | .parties =>
    ["For purposes of this subpart, the term “adverse party” means any person having a substantial beneficial interest in the trust which would be adversely affected by the exercise or nonexercise of the power which he possesses respecting the trust. A person having a general power of appointment over the trust property shall be deemed to have a beneficial interest in the trust.",
     "For purposes of this subpart, the term “nonadverse party” means any person who is not an adverse party.",
     "For purposes of this subpart, the term “related or subordinate party” means any nonadverse party who is—",
     "the grantor’s spouse if living with the grantor;",
     "any one of the following: The grantor’s father, mother, issue, brother or sister; an employee of the grantor; a corporation or any employee of a corporation in which the stock holdings of the grantor and the trust are significant from the viewpoint of voting control; a subordinate employee of a corporation in which the grantor is an executive.",
     "For purposes of subsection (f) and sections 674 and 675, a related or subordinate party shall be presumed to be subservient to the grantor in respect of the exercise or nonexercise of the powers conferred on him unless such party is shown not to be subservient by a preponderance of the evidence.",
     "A person shall be considered to have a power described in this subpart even though the exercise of the power is subject to a precedent giving of notice or takes effect only on the expiration of a certain period after the exercise of the power.",
     "For purposes of this subpart, a grantor shall be treated as holding any power or interest held by—",
     "any individual who was the spouse of the grantor at the time of the creation of such power or interest, or",
     "any individual who became the spouse of the grantor after the creation of such power or interest, but only with respect to periods after such individual became the spouse of the grantor.",
     "For purposes of paragraph (1)(A), an individual legally separated from his spouse under a decree of divorce or of separate maintenance shall not be considered as married.",
     "Notwithstanding any other provision of this subpart, this subpart shall apply only to the extent such application results in an amount (if any) being currently taken into account (directly or through 1 or more entities) under this chapter in computing the income of a citizen or resident of the United States or a domestic corporation.",
     "Paragraph (1) shall not apply to any portion of a trust if—",
     "the power to revest absolutely in the grantor title to the trust property to which such portion is attributable is exercisable solely by the grantor without the approval or consent of any other person or with the consent of a related or subordinate party who is subservient to the grantor, or",
     "the only amounts distributable from such portion (whether income or corpus) during the lifetime of the grantor are amounts distributable to the grantor or the spouse of the grantor.",
     "Except as provided in regulations, paragraph (1) shall not apply to any portion of a trust distributions from which are taxable as compensation for services rendered.",
     "Except as otherwise provided in regulations prescribed by the Secretary—",
     "a controlled foreign corporation (as defined in section 957) shall be treated as a domestic corporation for purposes of paragraph (1), and",
     "paragraph (1) shall not apply for purposes of applying section 1297.",
     "In the case of any transfer directly or indirectly from a partnership or foreign corporation which the transferee treats as a gift or bequest, the Secretary may recharacterize such transfer in such circumstances as the Secretary determines to be appropriate to prevent the avoidance of the purposes of this subsection.",
     "If—",
     "but for this subsection, a foreign person would be treated as the owner of any portion of a trust, and",
     "such trust has a beneficiary who is a United States person,",
     "such beneficiary shall be treated as the grantor of such portion to the extent such beneficiary has made (directly or indirectly) transfers of property (other than in a sale for full and adequate consideration) to such foreign person. For purposes of the preceding sentence, any gift shall not be taken into account to the extent such gift would be excluded from taxable gifts under section 2503(b).",
     "The Secretary shall prescribe such regulations as may be necessary or appropriate to carry out the purposes of this subsection, including regulations providing that paragraph (1) shall not apply in appropriate cases."]
  -- US:673
  | .retained =>
    ["The grantor shall be treated as the owner of any portion of a trust in which he has a reversionary interest in either the corpus or the income therefrom, if, as of the inception of that portion of the trust, the value of such interest exceeds 5 percent of the value of such portion.",
     "In the case of any beneficiary who—",
     "is a lineal descendant of the grantor, and",
     "holds all of the present interests in any portion of a trust,",
     "the grantor shall not be treated under subsection (a) as the owner of such portion solely by reason of a reversionary interest in such portion which takes effect upon the death of such beneficiary before such beneficiary attains age 21.",
     "For purposes of subsection (a), the value of the grantor’s reversionary interest shall be determined by assuming the maximum exercise of discretion in favor of the grantor.",
     "Any postponement of the date specified for the reacquisition of possession or enjoyment of the reversionary interest shall be treated as a new transfer in trust commencing with the date on which the postponement is effective and terminating with the date prescribed by the postponement. However, income for any period shall not be included in the income of the grantor by reason of the preceding sentence if such income would not be so includible in the absence of such postponement."]
  -- US:674
  | .powers =>
    ["The grantor shall be treated as the owner of any portion of a trust in respect of which the beneficial enjoyment of the corpus or the income therefrom is subject to a power of disposition, exercisable by the grantor or a nonadverse party, or both, without the approval or consent of any adverse party.",
     "Subsection (a) shall not apply to the following powers regardless of by whom held:",
     "A power described in section 677(b) to the extent that the grantor would not be subject to tax under that section.",
     "A power, the exercise of which can only affect the beneficial enjoyment of the income for a period commencing after the occurrence of an event such that a grantor would not be treated as the owner under section 673 if the power were a reversionary interest; but the grantor may be treated as the owner after the occurrence of the event unless the power is relinquished.",
     "A power exercisable only by will, other than a power in the grantor to appoint by will the income of the trust where the income is accumulated for such disposition by the grantor or may be so accumulated in the discretion of the grantor or a nonadverse party, or both, without the approval or consent of any adverse party.",
     "A power to determine the beneficial enjoyment of the corpus or the income therefrom if the corpus or income is irrevocably payable for a purpose specified in section 170(c) (relating to definition of charitable contributions) or to an employee stock ownership plan (as defined in section 4975(e)(7)) in a qualified gratuitous transfer (as defined in section 664(g)(1)).",
     "A power to distribute corpus either—",
     "to or for a beneficiary or beneficiaries or to or for a class of beneficiaries (whether or not income beneficiaries) provided that the power is limited by a reasonably definite standard which is set forth in the trust instrument; or",
     "to or for any current income beneficiary, provided that the distribution of corpus must be chargeable against the proportionate share of corpus held in trust for the payment of income to the beneficiary as if the corpus constituted a separate trust.",
     "A power does not fall within the powers described in this paragraph if any person has a power to add to the beneficiary or beneficiaries or to a class of beneficiaries designated to receive the income or corpus, except where such action is to provide for after-born or after-adopted children.",
     "A power to distribute or apply income to or for any current income beneficiary or to accumulate the income for him, provided that any accumulated income must ultimately be payable—",
     "to the beneficiary from whom distribution or application is withheld, to his estate, or to his appointees (or persons named as alternate takers in default of appointment) provided that such beneficiary possesses a power of appointment which does not exclude from the class of possible appointees any person other than the beneficiary, his estate, his creditors, or the creditors of his estate, or",
     "on termination of the trust, or in conjunction with a distribution of corpus which is augmented by such accumulated income, to the current income beneficiaries in shares which have been irrevocably specified in the trust instrument.",
     "Accumulated income shall be considered so payable although it is provided that if any beneficiary does not survive a date of distribution which could reasonably have been expected to occur within the beneficiary’s lifetime, the share of the deceased beneficiary is to be paid to his appointees or to one or more designated alternate takers (other than the grantor or the grantor’s estate) whose shares have been irrevocably specified. A power does not fall within the powers described in this paragraph if any person has a power to add to the beneficiary or beneficiaries or to a class of beneficiaries designated to receive the income or corpus except where such action is to provide for after-born or after-adopted children.",
     "A power exercisable only during—",
     "the existence of a legal disability of any current income beneficiary, or",
     "the period during which any income beneficiary shall be under the age of 21 years,",
     "to distribute or apply income to or for such beneficiary or to accumulate and add the income to corpus. A power does not fall within the powers described in this paragraph if any person has a power to add to the beneficiary or beneficiaries or to a class of beneficiaries designated to receive the income or corpus, except where such action is to provide for after-born or after-adopted children.",
     "A power to allocate receipts and disbursements as between corpus and income, even though expressed in broad language.",
     "Subsection (a) shall not apply to a power solely exercisable (without the approval or consent of any other person) by a trustee or trustees, none of whom is the grantor, and no more than half of whom are related or subordinate parties who are subservient to the wishes of the grantor—",
     "to distribute, apportion, or accumulate income to or for a beneficiary or beneficiaries, or to, for, or within a class of beneficiaries; or",
     "to pay out corpus to or for a beneficiary or beneficiaries or to or for a class of beneficiaries (whether or not income beneficiaries).",
     "A power does not fall within the powers described in this subsection if any person has a power to add to the beneficiary or beneficiaries or to a class of beneficiaries designated to receive the income or corpus, except where such action is to provide for after-born or after-adopted children. For periods during which an individual is the spouse of the grantor (within the meaning of section 672(e)(2)), any reference in this subsection to the grantor shall be treated as including a reference to such individual.",
     "Subsection (a) shall not apply to a power solely exercisable (without the approval or consent of any other person) by a trustee or trustees, none of whom is the grantor or spouse living with the grantor, to distribute, apportion, or accumulate income to or for a beneficiary or beneficiaries, or to, for, or within a class of beneficiaries, whether or not the conditions of paragraph (6) or (7) of subsection (b) are satisfied, if such power is limited by a reasonably definite external standard which is set forth in the trust instrument. A power does not fall within the powers described in this subsection if any person has a power to add to the beneficiary or beneficiaries or to a class of beneficiaries designated to receive the income or corpus except where such action is to provide for after-born or after-adopted children."]
  -- US:675
  | .borrowed =>
    ["The grantor shall be treated as the owner of any portion of a trust in respect of which—",
     "A power exercisable by the grantor or a nonadverse party, or both, without the approval or consent of any adverse party enables the grantor or any person to purchase, exchange, or otherwise deal with or dispose of the corpus or the income therefrom for less than an adequate consideration in money or money’s worth.",
     "A power exercisable by the grantor or a nonadverse party, or both, enables the grantor to borrow the corpus or income, directly or indirectly, without adequate interest or without adequate security except where a trustee (other than the grantor) is authorized under a general lending power to make loans to any person without regard to interest or security.",
     "The grantor has directly or indirectly borrowed the corpus or income and has not completely repaid the loan, including any interest, before the beginning of the taxable year. The preceding sentence shall not apply to a loan which provides for adequate interest and adequate security, if such loan is made by a trustee other than the grantor and other than a related or subordinate trustee subservient to the grantor. For periods during which an individual is the spouse of the grantor (within the meaning of section 672(e)(2)), any reference in this paragraph to the grantor shall be treated as including a reference to such individual.",
     "A power of administration is exercisable in a nonfiduciary capacity by any person without the approval or consent of any person in a fiduciary capacity. For purposes of this paragraph, the term “power of administration” means any one or more of the following powers: (A) a power to vote or direct the voting of stock or other securities of a corporation in which the holdings of the grantor and the trust are significant from the viewpoint of voting control; (B) a power to control the investment of the trust funds either by directing investments or reinvestments, or by vetoing proposed investments or reinvestments, to the extent that the trust funds consist of stocks or securities of corporations in which the holdings of the grantor and the trust are significant from the viewpoint of voting control; or (C) a power to reacquire the trust corpus by substituting other property of an equivalent value."]
  -- US:676
  | .recover =>
    ["The grantor shall be treated as the owner of any portion of a trust, whether or not he is treated as such owner under any other provision of this part, where at any time the power to revest in the grantor title to such portion is exercisable by the grantor or a non-adverse party, or both.",
     "Subsection (a) shall not apply to a power the exercise of which can only affect the beneficial enjoyment of the income for a period commencing after the occurrence of an event such that a grantor would not be treated as the owner under section 673 if the power were a reversionary interest. But the grantor may be treated as the owner after the occurrence of such event unless the power is relinquished."]
  -- US:677
  | .enjoy =>
    ["The grantor shall be treated as the owner of any portion of a trust, whether or not he is treated as such owner under section 674, whose income without the approval or consent of any adverse party is, or, in the discretion of the grantor or a nonadverse party, or both, may be—",
     "distributed to the grantor or the grantor’s spouse;",
     "held or accumulated for future distribution to the grantor or the grantor’s spouse; or",
     "applied to the payment of premiums on policies of insurance on the life of the grantor or the grantor’s spouse (except policies of insurance irrevocably payable for a purpose specified in section 170(c) (relating to definition of charitable contributions)).",
     "This subsection shall not apply to a power the exercise of which can only affect the beneficial enjoyment of the income for a period commencing after the occurrence of an event such that the grantor would not be treated as the owner under section 673 if the power were a reversionary interest; but the grantor may be treated as the owner after the occurrence of the event unless the power is relinquished.",
     "Income of a trust shall not be considered taxable to the grantor under subsection (a) or any other provision of this chapter merely because such income in the discretion of another person, the trustee, or the grantor acting as trustee or co-trustee, may be applied or distributed for the support or maintenance of a beneficiary (other than the grantor’s spouse) whom the grantor is legally obligated to support or maintain, except to the extent that such income is so applied or distributed. In cases where the amounts so applied or distributed are paid out of corpus or out of other than income for the taxable year, such amounts shall be considered to be an amount paid or credited within the meaning of paragraph (2) of section 661(a) and shall be taxed to the grantor under section 662."]
  -- US:678
  | .holder =>
    ["A person other than the grantor shall be treated as the owner of any portion of a trust with respect to which:",
     "such person has a power exercisable solely by himself to vest the corpus or the income therefrom in himself, or",
     "such person has previously partially released or otherwise modified such a power and after the release or modification retains such control as would, within the principles of sections 671 to 677, inclusive, subject a grantor of a trust to treatment as the owner thereof.",
     "Subsection (a) shall not apply with respect to a power over income, as originally granted or thereafter modified, if the grantor of the trust or a transferor (to whom section 679 applies) is otherwise treated as the owner under the provisions of this subpart other than this section.",
     "Subsection (a) shall not apply to a power which enables such person, in the capacity of trustee or cotrustee, merely to apply the income of the trust to the support or maintenance of a person whom the holder of the power is obligated to support or maintain except to the extent that such income is so applied. In cases where the amounts so applied or distributed are paid out of corpus or out of other than income of the taxable year, such amounts shall be considered to be an amount paid or credited within the meaning of paragraph (2) of section 661(a) and shall be taxed to the holder of the power under section 662.",
     "Subsection (a) shall not apply with respect to a power which has been renounced or disclaimed within a reasonable time after the holder of the power first became aware of its existence.",
     "For provision under which beneficiary of trust is treated as owner of the portion of the trust which consists of stock in an S corporation, see section 1361(d)."]
  -- US:683
  | .swap =>
    ["Except as provided in subsection (b), if property is transferred to a trust in exchange for an interest in other trust property and if the trust would be an investment company (within the meaning of section 351) if it were a corporation, then gain shall be recognized to the transferor.",
     "Subsection (a) shall not apply to any transfer to a pooled income fund (within the meaning of section 642(c)(5))."]
  -- US:679
  | .foreignTrust =>
    ["A United States person who directly or indirectly transfers property to a foreign trust (other than a trust described in section 6048(a)(3)(B)(ii)) shall be treated as the owner for his taxable year of the portion of such trust attributable to such property if for such year there is a United States beneficiary of any portion of such trust.",
     "Paragraph (1) shall not apply—",
     "To any transfer by reason of the death of the transferor.",
     "To any transfer of property to a trust in exchange for consideration of at least the fair market value of the transferred property. For purposes of the preceding sentence, consideration other than cash shall be taken into account at its fair market value.",
     "In determining whether paragraph (2)(B) applies to any transfer by a person described in clause (ii) or (iii) of subparagraph (C), there shall not be taken into account—",
     "except as provided in regulations, any obligation of a person described in subparagraph (C), and",
     "to the extent provided in regulations, any obligation which is guaranteed by a person described in subparagraph (C).",
     "Principal payments by the trust on any obligation referred to in subparagraph (A) shall be taken into account on and after the date of the payment in determining the portion of the trust attributable to the property transferred.",
     "The persons described in this subparagraph are—",
     "the trust,",
     "any grantor, owner, or beneficiary of the trust, and",
     "any person who is related (within the meaning of section 643(i)(2)(B)) to any grantor, owner, or beneficiary of the trust.",
     "If a nonresident alien individual has a residency starting date within 5 years after directly or indirectly transferring property to a foreign trust, this section and section 6048 shall be applied as if such individual transferred to such trust on the residency starting date an amount equal to the portion of such trust attributable to the property transferred by such individual to such trust in such transfer.",
     "For purposes of this section, undistributed net income for periods before such individual’s residency starting date shall be taken into account in determining the portion of the trust which is attributable to property transferred by such individual to such trust but shall not otherwise be taken into account.",
     "For purposes of this paragraph, an individual’s residency starting date is the residency starting date determined under section 7701(b)(2)(A).",
     "If—",
     "an individual who is a citizen or resident of the United States transferred property to a trust which was not a foreign trust, and",
     "such trust becomes a foreign trust while such individual is alive,",
     "then this section and section 6048 shall be applied as if such individual transferred to such trust on the date such trust becomes a foreign trust an amount equal to the portion of such trust attributable to the property previously transferred by such individual to such trust. A rule similar to the rule of paragraph (4)(B) shall apply for purposes of this paragraph.",
     "If—",
     "subsection (a) applies to a trust for the transferor’s taxable year, and",
     "subsection (a) would have applied to the trust for his immediately preceding taxable year but for the fact that for such preceding taxable year there was no United States beneficiary for any portion of the trust,",
     "then, for purposes of this subtitle, the transferor shall be treated as having income for the taxable year (in addition to his other income for such year) equal to the undistributed net income (at the close of such immediately preceding taxable year) attributable to the portion of the trust referred to in subsection (a).",
     "For purposes of this section, a trust shall be treated as having a United States beneficiary for the taxable year unless—",
     "under the terms of the trust, no part of the income or corpus of the trust may be paid or accumulated during the taxable year to or for the benefit of a United States person, and",
     "if the trust were terminated at any time during the taxable year, no part of the income or corpus of such trust could be paid to or for the benefit of a United States person.",
     "For purposes of subparagraph (A), an amount shall be treated as accumulated for the benefit of a United States person even if the United States person’s interest in the trust is contingent on a future event.",
     "For purposes of paragraph (1), an amount shall be treated as paid or accumulated to or for the benefit of a United States person if such amount is paid to or accumulated for a foreign corporation, foreign partnership, or foreign trust or estate, and—",
     "in the case of a foreign corporation, such corporation is a controlled foreign corporation (as defined in section 957(a)),",
     "in the case of a foreign partnership, a United States person is a partner of such partnership, or",
     "in the case of a foreign trust or estate, such trust or estate has a United States beneficiary (within the meaning of paragraph (1)).",
     "A beneficiary shall not be treated as a United States person in applying this section with respect to any transfer of property to foreign trust if such beneficiary first became a United States person more than 5 years after the date of such transfer.",
     "For purposes of paragraph (1)(A), if any person has the discretion (by authority given in the trust agreement, by power of appointment, or otherwise) of making a distribution from the trust to, or for the benefit of, any person, such trust shall be treated as having a beneficiary who is a United States person unless—",
     "the terms of the trust specifically identify the class of persons to whom such distributions may be made, and",
     "none of those persons are United States persons during the taxable year.",
     "For purposes of paragraph (1)(A), if any United States person who directly or indirectly transfers property to the trust is directly or indirectly involved in any agreement or understanding (whether written, oral, or otherwise) that may result in the income or corpus of the trust being paid or accumulated to or for the benefit of a United States person, such agreement or understanding shall be treated as a term of the trust.",
     "For purposes of this subsection, a loan of cash or marketable securities (or the use of any other trust property) directly or indirectly to or by any United States person (whether or not a beneficiary under the terms of the trust) shall be treated as paid or accumulated for the benefit of a United States person. The preceding sentence shall not apply to the extent that the United States person repays the loan at a market rate of interest (or pays the fair market value of the use of such property) within a reasonable period of time.",
     "If a United States person directly or indirectly transfers property to a foreign trust (other than a trust described in section 6048(a)(3)(B)(ii)), the Secretary may treat such trust as having a United States beneficiary for purposes of applying this section to such transfer unless such person—",
     "submits such information to the Secretary as the Secretary may require with respect to such transfer, and",
     "demonstrates to the satisfaction of the Secretary that such trust satisfies the requirements of subparagraphs (A) and (B) of subsection (c)(1).",
     "The Secretary shall prescribe such regulations as may be necessary or appropriate to carry out the purposes of this section."]
  -- US:684
  | .foreignTransfer =>
    ["Except as provided in regulations, in the case of any transfer of property by a United States person to a foreign estate or trust, for purposes of this subtitle, such transfer shall be treated as a sale or exchange for an amount equal to the fair market value of the property transferred, and the transferor shall recognize as gain the excess of—",
     "the fair market value of the property so transferred, over",
     "the adjusted basis (for purposes of determining gain) of such property in the hands of the transferor.",
     "Subsection (a) shall not apply to a transfer to a trust by a United States person to the extent that any person is treated as the owner of such trust under section 671.",
     "If a trust which is not a foreign trust becomes a foreign trust, such trust shall be treated for purposes of this section as having transferred, immediately before becoming a foreign trust, all of its assets to a foreign trust."]
  -- US:646
  | .alaska =>
    ["If an election under this section is in effect with respect to any Settlement Trust, the provisions of this section shall apply in determining the income tax treatment of the Settlement Trust and its beneficiaries with respect to the Settlement Trust.",
     "Except as provided in subsection (f)(1)(B)(ii)—",
     "There is hereby imposed on the taxable income of an electing Settlement Trust, other than its net capital gain, a tax at the lowest rate specified in section 1(c). 1 1 See References in Text note below.",
     "In the case of an electing Settlement Trust with a net capital gain for the taxable year, a tax is hereby imposed on such gain at the rate of tax which would apply to such gain if the taxpayer were subject to a tax on its other taxable income at only the lowest rate specified in section 1(c).",
     "Any such tax shall be in lieu of the income tax otherwise imposed by this chapter on such income or gain.",
     "A Settlement Trust may elect to have the provisions of this section apply to the trust and its beneficiaries.",
     "An election under paragraph (1) shall be made by the trustee of such trust—",
     "on or before the due date (including extensions) for filing the Settlement Trust’s return of tax for the first taxable year of such trust ending after the date of the enactment of this section, and",
     "by attaching to such return of tax a statement specifically providing for such election.",
     "Except as provided in subsection (f), an election under this subsection—",
     "shall apply to the first taxable year described in paragraph (2)(A) and all subsequent taxable years, and",
     "may not be revoked once it is made.",
     "In the case of an electing Settlement Trust, no amount shall be includible in the gross income of a beneficiary of such trust by reason of a contribution to such trust.",
     "The earnings and profits of the sponsoring Native Corporation shall not be reduced on account of any contribution to such Settlement Trust.",
     "Amounts distributed by an electing Settlement Trust during any taxable year shall be considered as having the following characteristics in the hands of the recipient beneficiary:",
     "First, as amounts excludable from gross income for the taxable year to the extent of the taxable income of such trust for such taxable year (decreased by any income tax paid by the trust with respect to the income) plus any amount excluded from gross income of the trust under section 103.",
     "Second, as amounts excludable from gross income to the extent of the amount described in paragraph (1) for all taxable years for which an election is in effect under subsection (c) with respect to the trust, and not previously taken into account under paragraph (1).",
     "Third, as amounts distributed by the sponsoring Native Corporation with respect to its stock (within the meaning of section 301(a)) during such taxable year and taxable to the recipient beneficiary as amounts described in section 301(c)(1), to the extent of current or accumulated earnings and profits of the sponsoring Native Corporation as of the close of such taxable year after proper adjustment is made for all distributions made by the sponsoring Native Corporation during such taxable year.",
     "Fourth, as amounts distributed by the trust in excess of the distributable net income of such trust for such taxable year.",
     "Amounts distributed to which paragraph (3) applies shall not be treated as a corporate distribution subject to section 311(b), and for purposes of determining the amount of a distribution for purposes of paragraph (3) and the basis to the recipients, section 643(e) and not section 301(b) or (d) shall apply.",
     "If, at any time, a beneficial interest in an electing Settlement Trust may be disposed of to a person in a manner which would not be permitted by section 7(h) of the Alaska Native Claims Settlement Act ( 43 U.S.C. 1606(h) ) if such interest were Settlement Common Stock—",
     "no election may be made under subsection (c) with respect to such trust, and",
     "if such an election is in effect as of such time—",
     "such election shall cease to apply as of the first day of the taxable year in which such disposition is first permitted,",
     "the provisions of this section shall not apply to such trust for such taxable year and all taxable years thereafter, and",
     "the distributable net income of such trust shall be increased by the current or accumulated earnings and profits of the sponsoring Native Corporation as of the close of such taxable year after proper adjustment is made for all distributions made by the sponsoring Native Corporation during such taxable year.",
     "In no event shall the increase under clause (iii) exceed the fair market value of the trust’s assets as of the date the beneficial interest of the trust first becomes so disposable. The earnings and profits of the sponsoring Native Corporation shall be adjusted as of the last day of such taxable year by the amount of earnings and profits so included in the distributable net income of the trust.",
     "If—",
     "stock in the sponsoring Native Corporation may be disposed of to a person in a manner which would not be permitted by section 7(h) of the Alaska Native Claims Settlement Act ( 43 U.S.C. 1606(h) ) if such stock were Settlement Common Stock, and",
     "at any time after such disposition of stock is first permitted, such corporation transfers assets to a Settlement Trust,",
     "paragraph (1)(B) shall be applied to such trust on and after the date of the transfer in the same manner as if the trust permitted dispositions of beneficial interests in the trust in a manner not permitted by such section 7(h).",
     "For purposes of this section, the surrender of an interest in a Native Corporation or an electing Settlement Trust in order to accomplish the whole or partial redemption of the interest of a shareholder or beneficiary in such corporation or trust, or to accomplish the whole or partial liquidation of such corporation or trust, shall be deemed to be a transfer permitted by section 7(h) of the Alaska Native Claims Settlement Act.",
     "For purposes of this title, the taxable income of an electing Settlement Trust shall be determined under section 641(b) without regard to any deduction under section 651 or 661.",
     "For purposes of this section—",
     "The term “electing Settlement Trust” means a Settlement Trust which has made the election, effective for a taxable year, described in subsection (c).",
     "The term “Native Corporation” has the meaning given such term by section 3(m) of the Alaska Native Claims Settlement Act ( 43 U.S.C. 1602(m) ).",
     "The term “Settlement Common Stock” has the meaning given such term by section 3(p) of the Alaska Native Claims Settlement Act ( 43 U.S.C. 1602(p) ).",
     "The term “Settlement Trust” means a trust that constitutes a settlement trust under section 3(t) of the Alaska Native Claims Settlement Act ( 43 U.S.C. 1602(t) ).",
     "The term “sponsoring Native Corporation” means the Native Corporation which transfers assets to an electing Settlement Trust.",
     "Any loss that would otherwise be recognized by a shareholder upon a disposition of a share of stock of a sponsoring Native Corporation shall be reduced (but not below zero) by the per share loss adjustment factor. The per share loss adjustment factor shall be the aggregate of all contributions to all electing Settlement Trusts sponsored by such Native Corporation made on or after the first day each trust is treated as an electing Settlement Trust expressed on a per share basis and determined as of the day of each such contribution.",
     "For information required with respect to electing Settlement Trusts and sponsoring Native Corporations, see section 6039H."]
  -- US:692
  | .victim =>
    ["In the case of any individual who dies while in active service as a member of the Armed Forces of the United States, if such death occurred while serving in a combat zone (as determined under section 112) or as a result of wounds, disease, or injury incurred while so serving—",
     "any tax imposed by this subtitle shall not apply with respect to the taxable year in which falls the date of his death, or with respect to any prior taxable year ending on or after the first day he so served in a combat zone; and",
     "any tax under this subtitle and under the corresponding provisions of prior revenue laws for taxable years preceding those specified in paragraph (1) which is unpaid at the date of his death (including interest, additions to the tax, and additional amounts) shall not be assessed, and if assessed the assessment shall be abated, and if collected shall be credited or refunded as an overpayment.",
     "For purposes of this section, in the case of an individual who was in a missing status within the meaning of section 6013(f)(3)(A), the date of his death shall be treated as being not earlier than the date on which a determination of his death is made under section 556 of title 37 of the United States Code. Except in the case of the combat zone designated for purposes of the Vietnam conflict, the preceding sentence shall not cause subsection (a)(1) to apply for any taxable year beginning more than 2 years after the date designated under section 112 as the date of termination of combatant activities in a combat zone.",
     "In the case of any individual who dies while a military or civilian employee of the United States, if such death occurs as a result of wounds or injury which was incurred while the individual was a military or civilian employee of the United States and which was incurred in a terroristic or military action, any tax imposed by this subtitle shall not apply—",
     "with respect to the taxable year in which falls the date of his death, and",
     "with respect to any prior taxable year in the period beginning with the last taxable year ending before the taxable year in which the wounds or injury were incurred.",
     "For purposes of paragraph (1), the term “terroristic or military action” means—",
     "any terroristic activity which a preponderance of the evidence indicates was directed against the United States or any of its allies, and",
     "any military action involving the Armed Forces of the United States and resulting from violence or aggression against the United States or any of its allies (or threat thereof).",
     "For purposes of the preceding sentence, the term “military action” does not include training exercises.",
     "For purposes of paragraph (2), any multinational force in which the United States is participating shall be treated as an ally of the United States.",
     "In the case of a specified terrorist victim, any tax imposed by this chapter shall not apply—",
     "with respect to the taxable year in which falls the date of death, and",
     "with respect to any prior taxable year in the period beginning with the last taxable year ending before the taxable year in which the wounds, injury, or illness referred to in paragraph (3) were incurred.",
     "If, but for this paragraph, the amount of tax not imposed by paragraph (1) with respect to a specified terrorist victim is less than $10,000, then such victim shall be treated as having made a payment against the tax imposed by this chapter for such victim’s last taxable year in an amount equal to the excess of $10,000 over the amount of tax not so imposed.",
     "Subject to such rules as the Secretary may prescribe, paragraph (1) shall not apply to the amount of any tax imposed by this chapter which would be computed by only taking into account the items of income, gain, or other amounts attributable to—",
     "deferred compensation which would have been payable after death if the individual had died other than as a specified terrorist victim, or",
     "amounts payable in the taxable year which would not have been payable in such taxable year but for an action taken after September 11, 2001 .",
     "For purposes of this subsection, the term “specified terrorist victim” means any decedent—",
     "who dies as a result of wounds or injury incurred as a result of the terrorist attacks against the United States on April 19, 1995 , or September 11, 2001 , or",
     "who dies as a result of illness incurred as a result of an attack involving anthrax occurring on or after September 11, 2001 , and before January 1, 2002 .",
     "Such term shall not include any individual identified by the Attorney General to have been a participant or conspirator in any such attack or a representative of such an individual.",
     "The provisions of this subsection shall apply to any astronaut whose death occurs in the line of duty, except that paragraph (3)(B) shall be applied by using the date of the death of the astronaut rather than September 11, 2001 ."]
  -- CA:17732@RTC17732.199998746
  | .stateDeduction =>
    ["Section 642(b) of the Internal Revenue Code, relating to deduction for personal exemption, shall not apply."]
  -- CA:17734.6@RTC17734.6.200569137.6
  | .noAlaska =>
    ["Section 646 of the Internal Revenue Code, relating to tax treatment of electing Alaska Native Settlement Trusts, shall not apply."]
  -- CA:17760@RTC17760.200569138
  | .foreignCA =>
    ["Section 684 of the Internal Revenue Code, relating to recognition of gain on certain transfers to certain foreign trusts and estates, shall not apply."]
  -- US:503
  | .restrictions =>
    ["An organization described in paragraph (17) or (18) of section 501(c), or described in section 401(a) and referred to in section 4975(g) (2) or (3), shall not be exempt from taxation under section 501(a) if it has engaged in a prohibited transaction.",
     "An organization described in paragraph (1) shall be denied exemption from taxation under section 501(a) by reason of paragraph (1) only for taxable years after the taxable year during which it is notified by the Secretary that it has engaged in a prohibited transaction, unless such organization entered into such prohibited transaction with the purpose of diverting corpus or income of the organization from its exempt purposes, and such transaction involved a substantial part of the corpus or income of such organization.",
     "For purposes of this section, the term “prohibited transaction” means any transaction in which an organization subject to the provisions of this section—",
     "lends any part of its income or corpus, without the receipt of adequate security and a reasonable rate of interest, to;",
     "pays any compensation, in excess of a reasonable allowance for salaries or other compensation for personal services actually rendered, to;",
     "makes any part of its services available on a preferential basis to;",
     "makes any substantial purchase of securities or any other property, for more than adequate consideration in money or money’s worth, from;",
     "sells any substantial part of its securities or other property, for less than an adequate consideration in money or money’s worth, to; or",
     "engages in any other transaction which results in a substantial diversion of its income or corpus to;",
     "the creator of such organization (if a trust); a person who has made a substantial contribution to such organization; a member of the family (as defined in section 267(c)(4)) of an individual who is the creator of such trust or who has made a substantial contribution to such organization; or a corporation controlled by such creator or person through the ownership, directly or indirectly, of 50 percent or more of the total combined voting power of all classes of stock entitled to vote or 50 percent or more of the total value of shares of all classes of stock of the corporation.",
     "Any organization described in subsection (a)(1) which is denied exemption under section 501(a) by reason of subsection (a) of this section, with respect to any taxable year following the taxable year in which notice of denial of exemption was received, may, under regulations prescribed by the Secretary, file claim for exemption, and if the Secretary, pursuant to such regulations, is satisfied that such organization will not knowingly again engage in a prohibited transaction, such organization shall be exempt with respect to taxable years after the year in which such claim is filed.",
     "",
     "For purposes of subsection (b)(1), a bond, debenture, note, or certificate or other evidence of indebtedness (hereinafter in this subsection referred to as “obligation”) shall not be treated as a loan made without the receipt of adequate security if—",
     "such obligation is acquired—",
     "on the market, either (i) at the price of the obligation prevailing on a national securities exchange which is registered with the Securities and Exchange Commission, or (ii) if the obligation is not traded on such a national securities exchange, at a price not less favorable to the trust than the offering price for the obligation as established by current bid and asked prices quoted by persons independent of the issuer;",
     "from an underwriter, at a price (i) not in excess of the public offering price for the obligation as set forth in a prospectus or offering circular filed with the Securities and Exchange Commission, and (ii) at which a substantial portion of the same issue is acquired by persons independent of the issuer; or",
     "directly from the issuer, at a price not less favorable to the trust than the price paid currently for a substantial portion of the same issue by persons independent of the issuer;",
     "immediately following acquisition of such obligation—",
     "not more than 25 percent of the aggregate amount of obligations issued in such issue and outstanding at the time of acquisition is held by the trust, and",
     "at least 50 percent of the aggregate amount referred to in subparagraph (A) is held by persons independent of the issuer; and",
     "immediately following acquisition of the obligation, not more than 25 percent of the assets of the trust is invested in obligations of persons described in subsection (b).",
     "Subsection (b)(1) shall not apply to a loan made by a trust described in section 401(a) to the employer (or to a renewal of such a loan or, if the loan is repayable upon demand, to a continuation of such a loan) if the loan bears a reasonable rate of interest, and if (in the case of a making or renewal)—",
     "the employer is prohibited (at the time of such making or renewal) by any law of the United States or regulation thereunder from directly or indirectly pledging, as security for such a loan, a particular class or classes of his assets the value of which (at such time) represents more than one-half of the value of all his assets;",
     "the making or renewal, as the case may be, is approved in writing as an investment which is consistent with the exempt purposes of the trust by a trustee who is independent of the employer, and no other such trustee had previously refused to give such written approval; and",
     "immediately following the making or renewal, as the case may be, the aggregate amount loaned by the trust to the employer, without the receipt of adequate security, does not exceed 25 percent of the value of all the assets of the trust.",
     "For purposes of paragraph (2), the term “trustee” means, with respect to any trust for which there is more than one trustee who is independent of the employer, a majority of such independent trustees. For purposes of paragraph (3), the determination as to whether any amount loaned by the trust to the employer is loaned without the receipt of adequate security shall be made without regard to subsection (e)."]
  -- CA:17635@RTC17635.1985106131
  | .prohibited =>
    ["(a) An organization described in Section 401(a) of the Internal Revenue Code which is subject to the provisions of this section shall not be exempt from taxation under Section 17631 if it has engaged in a prohibited transaction after December 31, 1960.",
     "(b) An organization described in Section 401(a) of the Internal Revenue Code shall be denied exemption from taxation under Section 17631 by reason of subdivision (a) only for taxable years after the taxable year during which it is notified by the Franchise Tax Board that it has engaged in a prohibited transaction, unless the organization entered into the prohibited transaction with the purpose of diverting corpus or income of the organization from its exempt purposes, and the transaction involved a substantial part of the corpus or income of the organization."]
  -- CA:17636@RTC17636.198348841
  | .planTest =>
    ["Sections 17635 to 17639, inclusive, apply to any organization described in Section 401(a) of the Internal Revenue Code."]
  -- CA:17637@RTC17637.198348842
  | .partyTest =>
    ["For purposes of Sections 17635 to 17639, inclusive, the term “prohibited transaction” means any transaction in which an organization subject to the provisions of Sections 17635 to 17639, inclusive—",
     "(a) Lends any part of its income or corpus, without the receipt of adequate security and a reasonable rate of interest, to;",
     "(b) Pays any compensation, in excess of a reasonable allowance for salaries or other compensation for personal services actually rendered, to;",
     "(c) Makes any part of its services available on a preferential basis to;",
     "(d) Makes any substantial purchase of securities or any other property, for more than adequate consideration in money or money’s worth, from;",
     "(e) Sells any substantial part of its securities or other property, for less than an adequate consideration in money or money’s worth to; or",
     "(f) Engages in any other transaction which results in a substantial diversion of its income or corpus to;",
     "the creator of such organization (if a trust); a person who has made a substantial contribution to such organization; a member of the family (as defined in Section 267(c)(4) of the Internal Revenue Code) of an individual who is the creator of such trust or who has made a substantial contribution to such organization; or a corporation controlled by such creator or person through the ownership, directly or indirectly, of 50 percent or more of the total combined voting power of all classes of stock entitled to vote or 50 percent or more of the total value of shares of all classes of stock of the corporation."]
  -- CA:17638@RTC17638.198348843
  | .restored =>
    ["Any organization described in Section 401(a) of the Internal Revenue Code or a trust which is denied exemption under Section 17631 by reason of Section 17635, with respect to any taxable year following the taxable year in which notice of denial of exemption was received, may, under regulations prescribed by the Franchise Tax Board, file claim for exemption, and if the Franchise Tax Board, pursuant to such regulations, is satisfied that such organization will not knowingly again engage in a prohibited transaction, such organization shall be exempt with respect to taxable years after the year in which such claim is filed."]
  -- CA:17639@RTC17639.199998742
  | .security =>
    ["For purposes of subdivision (a) of Section 17637, a bond, debenture, note, or certificate or other evidence of indebtedness (hereinafter in this section referred to as “obligation”) acquired by a trust described in Section 401(a) of the Internal Revenue Code shall not be treated as a loan made without the receipt of adequate security if—",
     "(a) The obligation is acquired—",
     "(1) On the market, either (i) at the price of the obligation prevailing on a national securities exchange which is registered with the Securities and Exchange Commission, or (ii) if the obligation is not traded on such a national securities exchange, at a price not less favorable to the trust than the offering price for the obligation as established by current bid and asked prices quoted by persons independent of the issuer;",
     "(2) From an underwriter, at a price (i) not in excess of the public offering price for the obligation as set forth in a prospectus or offering circular filed with the Securities and Exchange Commission, and (ii) at which a substantial portion of the same issue is acquired by persons independent of the issuer; or",
     "(3) Directly from the issuer, at a price not less favorable to the trust than the price paid currently for a substantial portion of the same issue by persons independent of the issuer;",
     "(b) Immediately following acquisition of the obligation—",
     "(1) Not more than 25 percent of the aggregate amount of obligations issued in the issue and outstanding at the time of acquisition is held by the trust, and",
     "(2) At least 50 percent of the aggregate amount referred to in paragraph (1) is held by persons independent of the issuer; and",
     "(c) Immediately following acquisition of the obligation, not more than 25 percent of the assets of the trust is invested in obligations of persons described in Section 17637."]
  -- CA:17640@RTC17640.199998743
  | .employer =>
    ["Subdivision (a) of Section 17637 shall not apply to a loan made by a trust described in Section 401(a) of the Internal Revenue Code to the employer (or to a renewal of such a loan or, if the loan is repayable upon demand, to a continuation of such a loan) if the loan bears a reasonable rate of interest, and if (in the case of a making or renewal)—",
     "(a) The employer is prohibited (at the time of the making or renewal) by any law of the United States or regulation thereunder from directly or indirectly pledging, as security for such a loan, a particular class or classes of his assets the value of which (at that time) represents more than one-half of the value of all his or her assets;",
     "(b) The making or renewal, as the case may be, is approved in writing as an investment that is consistent with the exempt purposes of the trust by a trustee who is independent of the employer, and no other similar trustee had previously refused to give that written approval; and",
     "(c) Immediately following the making or renewal, as the case may be, the aggregate amount loaned by the trust to the employer, without the receipt of adequate security, does not exceed 25 percent of the value of all the assets of the trust.",
     "(d) For purposes of subdivision (b), the term “trustee” means, with respect to any trust for which there is more than one trustee who is independent of the employer, a majority of those independent trustees. For purposes of subdivision (c), the determination as to whether any amount loaned by the trust to the employer is loaned without the receipt of adequate security shall be made without regard to Section 17639."]
  -- CA:17631@RTC17631.198348839
  | .exemptPlan =>
    ["An organization described in Section 401(a) of the Internal Revenue Code shall be exempt from taxation under this part unless such exemption is denied under Sections 17635 to 17639, inclusive."]
  -- CA:17632@RTC17632.1961847
  | .separateTax =>
    ["An organization exempt from taxation under Section 17631 shall be subject to tax to the extent provided in Article 2 (commencing at Section 17651) of this chapter (relating to tax on unrelated income), but, notwithstanding Article 2, shall be considered an organization exempt from income taxes for the purpose of any law which refers to organizations exempt from income taxes."]
  -- US:584
  | .pooled =>
    ["For purposes of this subtitle, the term “common trust fund” means a fund maintained by a bank—",
     "exclusively for the collective investment and reinvestment of moneys contributed thereto by the bank in its capacity—",
     "as a trustee, executor, administrator, or guardian, or",
     "as a custodian of accounts—",
     "which the Secretary determines are established pursuant to a State law which is substantially similar to the Uniform Gifts to Minors Act as published by the American Law Institute, and",
     "with respect to which the bank establishes, to the satisfaction of the Secretary, that it has duties and responsibilities similar to duties and responsibilities of a trustee or guardian; and",
     "in conformity with the rules and regulations, prevailing from time to time, of the Board of Governors of the Federal Reserve System or the Comptroller of the Currency pertaining to the collective investment of trust funds by national banks.",
     "For purposes of this subsection, two or more banks which are members of the same affiliated group (within the meaning of section 1504) shall be treated as one bank for the period of affiliation with respect to any fund of which any of the member banks is trustee or two or more of the member banks are cotrustees.",
     "A common trust fund shall not be subject to taxation under this chapter and for purposes of this chapter shall not be considered a corporation.",
     "Each participant in the common trust fund in computing its taxable income shall include, whether or not distributed and whether or not distributable—",
     "as part of its gains and losses from sales or exchanges of capital assets held for not more than 1 year, its proportionate share of the gains and losses of the common trust fund from sales or exchanges of capital assets held for not more than 1 year,",
     "as part of its gains and losses from sales or exchanges of capital assets held for more than 1 year, its proportionate share of the gains and losses of the common trust fund from sales or exchanges of capital assets held for more than 1 year, and",
     "its proportionate share of the ordinary taxable income or the ordinary net loss of the common trust fund, computed as provided in subsection (d).",
     "The proportionate share of each participant in the amount of dividends received by the common trust fund and to which section 1(h)(11) applies shall be considered for purposes of such paragraph as having been received by such participant.",
     "The taxable income of a common trust fund shall be computed in the same manner and on the same basis as in the case of an individual, except that—",
     "there shall be segregated the gains and losses from sales or exchanges of capital assets;",
     "after excluding all items of gain and loss from sales or exchanges of capital assets, there shall be computed—",
     "an ordinary taxable income which shall consist of the excess of the gross income over deductions; or",
     "an ordinary net loss which shall consist of the excess of the deductions over the gross income; and",
     "the deduction provided by section 170 (relating to charitable, etc., contributions and gifts) shall not be allowed.",
     "No gain or loss shall be realized by the common trust fund by the admission or withdrawal of a participant. The admission of a participant shall be treated with respect to the participant as the purchase of, or an exchange for, the participating interest. The withdrawal of any participating interest by a participant shall be treated as a sale or exchange of such interest by the participant.",
     "If the taxable year of the common trust fund is different from that of a participant, the inclusions with respect to the taxable income of the common trust fund, in computing the taxable income of the participant for its taxable year, shall be based upon the taxable income of the common trust fund for any taxable year of the common trust fund ending within or with the taxable year of the participant.",
     "The benefit of the deduction for net operating losses provided by section 172 shall not be allowed to a common trust fund, but shall be allowed to the participants in the common trust fund under regulations prescribed by the Secretary.",
     "If—",
     "a common trust fund transfers substantially all of its assets to one or more regulated investment companies in exchange solely for stock in the company or companies to which such assets are so transferred, and",
     "such stock is distributed by such common trust fund to participants in such common trust fund in exchange solely for their interests in such common trust fund,",
     "no gain or loss shall be recognized by such common trust fund by reason of such transfer or distribution, and no gain or loss shall be recognized by any participant in such common trust fund by reason of such exchange.",
     "The basis of any asset received by a regulated investment company in a transfer referred to in paragraph (1)(A) shall be the same as it would be in the hands of the common trust fund.",
     "The basis of the stock which is received in an exchange referred to in paragraph (1)(B) shall be the same as that of the property exchanged. If stock in more than one regulated investment company is received in such exchange, the basis determined under the preceding sentence shall be allocated among the stock in each such company on the basis of respective fair market values.",
     "In determining whether the transfer referred to in paragraph (1)(A) is in exchange solely for stock in one or more regulated investment companies, the assumption by any such company of a liability of the common trust fund shall be disregarded.",
     "If, in any transfer referred to in paragraph (1)(A), the assumed liabilities exceed the aggregate adjusted bases (in the hands of the common trust fund) of the assets transferred to the regulated investment company or companies—",
     "notwithstanding paragraph (1), gain shall be recognized to the common trust fund on such transfer in an amount equal to such excess,",
     "the basis of the assets received by the regulated investment company or companies in such transfer shall be increased by the amount so recognized, and",
     "any adjustment to the basis of a participant’s interest in the common trust fund as a result of the gain so recognized shall be treated as occurring immediately before the exchange referred to in paragraph (1)(B).",
     "If the transfer referred to in paragraph (1)(A) is to two or more regulated investment companies, the basis increase under subclause (II) shall be allocated among such companies on the basis of the respective fair market values of the assets received by each of such companies.",
     "For purposes of clause (i), the term “assumed liabilities” means any liability of the common trust fund assumed by any regulated investment company in connection with the transfer referred to in paragraph (1)(A).",
     "For purposes of this paragraph, in determining the amount of any liability assumed, the rules of section 357(d) shall apply.",
     "This subsection shall not apply to any common trust fund which would not meet the requirements of section 368(a)(2)(F)(ii) if it were a corporation. For purposes of the preceding sentence, Government securities shall not be treated as securities of an issuer in applying the 25-percent and 50-percent test and such securities shall not be excluded for purposes of determining total assets under clause (iv) of section 368(a)(2)(F).",
     "For purposes of this subtitle, the taxable year of any common trust fund shall be the calendar year."]
  -- CA:17677@RTC17677.198348848
  | .declaration =>
    ["Every trust company operating a common trust fund shall make a return under penalties of perjury for each taxable year, stating specifically with respect to such fund the items of gross income and the deductions allowed by this article and shall include in the return information sufficient to identify the trusts and estates entitled to share in the taxable income of the common trust fund and the amount of the proportionate share of each such participant."]
  -- CA:17731@RTC17731.200569137
  | .applyJ =>
    ["(a) Subchapter J of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to estates, trusts, beneficiaries, and decedents, shall apply, except as otherwise provided.",
     "(b) Section 692(d)(2) of the Internal Revenue Code, relating to the ten thousand-dollar ($10,000) minimum benefit, does not apply."]
  -- CA:17671@RTC17671.199998745
  | .fundCA =>
    ["Section 584 of the Internal Revenue Code, relating to common trust funds, shall apply, except as otherwise provided."]
  -- US:682@GPO2014
  | .former682 =>
    ["(a) Inclusion in gross income of wife",
     "There shall be included in the gross income of a wife who is divorced or legally separated under a decree of divorce or of separate maintenance (or who is separated from her husband under a written separation agreement) the amount of the income of any trust which such wife is entitled to receive and which, except for this section, would be includible in the gross income of her husband, and such amount shall not, despite any other provision of this subtitle, be includible in the gross income of such husband. This subsection shall not apply to that part of any such income of the trust which the terms of the decree, written separation agreement, or trust instrument fix, in terms of an amount of money or a portion of such income, as a sum which is payable for the support of minor children of such husband. In case such income is less than the amount specified in the decree, agreement, or instrument, for the purpose of applying the preceding sentence, such income, to the extent of such sum payable for such support, shall be considered a payment for such support.",
     "(b) Wife considered a beneficiary",
     "For purposes of computing the taxable income of the estate or trust and the taxable income of a wife to whom subsection (a) applies, such wife shall be considered as the beneficiary specified in this part.",
     "(c) Cross reference",
     "For definitions of \"husband\" and \"wife\", as used in this section, see section 7701(a)(17)."]
  -- CA:17737@RTC17737.19871138113
  | .earlierCA =>
    ["For purposes of computing the taxable income of the estate or trust and the taxable income of a spouse to whom Section 682(a) of the Internal Revenue Code (relating to income of an estate or trust in the case of divorce, etc.) applies, that spouse shall be considered as the beneficiary for purposes of this chapter."]
end TaxLaw.FiduciaryLaw
