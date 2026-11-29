import TaxLaw.DonorCarryover
namespace TaxLaw.ProtectedLaw
open Lean
-- Compare complete normalized bodies. Only the listed questions have semantics here.
inductive Code where
  | insurance
  | stateLife
  | companyLife
  | companyBasis
  | employeeContract
  | information
  | dateLaw
  | smallRule
  | adjustedEarnings
  | excludedGift
  | compensation
  | priorBenefits
  | stateBenefits
  | companyRecovery
  | returnedFee
  | fixedInstallments
  | fosterCare
  | medicare
  | partD
  | seized
  | arpa
  | employer
  | deferred
  | pharmacy
  | train
  | plant
  | room
  | stateRoom
  | ministrations
  | foreign
  | foreignState
  | tribal
  | officers
  | award
  | nonRent
  | reversion
  | lessor
  | stateLessor
  | store
  | market
  | companyGross
  | authority
  | capital
  | wrongful
  | convicted
  | axis
  | ottoman
  | claims
  | carousel
  | owner
  | canyon
  | firm
  | gas
  | home
  | service
  | area
  | benefits
  | deferredPay
  | soldier
  | partner
  | guard
  | military
  | volunteer
  | responder
  | pension
  | native
  | welfare
  | trust
  | other
  | municipal
  | issuer
  | saleBond
  | firmTransfer
  | energy
  | override
  | portfolio
  | fund
  | rural
  | contribution
  | matchRule
  | grant
  | matching
  | account
  | starter
  | adopted
  | school
  | student
  | preTcja
  | historic
  deriving DecidableEq,Repr,ToJson,FromJson
def Code.words : Code → List String
  -- US:101
  | .insurance =>
    ["Except as otherwise provided in paragraphs (2) and (3), subsection (d), subsection (f), and subsection (j), gross income does not include amounts received (whether in a single sum or otherwise) under a life insurance contract, if such amounts are paid by reason of the death of the insured.",
     "In the case of a transfer for a valuable consideration, by assignment or otherwise, of a life insurance contract or any interest therein, the amount excluded from gross income by paragraph (1) shall not exceed an amount equal to the sum of the actual value of such consideration and the premiums and other amounts subsequently paid by the transferee. The preceding sentence shall not apply in the case of such a transfer—",
     "if such contract or interest therein has a basis for determining gain or loss in the hands of a transferee determined in whole or in part by reference to such basis of such contract or interest therein in the hands of the transferor, or",
     "if such transfer is to the insured, to a partner of the insured, to a partnership in which the insured is a partner, or to a corporation in which the insured is a shareholder or officer.",
     "The term “other amounts” in the first sentence of this paragraph includes interest paid or accrued by the transferee on indebtedness with respect to such contract or any interest therein if such interest paid or accrued is not allowable as a deduction by reason of section 264(a)(4).",
     "The second sentence of paragraph (2) shall not apply in the case of a transfer of a life insurance contract, or any interest therein, which is a reportable policy sale.",
     "For purposes of this paragraph, the term “reportable policy sale” means the acquisition of an interest in a life insurance contract, directly or indirectly, if the acquirer has no substantial family, business, or financial relationship with the insured apart from the acquirer’s interest in such life insurance contract. For purposes of the preceding sentence, the term “indirectly” applies to the acquisition of an interest in a partnership, trust, or other entity that holds an interest in the life insurance contract.",
     "",
     "If any amount excluded from gross income by subsection (a) is held under an agreement to pay interest thereon, the interest payments shall be included in gross income.",
     "The amounts held by an insurer with respect to any beneficiary shall be prorated (in accordance with such regulations as may be prescribed by the Secretary) over the period or periods with respect to which such payments are to be made. There shall be excluded from the gross income of such beneficiary in the taxable year received any amount determined by such proration. Gross income includes, to the extent not excluded by the preceding sentence, amounts received under agreements to which this subsection applies.",
     "An amount held by an insurer with respect to any beneficiary shall mean an amount to which subsection (a) applies which is—",
     "held by any insurer under an agreement provided for in the life insurance contract, whether as an option or otherwise, to pay such amount on a date or dates later than the death of the insured, and",
     "equal to the value of such agreement to such beneficiary",
     "as of the date of death of the insured (as if any option exercised under the life insurance contract were exercised at such time), and",
     "as discounted on the basis of the interest rate used by the insurer in calculating payments under the agreement and mortality tables prescribed by the Secretary.",
     "This subsection shall not apply to any amount to which subsection (c) is applicable.",
     "",
     "Any amount paid by reason of the death of the insured under a flexible premium life insurance contract issued before January 1, 1985 shall be excluded from gross income only if—",
     "under such contract—",
     "the sum of the premiums paid under such contract does not at any time exceed the guideline premium limitation as of such time, and",
     "any amount payable by reason of the death of the insured (determined without regard to any qualified additional benefit) is not at any time less than the applicable percentage of the cash value of such contract at such time, or",
     "by the terms of such contract, the cash value of such contract may not at any time exceed the net single premium with respect to the amount payable by reason of the death of the insured (determined without regard to any qualified additional benefit) at such time.",
     "For purposes of this subsection—",
     "The term “guideline premium limitation” means, as of any date, the greater of—",
     "the guideline single premium, or",
     "the sum of the guideline level premiums to such date.",
     "The term “guideline single premium” means the premium at issue with respect to future benefits under the contract (without regard to any qualified additional benefit), and with respect to any charges for qualified additional benefits, at the time of a determination under subparagraph (A) or (E) and which is based on—",
     "the mortality and other charges guaranteed under the contract, and",
     "interest at the greater of an annual effective rate of 6 percent or the minimum rate or rates guaranteed upon issue of the contract.",
     "The term “guideline level premium” means the level annual amount, payable over the longest period permitted under the contract (but ending not less than 20 years from date of issue or not later than age 95, if earlier), computed on the same basis as the guideline single premium, except that subparagraph (B)(ii) shall be applied by substituting “4 percent” for “6 percent”.",
     "In computing the guideline single premium or guideline level premium under subparagraph (B) or (C)—",
     "the excess of the amount payable by reason of the death of the insured (determined without regard to any qualified additional benefit) over the cash value of the contract shall be deemed to be not greater than such excess at the time the contract was issued,",
     "the maturity date shall be the latest maturity date permitted under the contract, but not less than 20 years after the date of issue or (if earlier) age 95, and",
     "the amount of any endowment benefit (or sum of endowment benefits) shall be deemed not to exceed the least amount payable by reason of the death of the insured (determined without regard to any qualified additional benefit) at any time under the contract.",
     "The guideline single premium and guideline level premium shall be adjusted in the event of a change in the future benefits or any qualified additional benefit under the contract which was not reflected in any guideline single premiums or guideline level premium previously determined.",
     "For purposes of this subsection—",
     "The terms “flexible premium life insurance contract” and “contract” mean a life insurance contract (including any qualified additional benefits) which provides for the payment of one or more premiums which are not fixed by the insurer as to both timing and amount. Such terms do not include that portion of any contract which is treated under State law as providing any annuity benefits other than as a settlement option.",
     "The term “premiums paid” means the premiums paid under the contract less any amounts (other than amounts includible in gross income) to which section 72(e) applies. If, in order to comply with the requirements of paragraph (1)(A), any portion of any premium paid during any contract year is returned by the insurance company (with interest) within 60 days after the end of a contract year—",
     "the amount so returned (excluding interest) shall be deemed to reduce the sum of the premiums paid under the contract during such year, and",
     "notwithstanding the provisions of section 72(e), the amount of any interest so returned shall be includible in the gross income of the recipient.",
     "The term “applicable percentage” means—",
     "140 percent in the case of an insured with an attained age at the beginning of the contract year of 40 or less, and",
     "in the case of an insured with an attained age of more than 40 as of the beginning of the contract year, 140 percent reduced (but not below 105 percent) by one percent for each year in excess of 40.",
     "The cash value of any contract shall be determined without regard to any deduction for any surrender charge or policy loan.",
     "The term “qualified additional benefits” means any—",
     "guaranteed insurability,",
     "accidental death benefit,",
     "family term coverage, or",
     "waiver of premium.",
     "The payment of a premium which would result in the sum of the premiums paid exceeding the guideline premium limitation shall be disregarded for purposes of paragraph (1)(A)(i) if the amount of such premium does not exceed the amount necessary to prevent the termination of the contract without cash value on or before the end of the contract year.",
     "In computing the net single premium under paragraph (1)(B)—",
     "the mortality basis shall be that guaranteed under the contract (determined by reference to the most recent mortality table allowed under all State laws on the date of issuance),",
     "interest shall be based on the greater of—",
     "an annual effective rate of 4 percent (3 percent for contracts issued before July 1, 1983 ), or",
     "the minimum rate or rates guaranteed upon issue of the contract, and",
     "the computational rules of paragraph (2)(D) shall apply, except that the maturity date referred to in clause (ii) thereof shall not be earlier than age 95.",
     "If the taxpayer establishes to the satisfaction of the Secretary that—",
     "the requirements described in paragraph (1) for any contract year was not satisfied due to reasonable error, and",
     "reasonable steps are being taken to remedy the error,",
     "the Secretary may waive the failure to satisfy such requirements.",
     "The Secretary shall prescribe such regulations as may be necessary or appropriate to carry out the purposes of this subsection.",
     "For purposes of this section, the following amounts shall be treated as an amount paid by reason of the death of an insured:",
     "Any amount received under a life insurance contract on the life of an insured who is a terminally ill individual.",
     "Any amount received under a life insurance contract on the life of an insured who is a chronically ill individual.",
     "If any portion of the death benefit under a life insurance contract on the life of an insured described in paragraph (1) is sold or assigned to a viatical settlement provider, the amount paid for the sale or assignment of such portion shall be treated as an amount paid under the life insurance contract by reason of the death of such insured.",
     "The term “viatical settlement provider” means any person regularly engaged in the trade or business of purchasing, or taking assignments of, life insurance contracts on the lives of insureds described in paragraph (1) if—",
     "such person is licensed for such purposes (with respect to insureds described in the same subparagraph of paragraph (1) as the insured) in the State in which the insured resides, or",
     "in the case of an insured who resides in a State not requiring the licensing of such persons for such purposes with respect to such insured, such person meets the requirements of clause (ii) or (iii), whichever applies to such insured.",
     "A person meets the requirements of this clause with respect to an insured who is a terminally ill individual if such person—",
     "meets the requirements of sections 8 and 9 of the Viatical Settlements Model Act of the National Association of Insurance Commissioners, and",
     "meets the requirements of the Model Regulations of the National Association of Insurance Commissioners (relating to standards for evaluation of reasonable payments) in determining amounts paid by such person in connection with such purchases or assignments.",
     "A person meets the requirements of this clause with respect to an insured who is a chronically ill individual if such person—",
     "meets requirements similar to the requirements referred to in clause (ii)(I), and",
     "meets the standards (if any) of the National Association of Insurance Commissioners for evaluating the reasonableness of amounts paid by such person in connection with such purchases or assignments with respect to chronically ill individuals.",
     "In the case of an insured who is a chronically ill individual—",
     "Paragraphs (1) and (2) shall not apply to any payment received for any period unless—",
     "such payment is for costs incurred by the payee (not compensated for by insurance or otherwise) for qualified long-term care services provided for the insured for such period, and",
     "the terms of the contract giving rise to such payment satisfy—",
     "the requirements of section 7702B(b)(1)(B), and",
     "the requirements (if any) applicable under subparagraph (B).",
     "For purposes of the preceding sentence, the rule of section 7702B(b)(2)(B) shall apply.",
     "The requirements applicable under this subparagraph are—",
     "those requirements of section 7702B(g) and section 4980C which the Secretary specifies as applying to such a purchase, assignment, or other arrangement,",
     "standards adopted by the National Association of Insurance Commissioners which specifically apply to chronically ill individuals (and, if such standards are adopted, the analogous requirements specified under clause (i) shall cease to apply), and",
     "standards adopted by the State in which the policyholder resides (and if such standards are adopted, the analogous requirements specified under clause (i) and (subject to section 4980C(f)) standards under clause (ii), shall cease to apply).",
     "A payment shall not fail to be described in subparagraph (A) by reason of being made on a per diem or other periodic basis without regard to the expenses incurred during the period to which the payment relates.",
     "For limitation on amount of periodic payments which are treated as described in paragraph (1), see section 7702B(d).",
     "For purposes of this subsection—",
     "The term “terminally ill individual” means an individual who has been certified by a physician as having an illness or physical condition which can reasonably be expected to result in death in 24 months or less after the date of the certification.",
     "The term “chronically ill individual” has the meaning given such term by section 7702B(c)(2); except that such term shall not include a terminally ill individual.",
     "The term “qualified long-term care services” has the meaning given such term by section 7702B(c).",
     "The term “physician” has the meaning given to such term by section 1861(r)(1) of the Social Security Act ( 42 U.S.C. 1395x(r)(1) ).",
     "This subsection shall not apply in the case of any amount paid to any taxpayer other than the insured if such taxpayer has an insurable interest with respect to the life of the insured by reason of the insured being a director, officer, or employee of the taxpayer or by reason of the insured being financially interested in any trade or business carried on by the taxpayer.",
     "Gross income shall not include any amount paid as a survivor annuity on account of the death of a public safety officer (as such term is defined in section 1204 of the Omnibus Crime Control and Safe Streets Act of 1968, as in effect immediately before the enactment of the National Defense Authorization Act for Fiscal Year 2013) killed in the line of duty—",
     "if such annuity is provided, under a governmental plan which meets the requirements of section 401(a), to the spouse (or a former spouse) of the public safety officer or to a child of such officer; and",
     "to the extent such annuity is attributable to such officer’s service as a public safety officer.",
     "Paragraph (1) shall not apply with respect to the death of any public safety officer if, as determined in accordance with the provisions of the Omnibus Crime Control and Safe Streets Act of 1968—",
     "the death was caused by the intentional misconduct of the officer or by such officer’s intention to bring about such officer’s death;",
     "the officer was voluntarily intoxicated (as defined in section 1204 of such Act) at the time of death;",
     "the officer was performing such officer’s duties in a grossly negligent manner at the time of death; or",
     "the payment is to an individual whose actions were a substantial contributing factor to the death of the officer.",
     "Gross income does not include amounts (whether in a single sum or otherwise) paid by an employer by reason of the death of an employee who is a specified terrorist victim (as defined in section 692(d)(4)).",
     "Subject to such rules as the Secretary may prescribe, paragraph (1) shall not apply to amounts which would have been payable after death if the individual had died other than as a specified terrorist victim (as so defined).",
     "Subparagraph (A) shall not apply to incidental death benefits paid from a plan described in section 401(a) and exempt from tax under section 501(a).",
     "For purposes of paragraph (1), the term “employee” includes a self-employed individual (as defined in section 401(c)(1)).",
     "The provisions of this subsection shall apply to any astronaut whose death occurs in the line of duty.",
     "In the case of an employer-owned life insurance contract, the amount excluded from gross income of an applicable policyholder by reason of paragraph (1) of subsection (a) shall not exceed an amount equal to the sum of the premiums and other amounts paid by the policyholder for the contract.",
     "In the case of an employer-owned life insurance contract with respect to which the notice and consent requirements of paragraph (4) are met, paragraph (1) shall not apply to any of the following:",
     "Any amount received by reason of the death of an insured who, with respect to an applicable policyholder—",
     "was an employee at any time during the 12-month period before the insured’s death, or",
     "is, at the time the contract is issued—",
     "a director,",
     "a highly compensated employee within the meaning of section 414(q) (without regard to paragraph (1)(B)(ii) thereof), or",
     "a highly compensated individual within the meaning of section 105(h)(5), except that “35 percent” shall be substituted for “25 percent” in subparagraph (C) thereof.",
     "Any amount received by reason of the death of an insured to the extent—",
     "the amount is paid to a member of the family (within the meaning of section 267(c)(4)) of the insured, any individual who is the designated beneficiary of the insured under the contract (other than the applicable policyholder), a trust established for the benefit of any such member of the family or designated beneficiary, or the estate of the insured, or",
     "the amount is used to purchase an equity (or capital or profits) interest in the applicable policyholder from any person described in clause (i).",
     "For purposes of this subsection, the term “employer-owned life insurance contract” means a life insurance contract which—",
     "is owned by a person engaged in a trade or business and under which such person (or a related person described in subparagraph (B)(ii)) is directly or indirectly a beneficiary under the contract, and",
     "covers the life of an insured who is an employee with respect to the trade or business of the applicable policyholder on the date the contract is issued.",
     "For purposes of the preceding sentence, if coverage for each insured under a master contract is treated as a separate contract for purposes of sections 817(h), 7702, and 7702A, coverage for each such insured shall be treated as a separate contract.",
     "For purposes of this subsection—",
     "The term “applicable policyholder” means, with respect to any employer-owned life insurance contract, the person described in subparagraph (A)(i) which owns the contract.",
     "The term “applicable policyholder” includes any person which—",
     "bears a relationship to the person described in clause (i) which is specified in section 267(b) or 707(b)(1), or",
     "is engaged in trades or businesses with such person which are under common control (within the meaning of subsection (a) or (b) of section 52).",
     "The notice and consent requirements of this paragraph are met if, before the issuance of the contract, the employee—",
     "is notified in writing that the applicable policyholder intends to insure the employee’s life and the maximum face amount for which the employee could be insured at the time the contract was issued,",
     "provides written consent to being insured under the contract and that such coverage may continue after the insured terminates employment, and",
     "is informed in writing that an applicable policyholder will be a beneficiary of any proceeds payable upon the death of the employee.",
     "For purposes of this subsection—",
     "The term “employee” includes an officer, director, and highly compensated employee (within the meaning of section 414(q)).",
     "The term “insured” means, with respect to an employer-owned life insurance contract, an individual covered by the contract who is a United States citizen or resident. In the case of a contract covering the joint lives of 2 individuals, references to an insured include both of the individuals."]
  -- CA:17132.5@RTC17132.5.20101412
  | .stateLife =>
    ["Section 101 of the Internal Revenue Code, relating to certain death benefits, is modified as follows:",
     "(a) Section 101(h) of the Internal Revenue Code, relating to survivor benefits attributable to service by a public safety officer who is killed in the line of duty, is modified to apply to amounts received in taxable years beginning after December 31, 1996, with respect to individuals dying after December 31, 1996.",
     "(b) (1) Section 101 of the Internal Revenue Code, as modified by subdivision (a) is modified to additionally provide that Section 101(h) of the Internal Revenue Code shall not apply to survivor benefits attributable to service by a public safety officer who is killed in the line of duty with respect to deaths occurring before December 31, 1996, that would otherwise be eligible for exclusion pursuant to Section 101(h) of the Internal Revenue Code, as modified by Public Law 107-15.",
     "(2) The amendments made to this section by Chapter 691 of the Statutes of 2005 shall apply to amounts paid after December 31, 2001, with respect to deaths occurring on or before December 31, 1996.",
     "(c) (1) Section 101 of the Internal Revenue Code, as modified by subdivision (b), is modified to additionally provide that Section 101(i) of the Internal Revenue Code shall apply to any astronaut whose death occurs in the line of duty.",
     "(2) The amendments made to this section by Chapter 552 of the Statutes of 2004 shall apply to amounts received in taxable years beginning after December 31, 2002, with respect to deaths occurring after that date.",
     "(d) Section 101(j) of the Internal Revenue Code, relating to the treatment of certain employer-owned life insurance contracts, shall apply in accordance with the provisions of Section 863 of the Pension Protection Act of 2006 (Public Law 109-280), relating to effective dates, except that the phrase “January 1, 2010,” shall be substituted for “the date of the enactment of this Act” contained therein."]
  -- CA:24305@RTC24305.20101465
  | .companyLife =>
    ["(a) Except as provided in subdivisions (b) and (c), amounts received under life insurance policies and contracts paid by reason of the death of the insured but if such amounts are held by the insurer under an agreement to pay interest thereon, the interest payments shall be included in gross income.",
     "(b) Proceeds of flexible premium contracts payable by reason of death shall be excluded from gross income only in accordance with the provisions of Section 101(f) of the Internal Revenue Code.",
     "(c) (1) In the case of an employer-owned life insurance contract, any amount received by reason of death of an insured shall be excluded from gross income only in accordance with the provisions of Section 101(j) of the Internal Revenue Code.",
     "(2) Section 101(j) of the Internal Revenue Code, relating to treatment of certain employer-owned life insurance contracts, shall apply in accordance with the provisions of Section 863(d) of the Pension Protection Act of 2006 (Public Law 109-280), relating to effective dates, except that the phrase “January 1, 2010,” shall be substituted for “the date of the enactment of this Act” contained therein."]
  -- CA:24302@RTC24302.19631028
  | .companyBasis =>
    ["Amounts received other than amounts paid by reason of the death of the insured under life insurance, endowment or annuity contracts, either during the term or at maturity or upon surrender of the contract, equal to the total amount of premiums paid thereon. In the case of a transfer for a valuable consideration by assignment or otherwise, of a life insurance, endowment or annuity contract or any interest therein, only the actual value of such consideration and the amount of the premiums and other sums subsequently paid by the transferee shall be excluded from gross income under Section 24305 or this section. The preceding sentence shall not apply in the case of such a transfer if such contract or interest therein has a basis for determining gain or loss in the hands of a transferee determined in whole or in part by reference to such basis of such contract or interest therein in the hands of the transferor or to a corporation in which the insured is a shareholder or officer."]
  -- US:6039I
  | .employeeContract =>
    ["Every applicable policyholder owning 1 or more employer-owned life insurance contracts issued after the date of the enactment of this section shall file a return (at such time and in such manner as the Secretary shall by regulations prescribe) showing for each year such contracts are owned—",
     "the number of employees of the applicable policyholder at the end of the year,",
     "the number of such employees insured under such contracts at the end of the year,",
     "the total amount of insurance in force at the end of the year under such contracts,",
     "the name, address, and taxpayer identification number of the applicable policyholder and the type of business in which the policyholder is engaged, and",
     "that the applicable policyholder has a valid consent for each insured employee (or, if all such consents are not obtained, the number of insured employees for whom such consent was not obtained).",
     "Each applicable policyholder owning 1 or more employer-owned life insurance contracts during any year shall keep such records as may be necessary for purposes of determining whether the requirements of this section and section 101(j) are met.",
     "Any term used in this section which is used in section 101(j) shall have the same meaning given such term by section 101(j)."]
  -- US:6050Y
  | .information =>
    ["Every person who acquires a life insurance contract or any interest in a life insurance contract in a reportable policy sale during any taxable year shall make a return for such taxable year (at such time and in such manner as the Secretary shall prescribe) setting forth—",
     "the name, address, and TIN of such person,",
     "the name, address, and TIN of each recipient of payment in the reportable policy sale,",
     "the date of such sale,",
     "the name of the issuer of the life insurance contract sold and the policy number of such contract, and",
     "the amount of each payment.",
     "Every person required to make a return under this subsection shall furnish to each person whose name is required to be set forth in such return a written statement showing—",
     "the name, address, and phone number of the information contact of the person required to make such return, and",
     "the information required to be shown on such return with respect to such person, except that in the case of an issuer of a life insurance contract, such statement is not required to include the information specified in paragraph (1)(E).",
     "Upon receipt of the statement required under subsection (a)(2) or upon notice of a transfer of a life insurance contract to a foreign person, each issuer of a life insurance contract shall make a return (at such time and in such manner as the Secretary shall prescribe) setting forth—",
     "the name, address, and TIN of the seller who transfers any interest in such contract in such sale,",
     "the investment in the contract (as defined in section 72(e)(6)) with respect to such seller, and",
     "the policy number of such contract.",
     "Every person required to make a return under this subsection shall furnish to each person whose name is required to be set forth in such return a written statement showing—",
     "the name, address, and phone number of the information contact of the person required to make such return, and",
     "the information required to be shown on such return with respect to each seller whose name is required to be set forth in such return.",
     "Every person who makes a payment of reportable death benefits during any taxable year shall make a return for such taxable year (at such time and in such manner as the Secretary shall prescribe) setting forth—",
     "the name, address, and TIN of the person making such payment,",
     "the name, address, and TIN of each recipient of such payment,",
     "the date of each such payment,",
     "the gross amount of each such payment, and",
     "such person’s estimate of the investment in the contract (as defined in section 72(e)(6)) with respect to the buyer.",
     "Every person required to make a return under this subsection shall furnish to each person whose name is required to be set forth in such return a written statement showing—",
     "the name, address, and phone number of the information contact of the person required to make such return, and",
     "the information required to be shown on such return with respect to each recipient of payment whose name is required to be set forth in such return.",
     "For purposes of this section:",
     "The term “payment” means, with respect to any reportable policy sale, the amount of cash and the fair market value of any consideration transferred in the sale.",
     "The term “reportable policy sale” has the meaning given such term in section 101(a)(3)(B).",
     "The term “issuer” means any life insurance company that bears the risk with respect to a life insurance contract on the date any return or statement is required to be made under this section.",
     "The term “reportable death benefits” means amounts paid by reason of the death of the insured under a life insurance contract that has been transferred in a reportable policy sale."]
  -- CA:23400@RTC23400.202523176
  | .dateLaw =>
    ["(a) For the purpose of this chapter, Part VI of Subchapter A of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to alternative minimum tax, shall apply as it read on January 1, 2015, except as otherwise provided.",
     "(b) A corporation electing under Chapter 4.5 (commencing with Section 23800) to be treated as an “S corporation” shall not be subject to the tax imposed by this chapter."]
  -- CA:23455.5@RTC23455.5.199832264
  | .smallRule =>
    ["Section 55(e) of the Internal Revenue Code, relating to exemption for small corporations, shall not apply."]
  -- CA:23456@RTC23456.202523179
  | .adjustedEarnings =>
    ["For purposes of this part, Section 56 of the Internal Revenue Code is modified as follows:",
     "(a) (1) Section 56(a)(2) of the Internal Revenue Code, relating to mining exploration and development costs, shall apply only to expenses incurred during taxable years beginning on or after January 1, 1988.",
     "(2) Section 56(a)(5) of the Internal Revenue Code, relating to pollution control facilities, shall apply only to amounts allowable as a deduction under Section 24372.3.",
     "(b) For purposes of applying Section 56(d) of the Internal Revenue Code, all references to “December 31, 1986,” are modified to read “December 31, 1987,” and all references to “January 1, 1987,” are modified to read “January 1, 1988.”",
     "(c) Section 56(d)(1) of the Internal Revenue Code is modified to include the provisions of Section 25108.",
     "(d) Section 56(g) of the Internal Revenue Code, relating to adjustments based on adjusted current earnings, is modified to provide that for corporations whose income is determined under Chapter 17 (commencing with Section 25101), adjusted current earnings shall be allocated and apportioned in the same manner as net income is allocated and apportioned for purposes of the regular tax. In addition, each of the following shall apply:",
     "(1) Sections 56(g)(1)(A) and 56(g)(3) of the Internal Revenue Code are modified to provide that the term “adjusted current earnings” means the sum of the adjusted current earnings of that corporation apportionable to this state and the adjusted current earnings allocable to this state.",
     "(2) Section 56(g)(1)(B) of the Internal Revenue Code is modified to provide that the term “alternative minimum taxable income” means the sum of the alternative minimum taxable income of that corporation apportionable to this state and the alternative minimum taxable income allocable to this state.",
     "(e) Section 56(g)(4)(A) of the Internal Revenue Code is modified to provide the following:",
     "(1) In the case of any property placed in service on or after January 1, 1981, and prior to January 1, 1987, other than residential rental property for which an election was made under former Section 24349.5, the amount allowable as depreciation or amortization with respect to that property shall be the same amount that would have been allowable for the taxable year had the taxpayer depreciated the property under the straight line method for each taxable year of the useful life (determined without regard to Section 24354.2) for which the taxpayer has held the property.",
     "(2) In the case of any property placed in service on or after January 1, 1987, and prior to January 1, 1990, other than residential rental property for which an election was made under former Section 24349.5, the amount allowable as depreciation or amortization with respect to that property shall be determined by each of the following:",
     "(A) Taking into account the adjusted basis of that property (as determined for purposes of computing alternative minimum taxable income) as of the close of the last taxable year beginning before January 1, 1990.",
     "(B) Using the straight line method over the remainder of the recovery period applicable to that property under the alternative system of Section 168(g) of the Internal Revenue Code.",
     "(3) The amendments made to paragraph (2) by the act adding this paragraph shall apply to taxable years beginning on or after January 1, 1990.",
     "(4) The last sentence of Section 56(g)(4)(A)(i) of the Internal Revenue Code, shall not apply to taxable years beginning before January 1, 1998.",
     "(f) (1) Section 56(g)(4)(C) of the Internal Revenue Code, relating to disallowance of items not deductible in computing earnings and profits, shall be modified as follows:",
     "(A) (i) A deduction shall be allowed for amounts allowable as a deduction for purposes of the regular tax under Sections 24402, 24410, 24411, and 25106.",
     "(ii) For each taxable year beginning on or after January 1, 1990, a deduction shall be allowed for amounts allowable as a deduction to a credit union for purposes of the regular tax under Section 24405.",
     "(B) Section 56(g)(4)(C)(ii) of the Internal Revenue Code, relating to special rule for certain dividends, shall not be applicable.",
     "(C) Section 56(g)(4)(C)(iii) of the Internal Revenue Code, relating to treatment of taxes on dividends from 936 corporations, shall not be applicable.",
     "(D) Section 56(g)(4)(C)(iv) of the Internal Revenue Code, relating to special rule for certain dividends received by certain cooperatives, shall not be applicable.",
     "(2) Section 56(g)(4)(D)(ii) of the Internal Revenue Code is modified to specify that Sections 24364 and 24407 shall not apply to expenditures paid or incurred in taxable years beginning on or after January 1, 1990.",
     "(3) With respect to corporations that are not subject to the tax imposed under Chapter 2 (commencing with Section 23101), the amount of interest income included in the adjusted current earnings shall not exceed the amount of interest income included for purposes of the regular tax.",
     "(4) Appropriate adjustments shall be made to limit deductions from adjusted current earnings for interest expense in accordance with the provisions of Sections 24344 and 24425."]
  -- US:102
  | .excludedGift =>
    ["Gross income does not include the value of property acquired by gift, bequest, devise, or inheritance.",
     "Subsection (a) shall not exclude from gross income—",
     "the income from any property referred to in subsection (a); or",
     "where the gift, bequest, devise, or inheritance is of income from property, the amount of such income.",
     "Where, under the terms of the gift, bequest, devise, or inheritance, the payment, crediting, or distribution thereof is to be made at intervals, then, to the extent that it is paid or credited or to be distributed out of income from property, it shall be treated for purposes of paragraph (2) as a gift, bequest, devise, or inheritance of income from property. Any amount included in the gross income of a beneficiary under subchapter J shall be treated for purposes of paragraph (2) as a gift, bequest, devise, or inheritance of income from property.",
     "Subsection (a) shall not exclude from gross income any amount transferred by or for an employer to, or for the benefit of, an employee.",
     "For provisions excluding certain employee achievement awards from gross income, see section 74(c). For provisions excluding certain de minimis fringes from gross income, see section 132(e)."]
  -- US:104
  | .compensation =>
    ["Except in the case of amounts attributable to (and not in excess of) deductions allowed under section 213 (relating to medical, etc., expenses) for any prior taxable year, gross income does not include—",
     "amounts received under workmen’s compensation acts as compensation for personal injuries or sickness;",
     "the amount of any damages (other than punitive damages) received (whether by suit or agreement and whether as lump sums or as periodic payments) on account of personal physical injuries or physical sickness;",
     "amounts received through accident or health insurance (or through an arrangement having the effect of accident or health insurance) for personal injuries or sickness (other than amounts received by an employee, to the extent such amounts (A) are attributable to contributions by the employer which were not includible in the gross income of the employee, or (B) are paid by the employer);",
     "amounts received as a pension, annuity, or similar allowance for personal injuries or sickness resulting from active service in the armed forces of any country or in the Coast and Geodetic Survey or the Public Health Service, or as a disability annuity payable under the provisions of section 808 of the Foreign Service Act of 1980;",
     "amounts received by an individual as disability income attributable to injuries incurred as a direct result of a terroristic or military action (as defined in section 692(c)(2)); and",
     "amounts received pursuant to—",
     "section 1201 of the Omnibus Crime Control and Safe Streets Act of 1968 ( 42 U.S.C. 3796 ); 1 1 See References in Text note below. or",
     "a program established under the laws of any State which provides monetary compensation for surviving dependents of a public safety officer who has died as the direct and proximate result of a personal injury sustained in the line of duty,",
     "except that subparagraph (B) shall not apply to any amounts that would have been payable if death of the public safety officer had occurred other than as the direct and proximate result of a personal injury sustained in the line of duty.",
     "For purposes of paragraph (3), in the case of an individual who is, or has been, an employee within the meaning of section 401(c)(1) (relating to self-employed individuals), contributions made on behalf of such individual while he was such an employee to a trust described in section 401(a) which is exempt from tax under section 501(a), or under a plan described in section 403(a), shall, to the extent allowed as deductions under section 404, be treated as contributions by the employer which were not includible in the gross income of the employee. For purposes of paragraph (2), emotional distress shall not be treated as a physical injury or physical sickness. The preceding sentence shall not apply to an amount of damages not in excess of the amount paid for medical care (described in subparagraph (A) or (B) of section 213(d)(1)) attributable to emotional distress.",
     "Subsection (a)(4) shall not apply in the case of any individual who is not described in paragraph (2).",
     "An individual is described in this paragraph if—",
     "on or before September 24, 1975 , he was entitled to receive any amount described in subsection (a)(4),",
     "on September 24, 1975 , he was a member of any organization (or reserve component thereof) referred to in subsection (a)(4) or under a binding written commitment to become such a member,",
     "he receives an amount described in subsection (a)(4) by reason of a combat-related injury, or",
     "on application therefor, he would be entitled to receive disability compensation from the Department of Veterans Affairs.",
     "For purposes of this subsection, the term “combat-related injury” means personal injury or sickness—",
     "which is incurred—",
     "as a direct result of armed conflict,",
     "while engaged in extrahazardous service, or",
     "under conditions simulating war; or",
     "which is caused by an instrumentality of war.",
     "In the case of an individual who is not described in subparagraph (A) or (B) of paragraph (2), except as provided in paragraph (4), the only amounts taken into account under subsection (a)(4) shall be the amounts which he receives by reason of a combat-related injury.",
     "In the case of any individual described in paragraph (2), the amounts excludable under subsection (a)(4) for any period with respect to any individual shall not be less than the maximum amount which such individual, on application therefor, would be entitled to receive as disability compensation from the Veterans’ Administration.",
     "The phrase “(other than punitive damages)” shall not apply to punitive damages awarded in a civil action—",
     "which is a wrongful death action, and",
     "with respect to which applicable State law (as in effect on September 13, 1995 and without regard to any modification after such date) provides, or has been construed to provide by a court of competent jurisdiction pursuant to a decision issued on or before September 13, 1995 , that only punitive damages may be awarded in such an action.",
     "This subsection shall cease to apply to any civil action filed on or after the first date on which the applicable State law ceases to provide (or is no longer construed to provide) the treatment described in paragraph (2).",
     "For exclusion from employee’s gross income of employer contributions to accident and health plans, see section 106.",
     "For exclusion of part of disability retirement pay from the application of subsection (a)(4) of this section, see section 1403 of title 10 , United States Code (relating to career compensation laws)."]
  -- US:111
  | .priorBenefits =>
    ["Gross income does not include income attributable to the recovery during the taxable year of any amount deducted in any prior taxable year to the extent such amount did not reduce the amount of tax imposed by this chapter.",
     "If—",
     "a credit was allowable with respect to any amount for any prior taxable year, and",
     "during the taxable year there is a downward price adjustment or similar adjustment,",
     "the tax imposed by this chapter for the taxable year shall be increased by the amount of the credit attributable to the adjustment.",
     "Paragraph (1) shall not apply to the extent that the credit allowable for the recovered amount did not reduce the amount of tax imposed by this chapter.",
     "This subsection shall not apply with respect to the credit determined under section 46 and the foreign tax credit.",
     "For purposes of this section, an increase in a carryover which has not expired before the beginning of the taxable year in which the recovery or adjustment takes place shall be treated as reducing tax imposed by this chapter.",
     "In applying subsection (a) for the purpose of determining the accumulated earnings tax under section 531 or the tax under section 541 (relating to personal holding companies)—",
     "any excluded amount under subsection (a) allowed for the purposes of this subtitle (other than section 531 or section 541) shall be allowed whether or not such amount resulted in a reduction of the tax under section 531 or the tax under section 541 for the prior taxable year; and",
     "where any excluded amount under subsection (a) was not allowable as a deduction for the prior taxable year for purposes of this subtitle other than of section 531 or section 541 but was allowable for the same taxable year under section 531 or section 541, then such excluded amount shall be allowable if it did not result in a reduction of the tax under section 531 or the tax under section 541."]
  -- CA:17142@RTC17142.198814655
  | .stateBenefits =>
    ["Sections 111(b) and 111(c) of the Internal Revenue Code, relating to credits and treatment of credit carryovers, shall be applicable with respect to credits allowable under this part."]
  -- CA:24310@RTC24310.199111758
  | .companyRecovery =>
    ["(a) Section 111 of the Internal Revenue Code, relating to recovery of tax benefit items, shall apply, except as otherwise provided.",
     "(b) Sections 111(b) and 111(c) of the Internal Revenue Code, relating to credits and treatment of credit carryovers, shall be applicable with respect to credits allowable under this part."]
  -- CA:17139.5@RTC17139.5.2000312
  | .returnedFee =>
    ["For taxpayers who were not allowed to deduct the vehicle smog impact fee imposed by Section 6262 when paid or incurred, any interest paid by this state in conjunction with the refund of the smog impact fee shall be excluded from gross income."]
  -- US:130
  | .fixedInstallments =>
    ["Any amount received for agreeing to a qualified assignment shall not be included in gross income to the extent that such amount does not exceed the aggregate cost of any qualified funding assets.",
     "In the case of any qualified funding asset—",
     "the basis of such asset shall be reduced by the amount excluded from gross income under subsection (a) by reason of the purchase of such asset, and",
     "any gain recognized on a disposition of such asset shall be treated as ordinary income.",
     "For purposes of this section, the term “qualified assignment” means any assignment of a liability to make periodic payments as damages (whether by suit or agreement), or as compensation under any workmen’s compensation act, on account of personal injury or sickness (in a case involving physical injury or physical sickness)—",
     "if the assignee assumes such liability from a person who is a party to the suit or agreement, or the workmen’s compensation claim, and",
     "if—",
     "such periodic payments are fixed and determinable as to amount and time of payment,",
     "such periodic payments cannot be accelerated, deferred, increased, or decreased by the recipient of such payments,",
     "the assignee’s obligation on account of the personal injuries or sickness is no greater than the obligation of the person who assigned the liability, and",
     "such periodic payments are excludable from the gross income of the recipient under paragraph (1) or (2) of section 104(a).",
     "The determination for purposes of this chapter of when the recipient is treated as having received any payment with respect to which there has been a qualified assignment shall be made without regard to any provision of such assignment which grants the recipient rights as a creditor greater than those of a general creditor.",
     "For purposes of this section, the term “qualified funding asset” means any annuity contract issued by a company licensed to do business as an insurance company under the laws of any State, or any obligation of the United States, if—",
     "such annuity contract or obligation is used by the assignee to fund periodic payments under any qualified assignment,",
     "the periods of the payments under the annuity contract or obligation are reasonably related to the periodic payments under the qualified assignment, and the amount of any such payment under the contract or obligation does not exceed the periodic payment to which it relates,",
     "such annuity contract or obligation is designated by the taxpayer (in such manner as the Secretary shall by regulations prescribe) as being taken into account under this section with respect to such qualified assignment, and",
     "such annuity contract or obligation is purchased by the taxpayer not more than 60 days before the date of the qualified assignment and not later than 60 days after the date of such assignment."]
  -- US:131
  | .fosterCare =>
    ["Gross income shall not include amounts received by a foster care provider during the taxable year as qualified foster care payments.",
     "For purposes of this section—",
     "The term “qualified foster care payment” means any payment made pursuant to a foster care program of a State or political subdivision thereof—",
     "which is paid by—",
     "a State or political subdivision thereof, or",
     "a qualified foster care placement agency, and",
     "which is—",
     "paid to the foster care provider for caring for a qualified foster individual in the foster care provider’s home, or",
     "a difficulty of care payment.",
     "The term “qualified foster individual” means any individual who is living in a foster family home in which such individual was placed by—",
     "an agency of a State or political subdivision thereof, or",
     "a qualified foster care placement agency.",
     "The term “qualified foster care placement agency” means any placement agency which is licensed or certified by—",
     "a State or political subdivision thereof, or",
     "an entity designated by a State or political subdivision thereof,",
     "for the foster care program of such State or political subdivision to make foster care payments to providers of foster care.",
     "In the case of any foster home in which there is a qualified foster care individual who has attained age 19, foster care payments (other than difficulty of care payments) for any period to which such payments relate shall not be excludable from gross income under subsection (a) to the extent such payments are made for more than 5 such qualified foster individuals.",
     "For purposes of this section—",
     "The term “difficulty of care payments” means payments to individuals which are not described in subsection (b)(1)(B)(i), and which—",
     "are compensation for providing the additional care of a qualified foster individual which is—",
     "required by reason of a physical, mental, or emotional handicap of such individual with respect to which the State has determined that there is a need for additional compensation, and",
     "provided in the home of the foster care provider, and",
     "are designated by the payor as compensation described in subparagraph (A).",
     "In the case of any foster home, difficulty of care payments for any period to which such payments relate shall not be excludable from gross income under subsection (a) to the extent such payments are made for more than—",
     "10 qualified foster individuals who have not attained age 19, and",
     "5 qualified foster individuals not described in subparagraph (A)."]
  -- US:138
  | .medicare =>
    ["Gross income shall not include any payment to the Medicare Advantage MSA of an individual by the Secretary of Health and Human Services under part C of title XVIII of the Social Security Act.",
     "For purposes of this section, the term “Medicare Advantage MSA” means an Archer MSA (as defined in section 220(d))—",
     "which is designated as a Medicare Advantage MSA,",
     "with respect to which no contribution may be made other than—",
     "a contribution made by the Secretary of Health and Human Services pursuant to part C of title XVIII of the Social Security Act, or",
     "a trustee-to-trustee transfer described in subsection (c)(4),",
     "the governing instrument of which provides that trustee-to-trustee transfers described in subsection (c)(4) may be made to and from such account, and",
     "which is established in connection with an MSA plan described in section 1859(b)(3) of the Social Security Act.",
     "In applying section 220 to a Medicare Advantage MSA—",
     "qualified medical expenses shall not include amounts paid for medical care for any individual other than the account holder, and",
     "section 220(d)(2)(C) shall not apply.",
     "The tax imposed by this chapter for any taxable year in which there is a payment or distribution from a Medicare Advantage MSA which is not used exclusively to pay the qualified medical expenses of the account holder shall be increased by 50 percent of the excess (if any) of—",
     "the amount of such payment or distribution, over",
     "the excess (if any) of—",
     "the fair market value of the assets in such MSA as of the close of the calendar year preceding the calendar year in which the taxable year begins, over",
     "an amount equal to 60 percent of the deductible under the Medicare Advantage MSA plan covering the account holder as of January 1 of the calendar year in which the taxable year begins.",
     "Section 220(f)(4) shall not apply to any payment or distribution from a Medicare Advantage MSA.",
     "Subparagraph (A) shall not apply if the payment or distribution is made on or after the date the account holder—",
     "becomes disabled within the meaning of section 72(m)(7), or",
     "dies.",
     "For purposes of subparagraph (A)—",
     "all Medicare Advantage MSAs of the account holder shall be treated as 1 account,",
     "all payments and distributions not used exclusively to pay the qualified medical expenses of the account holder during any taxable year shall be treated as 1 distribution, and",
     "any distribution of property shall be taken into account at its fair market value on the date of the distribution.",
     "Section 220(f)(2) and paragraph (2) of this subsection shall not apply to any payment or distribution from a Medicare Advantage MSA to the Secretary of Health and Human Services of an erroneous contribution to such MSA and of the net income attributable to such contribution.",
     "Section 220(f)(2) and paragraph (2) of this subsection shall not apply to any trustee-to-trustee transfer from a Medicare Advantage MSA of an account holder to another Medicare Advantage MSA of such account holder.",
     "In applying section 220(f)(8)(A) to an account which was a Medicare Advantage MSA of a decedent, the rules of section 220(f) shall apply in lieu of the rules of subsection (c) of this section with respect to the spouse as the account holder of such Medicare Advantage MSA.",
     "In the case of a Medicare Advantage MSA, the report under section 220(h)—",
     "shall include the fair market value of the assets in such Medicare Advantage MSA as of the close of each calendar year, and",
     "shall be furnished to the account holder—",
     "not later than January 31 of the calendar year following the calendar year to which such reports relate, and",
     "in such manner as the Secretary prescribes in such regulations.",
     "Subsection (i) of section 220 shall not apply to an individual with respect to a Medicare Advantage MSA, and Medicare Advantage MSAs shall not be taken into account in determining whether the numerical limitations under section 220(j) are exceeded."]
  -- US:139A
  | .partD =>
    ["Gross income shall not include any special subsidy payment received under section 1860D–22 of the Social Security Act."]
  -- US:139H
  | .seized =>
    ["Gross income shall not include any interest received from the Federal Government in connection with an action to recover property seized by the Internal Revenue Service pursuant to section 5317(c)(2) of title 31 , United States Code, by reason of a claimed violation of section 5324 of such title."]
  -- US:139I
  | .arpa =>
    ["In the case of an assistance eligible individual (as defined in subsection (a)(3) of section 9501 of the American Rescue Plan Act of 2021), gross income does not include any premium assistance provided under subsection (a)(1) of such section."]
  -- CA:17131.4@RTC17131.4.202523116
  | .employer =>
    ["(a) Section 106(d) of the Internal Revenue Code, relating to contributions to health savings accounts, shall not apply.",
     "(b) Section 106(g) of the Internal Revenue Code, relating to qualified small employer health reimbursement arrangement, shall not apply."]
  -- CA:17131.5@RTC17131.5.20056917.6
  | .deferred =>
    ["Section 125(d)(2)(D) of the Internal Revenue Code, relating to the exception for health savings accounts, shall not apply."]
  -- CA:17139.6@RTC17139.6.200569112
  | .pharmacy =>
    ["Section 139A of the Internal Revenue Code, relating to federal subsidies for prescription drug plans, shall not apply."]
  -- CA:17131.11@RTC17131.11.202523118
  | .train =>
    ["Section 4 of the Federal Disaster Tax Relief Act of 2023 (Public Law 118-148), relating to East Palestine disaster relief payments, shall not apply."]
  -- CA:17158.4@RTC17158.4.202523125
  | .plant =>
    ["Section 343 of the Protecting Americans from Tax Hikes Act of 2015 (Public Law 114-113), relating to exclusion from gross income of certain coal power grants to non-corporate taxpayers, shall not apply."]
  -- US:107
  | .room =>
    ["In the case of a minister of the gospel, gross income does not include—",
     "the rental value of a home furnished to him as part of his compensation; or",
     "the rental allowance paid to him as part of his compensation, to the extent used by him to rent or provide a home and to the extent such allowance does not exceed the fair rental value of the home, including furnishings and appurtenances such as a garage, plus the cost of utilities."]
  -- CA:17131.6@RTC17131.6.20056918
  | .stateRoom =>
    ["Section 107 of the Internal Revenue Code is modified by substituting in paragraph (2) the phrase “the rental allowance paid to him or her as part of his or her compensation, to the extent used by him or her to rent or provide a home” in lieu of the phrase “the rental allowance paid to him as part of his compensation, to the extent used by him to rent or provide a home and to the extent such allowance does not exceed the fair rental value of the home, including furnishings and appurtenances such as a garage, plus the cost of utilities” contained therein."]
  -- US:1402
  | .ministrations =>
    ["The term “net earnings from self-employment” means the gross income derived by an individual from any trade or business carried on by such individual, less the deductions allowed by this subtitle which are attributable to such trade or business, plus his distributive share (whether or not distributed) of income or loss described in section 702(a)(8) from any trade or business carried on by a partnership of which he is a member; except that in computing such gross income and deductions and such distributive share of partnership ordinary income or loss—",
     "there shall be excluded rentals from real estate and from personal property leased with the real estate (including such rentals paid in crop shares, and including payments under section 1233(a)(2) of the Food Security Act of 1985 ( 16 U.S.C. 3833(a)(2) ) to individuals receiving benefits under section 202 or 223 of the Social Security Act) together with the deductions attributable thereto, unless such rentals are received in the course of a trade or business as a real estate dealer; except that the preceding provisions of this paragraph shall not apply to any income derived by the owner or tenant of land if (A) such income is derived under an arrangement, between the owner or tenant and another individual, which provides that such other individual shall produce agricultural or horticultural commodities (including livestock, bees, poultry, and fur-bearing animals and wildlife) on such land, and that there shall be material participation by the owner or tenant (as determined without regard to any activities of an agent of such owner or tenant) in the production or the management of the production of such agricultural or horticultural commodities, and (B) there is material participation by the owner or tenant (as determined without regard to any activities of an agent of such owner or tenant) with respect to any such agricultural or horticultural commodity;",
     "there shall be excluded dividends on any share of stock, and interest on any bond, debenture, note, or certificate, or other evidence of indebtedness, issued with interest coupons or in registered form by any corporation (including one issued by a government or political subdivision thereof), unless such dividends and interest are received in the course of a trade or business as a dealer in stocks or securities;",
     "there shall be excluded any gain or loss—",
     "which is considered as gain or loss from the sale or exchange of a capital asset,",
     "from the cutting of timber, or the disposal of timber, coal, or iron ore, if section 631 applies to such gain or loss, or",
     "from the sale, exchange, involuntary conversion, or other disposition of property if such property is neither—",
     "stock in trade or other property of a kind which would properly be includible in inventory if on hand at the close of the taxable year, nor",
     "property held primarily for sale to customers in the ordinary course of the trade or business;",
     "the deduction for net operating losses provided in section 172 shall not be allowed;",
     "if—",
     "any of the income derived from a trade or business (other than a trade or business carried on by a partnership) is community income under community property laws applicable to such income, the gross income and deductions attributable to such trade or business shall be treated as the gross income and deductions of the spouse carrying on such trade or business or, if such trade or business is jointly operated, treated as the gross income and deductions of each spouse on the basis of their respective distributive share of the gross income and deductions; and",
     "any portion of a partner’s distributive share of the ordinary income or loss from a trade or business carried on by a partnership is community income or loss under the community property laws applicable to such share, all of such distributive share shall be included in computing the net earnings from self-employment of such partner, and no part of such share shall be taken into account in computing the net earnings from self-employment of the spouse of such partner;",
     "a resident of Puerto Rico shall compute his net earnings from self-employment in the same manner as a citizen of the United States but without regard to section 933;",
     "the deduction for personal exemptions provided in section 151 shall not be allowed;",
     "an individual who is a duly ordained, commissioned, or licensed minister of a church or a member of a religious order shall compute his net earnings from self-employment derived from the performance of service described in subsection (c)(4) without regard to section 107 (relating to rental value of parsonages), section 119 (relating to meals and lodging furnished for the convenience of the employer), and section 911 (relating to citizens or residents of the United States living abroad), but shall not include in such net earnings from self-employment the rental value of any parsonage or any parsonage allowance (whether or not excludable under section 107) provided after the individual retires, or any other retirement benefit received by such individual from a church plan (as defined in section 414(e)) after the individual retires;",
     "the exclusion from gross income provided by section 931 shall not apply;",
     "there shall be excluded amounts received by a partner pursuant to a written plan of the partnership, which meets such requirements as are prescribed by the Secretary, and which provides for payments on account of retirement, on a periodic basis, to partners generally or to a class or classes of partners, such payments to continue at least until such partner’s death, if—",
     "such partner rendered no services with respect to any trade or business carried on by such partnership (or its successors) during the taxable year of such partnership (or its successors), ending within or with his taxable year, in which such amounts were received, and",
     "no obligation exists (as of the close of the partnership’s taxable year referred to in subparagraph (A)) from the other partners to such partner except with respect to retirement payments under such plan, and",
     "such partner’s share, if any, of the capital of the partnership has been paid to him in full before the close of the partnership’s taxable year referred to in subparagraph (A);",
     "the exclusion from gross income provided by section 911(a)(1) shall not apply;",
     "in lieu of the deduction provided by section 164(f) (relating to deduction for one-half of self-employment taxes), there shall be allowed a deduction equal to the product of—",
     "the taxpayer’s net earnings from self-employment for the taxable year (determined without regard to this paragraph), and",
     "one-half of the sum of the rates imposed by subsections (a) and (b) of section 1401 for such year (determined without regard to the rate imposed under paragraph (2) of section 1401(b));",
     "there shall be excluded the distributive share of any item of income or loss of a limited partner, as such, other than guaranteed payments described in section 707(c) to that partner for services actually rendered to or on behalf of the partnership to the extent that those payments are established to be in the nature of remuneration for those services;",
     "in the case of church employee income, the special rules of subsection (j)(1) shall apply;",
     "in the case of a member of an Indian tribe, the special rules of section 7873 (relating to income derived by Indians from exercise of fishing rights) shall apply;",
     "the deduction provided by section 199 1 1 See References in Text note below. shall not be allowed; and",
     "notwithstanding the preceding provisions of this subsection, each spouse’s share of income or loss from a qualified joint venture shall be taken into account as provided in section 761(f) in determining net earnings from self-employment of such spouse.",
     "If the taxable year of a partner is different from that of the partnership, the distributive share which he is required to include in computing his net earnings from self-employment shall be based on the ordinary income or loss of the partnership for any taxable year of the partnership ending within or with his taxable year. In the case of any trade or business which is carried on by an individual or by a partnership and in which, if such trade or business were carried on exclusively by employees, the major portion of the services would constitute agricultural labor as defined in section 3121(g)—",
     "in the case of an individual, if the gross income derived by him from such trade or business is not more than the upper limit, the net earnings from self-employment derived by him from such trade or business may, at his option, be deemed to be 66⅔ percent of such gross income; or",
     "in the case of an individual, if the gross income derived by him from such trade or business is more than the upper limit and the net earnings from self-employment derived by him from such trade or business (computed under this subsection without regard to this sentence) are less than the lower limit, the net earnings from self-employment derived by him from such trade or business may, at his option, be deemed to be the lower limit; and",
     "in the case of a member of a partnership, if his distributive share of the gross income of the partnership derived from such trade or business (after such gross income has been reduced by the sum of all payments to which section 707(c) applies) is not more than the upper limit, his distributive share of income described in section 702(a)(8) derived from such trade or business may, at his option, be deemed to be an amount equal to 66⅔ percent of his distributive share of such gross income (after such gross income has been so reduced); or",
     "in the case of a member of a partnership, if his distributive share of the gross income of the partnership derived from such trade or business (after such gross income has been reduced by the sum of all payments to which section 707(c) applies) is more than the upper limit and his distributive share (whether or not distributed) of income described in section 702(a)(8) derived from such trade or business (computed under this subsection without regard to this sentence) is less than the lower limit, his distributive share of income described in section 702(a)(8) derived from such trade or business may, at his option, be deemed to be the lower limit.",
     "For purposes of the preceding sentence, gross income means—",
     "in the case of any such trade or business in which the income is computed under a cash receipts and disbursements method, the gross receipts from such trade or business reduced by the cost or other basis of property which was purchased and sold in carrying on such trade or business, adjusted (after such reduction) in accordance with the provisions of paragraphs (1) through (7) and paragraph (9) of this subsection; and",
     "in the case of any such trade or business in which the income is computed under an accrual method, the gross income from such trade or business, adjusted in accordance with the provisions of paragraphs (1) through (7) and paragraph (9) of this subsection;",
     "and, for purposes of such sentence, if an individual (including a member of a partnership) derives gross income from more than one such trade or business, such gross income (including his distributive share of the gross income of any partnership derived from any such trade or business) shall be deemed to have been derived from one trade or business.",
     "The preceding sentence and clauses (i) through (iv) of the second preceding sentence shall also apply in the case of any trade or business (other than a trade or business specified in such second preceding sentence) which is carried on by an individual who is self-employed on a regular basis as defined in subsection (h), or by a partnership of which an individual is a member on a regular basis as defined in subsection (h), but only if such individual’s net earnings from self-employment as determined without regard to this sentence in the taxable year are less than the lower limit and less than 66⅔ percent of the sum (in such taxable year) of such individual’s gross income derived from all trades or businesses carried on by him and his distributive share of the income or loss from all trades or businesses carried on by all the partnerships of which he is a member; except that this sentence shall not apply to more than 5 taxable years in the case of any individual, and in no case in which an individual elects to determine the amount of his net earnings from self-employment for a taxable year under the provisions of the two preceding sentences with respect to a trade or business to which the second preceding sentence applies and with respect to a trade or business to which this sentence applies shall such net earnings for such year exceed the lower limit.",
     "The term “self-employment income” means the net earnings from self-employment derived by an individual (other than a nonresident alien individual, except as provided by an agreement under section 233 of the Social Security Act) during any taxable year; except that such term shall not include—",
     "in the case of the tax imposed by section 1401(a), that part of the net earnings from self-employment which is in excess of (i) an amount equal to the contribution and benefit base (as determined under section 230 of the Social Security Act) which is effective for the calendar year in which such taxable year begins, minus (ii) the amount of the wages paid to such individual during such taxable years; or",
     "the net earnings from self-employment, if such net earnings for the taxable year are less than $400.",
     "For purposes of paragraph (1), the term “wages” (A) includes such remuneration paid to an employee for services included under an agreement entered into pursuant to the provisions of section 3121( l ) (relating to coverage of citizens of the United States who are employees of foreign affiliates of American employers), as would be wages under section 3121(a) if such services constituted employment under section 3121(b), and (B) includes compensation which is subject to the tax imposed by section 3201 or 3211. An individual who is not a citizen of the United States but who is a resident of the Commonwealth of Puerto Rico, the Virgin Islands, Guam, or American Samoa shall not, for purposes of this chapter be considered to be a nonresident alien individual. In the case of church employee income, the special rules of subsection (j)(2) shall apply for purposes of paragraph (2).",
     "The term “trade or business”, when used with reference to self-employment income or net earnings from self-employment, shall have the same meaning as when used in section 162 (relating to trade or business expenses), except that such term shall not include—",
     "the performance of the functions of a public office, other than the functions of a public office of a State or a political subdivision thereof with respect to fees received in any period in which the functions are performed in a position compensated solely on a fee basis and in which such functions are not covered under an agreement entered into by such State and the Commissioner of Social Security pursuant to section 218 of the Social Security Act;",
     "the performance of service by an individual as an employee, other than—",
     "service described in section 3121(b)(14)(B) performed by an individual who has attained the age of 18,",
     "service described in section 3121(b)(16),",
     "service described in section 3121(b)(11), (12), or (15) performed in the United States (as defined in section 3121(e)(2)) by a citizen of the United States, except service which constitutes “employment” under section 3121(y),",
     "service described in paragraph (4) of this subsection,",
     "service performed by an individual as an employee of a State or a political subdivision thereof in a position compensated solely on a fee basis with respect to fees received in any period in which such service is not covered under an agreement entered into by such State and the Commissioner of Social Security pursuant to section 218 of the Social Security Act,",
     "service described in section 3121(b) (20), and",
     "service described in section 3121(b)(8)(B);",
     "the performance of service by an individual as an employee or employee representative as defined in section 3231;",
     "the performance of service by a duly ordained, commissioned, or licensed minister of a church in the exercise of his ministry or by a member of a religious order in the exercise of duties required by such order;",
     "the performance of service by an individual in the exercise of his profession as a Christian Science practitioner; or",
     "the performance of service by an individual during the period for which an exemption under subsection (g) is effective with respect to him.",
     "The provisions of paragraph (4) or (5) shall not apply to service (other than service performed by a member of a religious order who has taken a vow of poverty as a member of such order) performed by an individual unless an exemption under subsection (e) is effective with respect to him.",
     "The term “employee” and the term “wages” shall have the same meaning as when used in chapter 21 (sec. 3101 and following, relating to Federal Insurance Contributions Act).",
     "Subject to paragraph (2), any individual who is (A) a duly ordained, commissioned, or licensed minister of a church or a member of a religious order (other than a member of a religious order who has taken a vow of poverty as a member of such order) or (B) a Christian Science practitioner, upon filing an application (in such form and manner, and with such official, as may be prescribed by regulations made under this chapter) together with a statement that either he is conscientiously opposed to, or because of religious principles he is opposed to, the acceptance (with respect to services performed by him as such minister, member, or practitioner) of any public insurance which makes payments in the event of death, disability, old age, or retirement or makes payments toward the cost of, or provides services for, medical care (including the benefits of any insurance system established by the Social Security Act) and, in the case of an individual described in subparagraph (A), that he has informed the ordaining, commissioning, or licensing body of the church or order that he is opposed to such insurance, shall receive an exemption from the tax imposed by this chapter with respect to services performed by him as such minister, member, or practitioner. Notwithstanding the preceding sentence, an exemption may not be granted to an individual under this subsection if he had filed an effective waiver certificate under this section as it was in effect before its amendment in 1967.",
     "The Secretary may approve an application for an exemption filed pursuant to paragraph (1) only if the Secretary has verified that the individual applying for the exemption is aware of the grounds on which the individual may receive an exemption pursuant to this subsection and that the individual seeks exemption on such grounds. The Secretary (or the Commissioner of Social Security under an agreement with the Secretary) shall make such verification by such means as prescribed in regulations.",
     "Any individual who desires to file an application pursuant to paragraph (1) must file such application on or before the due date of the return (including any extension thereof) for the second taxable year for which he has net earnings from self-employment (computed without regard to subsections (c)(4) and (c)(5)) of $400 or more, any part of which was derived from the performance of service described in subsection (c)(4) or (c)(5).",
     "An exemption received by an individual pursuant to this subsection shall be effective for the first taxable year for which he has net earnings from self-employment (computed without regard to subsections (c)(4) and (c)(5)) of $400 or more, any part of which was derived from the performance of service described in subsection (c)(4) or (c)(5), and for all succeeding taxable years. An exemption received pursuant to this subsection shall be irrevocable.",
     "In computing a partner’s net earnings from self-employment for his taxable year which ends as a result of his death (but only if such taxable year ends within, and not with, the taxable year of the partnership), there shall be included so much of the deceased partner’s distributive share of the partnership’s ordinary income or loss for the partnership taxable year as is not attributable to an interest in the partnership during any period beginning on or after the first day of the first calendar month following the month in which such partner died. For purposes of this subsection—",
     "in determining the portion of the distributive share which is attributable to any period specified in the preceding sentence, the ordinary income or loss of the partnership shall be treated as having been realized or sustained ratably over the partnership taxable year; and",
     "the term “deceased partner’s distributive share” includes the share of his estate or of any other person succeeding, by reason of his death, to rights with respect to his partnership interest.",
     "Any individual may file an application (in such form and manner, and with such official, as may be prescribed by regulations under this chapter) for an exemption from the tax imposed by this chapter if he is a member of a recognized religious sect or division thereof and is an adherent of established tenets or teachings of such sect or division by reason of which he is conscientiously opposed to acceptance of the benefits of any private or public insurance which makes payments in the event of death, disability, old-age, or retirement or makes payments toward the cost of, or provides services for, medical care (including the benefits of any insurance system established by the Social Security Act). Such exemption may be granted only if the application contains or is accompanied by—",
     "such evidence of such individual’s membership in, and adherence to the tenets or teachings of, the sect or division thereof as the Secretary may require for purposes of determining such individual’s compliance with the preceding sentence, and",
     "his waiver of all benefits and other payments under titles II and XVIII of the Social Security Act on the basis of his wages and self-employment income as well as all such benefits and other payments to him on the basis of the wages and self-employment income of any other person,",
     "and only if the Commissioner of Social Security finds that—",
     "such sect or division thereof has the established tenets or teachings referred to in the preceding sentence,",
     "it is the practice, and has been for a period of time which he deems to be substantial, for members of such sect or division thereof to make provision for their dependent members which in his judgment is reasonable in view of their general level of living, and",
     "such sect or division thereof has been in existence at all times since December 31, 1950 .",
     "An exemption may not be granted to any individual if any benefit or other payment referred to in subparagraph (B) became payable (or, but for section 203 or 222(b) of the Social Security Act, would have become payable) at or before the time of the filing of such waiver.",
     "An exemption granted to any individual pursuant to this subsection shall apply with respect to all taxable years beginning after December 31, 1950 , except that such exemption shall not apply for any taxable year—",
     "beginning (i) before the taxable year in which such individual first met the requirements of the first sentence of paragraph (1), or (ii) before the time as of which the Commissioner of Social Security finds that the sect or division thereof of which such individual is a member met the requirements of subparagraphs (C) and (D), or",
     "ending (i) after the time such individual ceases to meet the requirements of the first sentence of paragraph (1), or (ii) after the time as of which the Commissioner of Social Security finds that the sect or division thereof of which he is a member ceases to meet the requirements of subparagraph (C) or (D).",
     "This subsection shall apply with respect to services which are described in subparagraph (B) of section 3121(b)(8) (and are not described in subparagraph (A) of such section).",
     "An individual shall be deemed to be self-employed on a regular basis in a taxable year, or to be a member of a partnership on a regular basis in such year, if he had net earnings from self-employment, as defined in the first sentence of subsection (a), of not less than $400 in at least two of the three consecutive taxable years immediately preceding such taxable year from trades or businesses carried on by such individual or such partnership.",
     "Notwithstanding subsection (a)(3)(A), in determining the net earnings from self-employment of any options dealer or commodities dealer, there shall not be excluded any gain or loss (in the normal course of the taxpayer’s activity of dealing in or trading section 1256 contracts) from section 1256 contracts or property related to such contracts.",
     "For purposes of this subsection—",
     "The term “options dealer” has the meaning given such term by section 1256(g)(8).",
     "The term “commodities dealer” means a person who is actively engaged in trading section 1256 contracts and is registered with a domestic board of trade which is designated as a contract market by the Commodities Futures Trading Commission.",
     "The term “section 1256 contract” has the meaning given to such term by section 1256(b).",
     "In applying subsection (a)—",
     "church employee income shall not be reduced by any deduction;",
     "church employee income and deductions attributable to such income shall not be taken into account in determining the amount of other net earnings from self-employment.",
     "Paragraph (2) of subsection (b) shall be applied separately—",
     "to church employee income, and",
     "to other net earnings from self-employment.",
     "In applying paragraph (2) of subsection (b) to church employee income, “$100” shall be substituted for “$400”.",
     "Paragraph (1) shall not apply to any amount allowable as a deduction under subsection (a)(12), and paragraph (1) shall be applied before determining the amount so allowable.",
     "For purposes of this section, the term “church employee income” means gross income for services which are described in section 3121(b)(8)(B) (and are not described in section 3121(b)(8)(A)).",
     "Nothing in subsection (a) shall be construed as including in the net earnings from self-employment of an individual any amount received during the taxable year from an insurance company on account of services performed by such individual as an insurance salesman for such company if—",
     "such amount is received after termination of such individual’s agreement to perform such services for such company,",
     "such individual performs no services for such company after such termination and before the close of such taxable year,",
     "such individual enters into a covenant not to compete against such company which applies to at least the 1-year period beginning on the date of such termination, and",
     "the amount of such payment—",
     "depends primarily on policies sold by or credited to the account of such individual during the last year of such agreement or the extent to which such policies remain in force for some period after such termination, or both, and",
     "does not depend to any extent on length of service or overall earnings from services performed for such company (without regard to whether eligibility for payment depends on length of service).",
     "For purposes of subsection (a)—",
     "The lower limit for any taxable year is the sum of the amounts required under section 213(d) of the Social Security Act for a quarter of coverage in effect with respect to each calendar quarter ending with or within such taxable year.",
     "The upper limit for any taxable year is the amount equal to 150 percent of the lower limit for such taxable year."]
  -- US:893
  | .foreign =>
    ["Wages, fees, or salary of any employee of a foreign government or of an international organization (including a consular or other officer, or a nondiplomatic representative), received as compensation for official services to such government or international organization shall not be included in gross income and shall be exempt from taxation under this subtitle if—",
     "such employee is not a citizen of the United States, or is a citizen of the Republic of the Philippines (whether or not a citizen of the United States); and",
     "in the case of an employee of a foreign government, the services are of a character similar to those performed by employees of the Government of the United States in foreign countries; and",
     "in the case of an employee of a foreign government, the foreign government grants an equivalent exemption to employees of the Government of the United States performing similar services in such foreign country.",
     "The Secretary of State shall certify to the Secretary of the Treasury the names of the foreign countries which grant an equivalent exemption to the employees of the Government of the United States performing services in such foreign countries, and the character of the services performed by employees of the Government of the United States in foreign countries.",
     "Subsection (a) shall not apply to—",
     "any employee of a controlled commercial entity (as defined in section 892(a)(2)(B)), or",
     "any employee of a foreign government whose services are primarily in connection with a commercial activity (whether within or outside the United States) of the foreign government."]
  -- CA:17146@RTC17146.198348826
  | .foreignState =>
    ["The compensation of employees of a foreign country shall be determined in accordance with Section 893 of the Internal Revenue Code."]
  -- CA:17131.7@RTC17131.7.2018524
  | .tribal =>
    ["(a) For taxable years beginning on or after January 1, 2018, gross income shall not include earned income of an eligible taxpayer.",
     "(b) For purposes of this section, the following definitions shall apply:",
     "(1) “Earned income” has the same meaning as provided in Section 32(c)(2) of the Internal Revenue Code, relating to earned income, as modified to substitute the phrase “but only if such amounts would have been otherwise properly includable in gross income for the taxable year without regard to subdivision (a) and only to the extent that the earned income is derived from sources within Indian country in this state” for the phrase “but only if such amounts are includable in gross income for the taxable year.”",
     "(2) “Eligible taxpayer” means an individual who is a member of a federally recognized Indian tribe in this state who resides within Indian country in this state.",
     "(3) “Indian country” has the same meaning as provided in Section 30101.7."]
  -- CA:17135@RTC17135.1987113856
  | .officers =>
    ["The use of an automobile by a special agent of federal or state taxing agencies shall be treated in the manner provided for by Section 1567 of Public Law 99-514."]
  -- CA:17147.7@RTC17147.7.19944811
  | .award =>
    ["(a) Gross income does not include any income which is received as a reward from a crime hotline that is authorized by any governmental entity.",
     "(b) For the purposes of this section, “crime hotline” means any method of direct communication established by a government agency or a private, nonprofit organization exempt from taxation under Section 23701d for the purpose of permitting individuals to report criminal activity to that agency or organization, or any other designated government agency.",
     "(c) This section shall not apply to an employee of an agency or organization establishing or operating a crime hotline or to an employee of an organization that has contributed to the reward described in subdivision (a)."]
  -- US:109
  | .nonRent =>
    ["Gross income does not include income (other than rent) derived by a lessor of real property on the termination of a lease, representing the value of such property attributable to buildings erected or other improvements made by the lessee."]
  -- CA:24309@RTC24309.1955938
  | .reversion =>
    ["Gross income does not include income (other than rent) derived by a lessor of real property on the termination of a lease, representing the value of such property attributable to buildings erected or other improvements made by the lessee."]
  -- US:1019
  | .lessor =>
    ["Neither the basis nor the adjusted basis of any portion of real property shall, in the case of the lessor of such property, be increased or diminished on account of income derived by the lessor in respect of such property and excludable from gross income under section 109 (relating to improvements by lessee on lessor’s property)."]
  -- CA:24919@RTC24919.1955938
  | .stateLessor =>
    ["Neither the basis nor the adjusted basis of any portion of real property shall, in the case of the lessor of such property, be increased or diminished on account of income derived by the lessor in respect of such property and excludable from gross income under Section 24309 (relating to improvements by lessee on lessor’s property). If an amount representing any part of the value of real property attributable to buildings erected or other improvements made by a lessee in respect of such property was included in gross income of the lessor for any taxable year beginning before January 1, 1942, the basis of each portion of such property shall be properly adjusted for the amount so included in gross income."]
  -- US:110
  | .store =>
    ["Gross income of a lessee does not include any amount received in cash (or treated as a rent reduction) by a lessee from a lessor—",
     "under a short-term lease of retail space, and",
     "for the purpose of such lessee’s constructing or improving qualified long-term real property for use in such lessee’s trade or business at such retail space,",
     "but only to the extent that such amount does not exceed the amount expended by the lessee for such construction or improvement.",
     "Qualified long-term real property constructed or improved in connection with any amount excluded from a lessee’s income by reason of subsection (a) shall be treated as nonresidential real property of the lessor (including for purposes of section 168(i)(8)(B)).",
     "For purposes of this section—",
     "The term “qualified long-term real property” means nonresidential real property which is part of, or otherwise present at, the retail space referred to in subsection (a) and which reverts to the lessor at the termination of the lease.",
     "The term “short-term lease” means a lease (or other agreement for occupancy or use) of retail space for 15 years or less (as determined under the rules of section 168(i)(3)).",
     "The term “retail space” means real property leased, occupied, or otherwise used by a lessee in its trade or business of selling tangible personal property or services to the general public.",
     "Under regulations, the lessee and lessor described in subsection (a) shall, at such times and in such manner as may be provided in such regulations, furnish to the Secretary—",
     "information concerning the amounts received (or treated as a rent reduction) and expended as described in subsection (a), and",
     "any other information which the Secretary deems necessary to carry out the provisions of this section."]
  -- CA:24309.5@RTC24309.5.199832278
  | .market =>
    ["Section 110 of the Internal Revenue Code, relating to qualified lessee construction allowances for short-term leases, shall apply, except as otherwise provided.",
     "(a) Section 110(b) of the Internal Revenue Code is modified by substituting the phrase “(including for purposes of paragraph (2) of subdivision (e) of Section 24349)” for the phrase “(including for purposes of Section 168(i)(8)(B).”",
     "(b) Section 110(c)(2) of the Internal Revenue Code is modified by substituting the phrase “(as determined under the rules of paragraph (3) of subdivision (e) of Section 24349)” for the phrase “(as determined under the rules of Section 168(i)(3)).”"]
  -- CA:24301@RTC24301.1955938
  | .companyGross =>
    ["In computing the tax imposed under this part, “gross income” does not include any of the items specified in this article."]
  -- US:115
  | .authority =>
    ["Gross income does not include—",
     "income derived from any public utility or the exercise of any essential governmental function and accruing to a State or any political subdivision thereof, or the District of Columbia; or",
     "income accruing to the government of any possession of the United States, or any political subdivision thereof."]
  -- US:118
  | .capital =>
    ["In the case of a corporation, gross income does not include any contribution to the capital of the taxpayer.",
     "For purposes of subsection (a), except as provided in subsection (c), the term “contribution to the capital of the taxpayer” does not include—",
     "any contribution in aid of construction or any other contribution as a customer or potential customer, and",
     "any contribution by any governmental entity or civic group (other than a contribution made by a shareholder as such).",
     "For purposes of this section, the term “contribution to the capital of the taxpayer” includes any amount of money or other property received from any person (whether or not a shareholder) by a regulated public utility which provides water or sewerage disposal services if—",
     "such amount is—",
     "a contribution in aid of construction, or",
     "a contribution to the capital of such utility by a governmental entity providing for the protection, preservation, or enhancement of drinking water or sewerage disposal services,",
     "in the case of a contribution in aid of construction which is property other than water or sewerage disposal facilities, such amount meets the requirements of the expenditure rule of paragraph (2), and",
     "such amount (or any property acquired or constructed with such amount) is not included in the taxpayer’s rate base for ratemaking purposes.",
     "An amount meets the requirements of this paragraph if—",
     "an amount equal to such amount is expended for the acquisition or construction of tangible property described in section 1231(b)—",
     "which is the property for which the contribution was made or is of the same type as such property, and",
     "which is used predominantly in the trade or business of furnishing water or sewerage disposal services,",
     "the expenditure referred to in subparagraph (A) occurs before the end of the second taxable year after the year in which such amount was received, and",
     "accurate records are kept of the amounts contributed and expenditures made, the expenditures to which contributions are allocated, and the year in which the contributions and expenditures are received and made.",
     "For purposes of this subsection—",
     "The term “contribution in aid of construction” shall be defined by regulations prescribed by the Secretary, except that such term shall not include amounts paid as service charges for starting or stopping services.",
     "The term “predominantly” means 80 percent or more.",
     "The term “regulated public utility” has the meaning given such term by section 7701(a)(33), except that such term shall not include any utility which is not required to provide water or sewerage disposal services to members of the general public in its service area.",
     "Notwithstanding any other provision of this subtitle, no deduction or credit shall be allowed for, or by reason of, any expenditure which constitutes a contribution in aid of construction to which this subsection applies. The adjusted basis of any property acquired with contributions in aid of construction to which this subsection applies shall be zero.",
     "If the taxpayer for any taxable year treats an amount as a contribution to the capital of the taxpayer described in subsection (c)(1)(A)(i), then—",
     "the statutory period for the assessment of any deficiency attributable to any part of such amount shall not expire before the expiration of 3 years from the date the Secretary is notified by the taxpayer (in such manner as the Secretary may prescribe) of—",
     "the amount of the expenditure referred to in subparagraph (A) of subsection (c)(2),",
     "the taxpayer’s intention not to make the expenditures referred to in such subparagraph, or",
     "a failure to make such expenditure within the period described in subparagraph (B) of subsection (c)(2), and",
     "such deficiency may be assessed before the expiration of such 3-year period notwithstanding the provisions of any other law or rule of law which would otherwise prevent such assessment.",
     "For basis of property acquired by a corporation through a contribution to its capital, see section 362.",
     "For special rules in the case of contributions of indebtedness, see section 108(e)(6)."]
  -- US:139F
  | .wrongful =>
    ["In the case of any wrongfully incarcerated individual, gross income shall not include any civil damages, restitution, or other monetary award (including compensatory or statutory damages and restitution imposed in a criminal matter) relating to the incarceration of such individual for the covered offense for which such individual was convicted.",
     "For purposes of this section, the term “wrongfully incarcerated individual” means an individual—",
     "who was convicted of a covered offense,",
     "who served all or part of a sentence of imprisonment relating to that covered offense, and",
     "who was pardoned, granted clemency, or granted amnesty for that covered offense because that individual was innocent of that covered offense, or",
     "for whom the judgment of conviction for that covered offense was reversed or vacated, and",
     "for whom the indictment, information, or other accusatory instrument for that covered offense was dismissed or who was found not guilty at a new trial after the judgment of conviction for that covered offense was reversed or vacated.",
     "For purposes of this section, the term “covered offense” means any criminal offense under Federal or State law, and includes any criminal offense arising from the same course of conduct as that criminal offense."]
  -- CA:17156.1@RTC17156.1.20262368
  | .convicted =>
    ["Section 139F of the Internal Revenue Code, relating to certain amounts received by wrongfully incarcerated individuals, shall apply."]
  -- CA:17131.1@RTC17131.1.20027012
  | .axis =>
    ["(a) Gross income does not include any excludable restitution payments received by an eligible individual (or the individual’s heirs or estate) and any excludable interest.",
     "(b) For purposes of this section:",
     "(1) The basis of any property received by an eligible individual (or the individual’s heirs or estate) as part of an excludable restitution payment shall be the fair market value of that property as of the time of the receipt.",
     "(2) “Eligible individual” means a person who was persecuted on the basis of race, religion, physical or mental disability, or sexual orientation by Nazi Germany, any other Axis regime, or any other Nazi-controlled or Nazi-allied country.",
     "(3) “Excludable restitution payment” means any payment or distribution to an individual (or the individual’s heirs or estate) that is any of the following:",
     "(A) Is payable by reason of the individual’s status as an eligible individual, including any amount payable by any foreign country, the United States of America, or any other foreign or domestic entity, or a fund established by any such country or entity, any amount payable as a result of a final resolution of a legal action, and any amount payable under a law providing for payments or restitution of property.",
     "(B) Constitutes the direct or indirect return of, or compensation or reparation for, assets stolen or hidden from, or otherwise lost to, the individual before, during, or immediately after World War II by reason of the individual’s status as an eligible individual, including any proceeds of insurance under policies issued on eligible individuals by European insurance companies immediately before and during World War II.",
     "(C) Consists of interest which is payable as part of any payment or distribution described in subparagraph (A) or (B).",
     "(4) “Excludable interest” means any interest earned by any of the following:",
     "(A) Escrow accounts or settlement funds established pursuant to the settlement of the action entitled “In re: Holocaust Victim Assets Litigation,” (E.D.N.Y.) C.A. No. 96-4849.",
     "(B) Funds to benefit eligible individuals or their heirs created by the International Commission on Holocaust Insurance Claims as a result of the Agreement between the Government of the United States of America and the Government of the Federal Republic of Germany concerning the Foundation “Remembrance, Responsibility, and Future,” dated July 17, 2000.",
     "(C) Similar funds subject to the administration of the United States courts created to provide excludable restitution payments to eligible individuals (or eligible individuals’ heirs or estates).",
     "(c) (1) This section shall apply to any amount received on or after January 1, 2000.",
     "(2) Nothing in this section shall be construed to create any inference with respect to the proper tax treatment of any amount received before January 1, 2000."]
  -- CA:17131.2@RTC17131.2.20044022
  | .ottoman =>
    ["(a) Gross income does not include any excludable settlement payments received by an eligible individual (or the individual’s heirs or estate) and any excludable interest.",
     "(b) For purposes of this section:",
     "(1) The basis of any property received by an eligible individual (or the individual’s heirs or estate) as part of an excludable settlement payment shall be the fair market value of that property as of the time of the receipt.",
     "(2) “Eligible individual” means a person who was persecuted on the basis of race or religion by the regime that was in control of the Ottoman Turkish Empire from 1915 through 1923.",
     "(3) “Excludable settlement payment” means any payment or distribution to an individual (or the individual’s heirs or estate) that is any of the following:",
     "(A) Is payable by reason of the individual’s status as an eligible individual, including any amount payable by any foreign or domestic entity or a fund established by any entity, any amount payable as a result of a final resolution of a legal action, and any amount payable under a law providing for payments or restitution of property.",
     "(B) Constitutes compensation to the individual from 1915 until 1923, by reason of the individual’s status as an eligible individual, including any proceeds of insurance under policies issued on eligible individuals immediately before 1915 and during the time period from 1915 until 1923.",
     "(C) Consists of interest that is payable as part of any payment or distribution described in subparagraph (A) or (B).",
     "(4) “Excludable interest” means any interest earned by any of the following:",
     "(A) A fund to benefit eligible individuals or their heirs created by an international commission or an international organization.",
     "(B) A fund subject to the administration of the United States courts created to provide excludable settlement payments to eligible individuals (or eligible individuals’ heirs or estates).",
     "(c) (1) This section applies to any amount received on or after January 1, 2005.",
     "(2) This section may not be construed to create any inference with respect to the proper tax treatment of any amount received before January 1, 2005."]
  -- CA:17155@RTC17155.19989621
  | .claims =>
    ["Gross income shall not include either of the following:",
     "(a) (1) Any amount, including any interest or property, that is received as compensation in any taxable year by a taxpayer pursuant to the German Act Regulating Unresolved Property Claims, as amended (Gesetz zur Regelung offener Vermogensfragen).",
     "(2) For purposes of this subdivision, the basis of any property received pursuant to the German Act Regulating Unresolved Property Claims shall be the fair market value of the property at the time of receipt by the taxpayer.",
     "(b) (1) Any amount received by a taxpayer who is a Holocaust victim or the heir or beneficiary of a Holocaust victim as a result of a settlement of claims against any entity or individual for any recovered asset.",
     "(2) For purposes of this subdivision:",
     "(A) “Holocaust victim” means a person who was persecuted by Nazi Germany or any Axis regime during any period from 1933 to 1945, inclusive.",
     "(B) “Recovered asset” means any asset of any type, including any bank deposits, insurance proceeds, or artwork owned by a Holocaust victim during any period from 1920 to 1945, inclusive, withheld from that Holocaust victim or his or her heirs or beneficiaries from and after 1945, and not recovered, returned, or otherwise compensated to a Holocaust victim or his or her heirs or beneficiaries until 1995, or thereafter. “Recovered asset” shall also include any interest earned on any of these assets."]
  -- CA:17138.4@RTC17138.4.20188872
  | .carousel =>
    ["(a) Gross income does not include any qualified amount received by a qualified taxpayer.",
     "(b) For purposes of this section:",
     "(1) The term “qualified amount” includes any of the following:",
     "(A) Amounts received by a qualified taxpayer during the remediation of the Carousel Housing Tract, located in Carson, California, from the Shell Oil Company for costs associated with temporary accommodations and relocation pursuant to California Regional Water Quality Control Board, Los Angeles Region Order R4-2011-0046. These costs include all amounts paid under the Temporary Living Assistance section of the Revised Remedial Action Plan, Relocation Plan, developed by URS Corporation for Shell Oil Products U.S., dated September 19, 2014.",
     "(B) Amounts received by a qualified taxpayer paid under the Optional Real Estate Program of the Revised Remedial Action Plan, Relocation Plan, developed by URS Corporation for Shell Oil Products U.S., dated September 19, 2014.",
     "(C) Any amounts received by a qualified taxpayer from a settlement arising out of the investigation, cleanup, or abatement of the waste discharged at the former Kast Property Tank Farm facility pursuant to California Regional Water Quality Control Board, Los Angeles Region Order R4-2011-0046.",
     "(2) The term “qualified amount” does not include any reimbursed amounts representing any expenses related to California Regional Water Quality Control Board, Los Angeles Region Order R4-2011-0046 that were deducted under this part.",
     "(c) For purposes of this section, “qualified taxpayer” means either of the following:",
     "(1) Any taxpayer that currently owns or previously owned real property located within the Carousel Housing Tract, located in Carson, California, who received amounts, incurred expenses, or received amounts from a settlement arising out of or pursuant to California Regional Water Quality Control Board, Los Angeles Region Order R4-2011-0046.",
     "(2) Any taxpayer that currently resides or previously resided within the Carousel Housing Tract, located in Carson, California, who received amounts, incurred expenses, or received amounts from a settlement arising out of or pursuant to California Regional Water Quality Control Board, Los Angeles Region Order R4-2011-0046.",
     "(d) The payor under the Revised Remedial Action Plan, Relocation Plan, developed by URS Corporation for Shell Oil Products U.S., dated September 19, 2014, and the payor or payors of the settlement proceeds arising out of or pursuant to California Regional Water Quality Control Board, Los Angeles Region Order R4-2011-0046, shall provide, upon request by the Franchise Tax Board, an annual list of names, addresses, payment dates, and amounts paid to qualified taxpayers.",
     "(e) (1) This section shall apply to taxable years beginning before, on, or after the effective date of the act adding this section.",
     "(2) If the credit or refund of any overpayment of tax resulting from the application of this section to a period before the effective date of this section is prevented as of such date by the operation of any law or rule of law, including res judicata, such credit or refund may nevertheless be allowed or made if the claim therefor is filed before the close of the one-year period beginning on the effective date of the act adding this section."]
  -- CA:24308.8@RTC24308.8.20188873
  | .owner =>
    ["(a) Gross income does not include any qualified amount received by a qualified taxpayer.",
     "(b) For purposes of this section:",
     "(1) The term “qualified amount” includes any of the following:",
     "(A) Amounts received by a qualified taxpayer during the remediation of the Carousel Housing Tract, located in Carson, California, from the Shell Oil Company for costs associated with temporary accommodations and relocation pursuant to California Regional Water Quality Control Board, Los Angeles Region Order R4-2011-0046. These costs include all amounts paid under the Temporary Living Assistance section of the Revised Remedial Action Plan, Relocation Plan, developed by URS Corporation for Shell Oil Products U.S., dated September 19, 2014.",
     "(B) Amounts received by a qualified taxpayer paid under the Optional Real Estate Program of the Revised Remedial Action Plan, Relocation Plan, developed by URS Corporation for Shell Oil Products U.S., dated September 19, 2014.",
     "(C) Any amounts received by a qualified taxpayer from a settlement arising out of the investigation, cleanup, or abatement of the waste discharged at the former Kast Property Tank Farm facility pursuant to California Regional Water Quality Control Board, Los Angeles Region Order R4-2011-0046.",
     "(2) The term “qualified amount” does not include any reimbursed amounts representing any expenses related to California Regional Water Quality Control Board, Los Angeles Region Order R4-2011-0046 that were deducted under this part.",
     "(c) For purposes of this section, “qualified taxpayer” means any taxpayer that currently owns or previously owned real property located within the Carousel Housing Tract, located in Carson, California, who received amounts, incurred expenses, or received amounts from a settlement arising out of or pursuant to California Regional Water Quality Control Board, Los Angeles Region Order R4-2011-0046.",
     "(d) The payor under the Revised Remedial Action Plan, Relocation Plan, developed by URS Corporation for Shell Oil Products U.S., dated September 19, 2014, and the payor or payors of the settlement proceeds arising out of or pursuant to California Regional Water Quality Control Board, Los Angeles Region Order R4-2011-0046, shall provide, upon request by the Franchise Tax Board, an annual list of names, addresses, payment dates, and amounts paid to qualified taxpayers.",
     "(e) (1) This section shall apply to taxable years beginning before, on, or after the effective date of the act adding this section.",
     "(2) If the credit or refund of any overpayment of tax resulting from the application of this section to a period before the effective date of this section is prevented as of such date by the operation of any law or rule of law, including res judicata, such credit or refund may nevertheless be allowed or made if the claim therefor is filed before the close of the one-year period beginning on the effective date of the act adding this section."]
  -- CA:17157.5@RTC17157.5.20251715
  | .canyon =>
    ["(a) For taxable years beginning on or after January 1, 2024, and before January 1, 2029, gross income does not include any Chiquita Canyon elevated temperature landfill event payment amount received by a taxpayer.",
     "(b) For purposes of this section:",
     "(1) “Chiquita Canyon elevated temperature landfill event” means the elevated temperature landfill event, beginning on May 1, 2022, that occurred beneath the Chiquita Canyon Landfill in the County of Los Angeles, California.",
     "(2) “Chiquita Canyon elevated temperature landfill event payment” means any amount received by a taxpayer on or after March 1, 2024, as compensation for loss, damages, expenses, relocation, suffering, loss in real property value, closing costs with respect to real property, including realtor commissions, or inconvenience, including access to real property, resulting from the Chiquita Canyon elevated temperature landfill event, if the amount was provided by either of the following:",
     "(A) A federal, state, or local governmental agency.",
     "(B) Waste Connections, Inc., any subsidiary, insurer, or agent of Waste Connections, Inc., or any person related to Waste Connections, Inc.",
     "(c) The payor shall provide, upon request by the Franchise Tax Board, documentation of the Chiquita Canyon elevated temperature landfill event payment amount in the form and manner requested by the Franchise Tax Board.",
     "(d) This section shall remain operative only until December 1, 2029, and is repealed as of that date."]
  -- CA:24309.9@RTC24309.9.20251721
  | .firm =>
    ["(a) For taxable years beginning on or after January 1, 2024, and before January 1, 2029, gross income does not include any Chiquita Canyon elevated temperature landfill event payment amount received by a taxpayer.",
     "(b) For purposes of this section:",
     "(1) “Chiquita Canyon elevated temperature landfill event” means the elevated temperature landfill event, beginning on May 1, 2022, that occurred beneath the Chiquita Canyon Landfill in the County of Los Angeles, California.",
     "(2) “Chiquita Canyon elevated temperature landfill event payment” means any amount received by a taxpayer on or after March 1, 2024, as compensation for loss, damages, expenses, relocation, suffering, loss in real property value, closing costs with respect to real property, including realtor commissions, or inconvenience, including access to real property, resulting from the Chiquita Canyon elevated temperature landfill event, if the amount was provided by either of the following:",
     "(A) A federal, state, or local governmental agency.",
     "(B) Waste Connections, Inc., any subsidiary, insurer, or agent of Waste Connections, Inc., or any person related to Waste Connections, Inc.",
     "(c) The payor shall provide, upon request by the Franchise Tax Board, documentation of the Chiquita Canyon elevated temperature landfill event payment amount in the form and manner requested by the Franchise Tax Board.",
     "(d) This section shall remain operative only until December 1, 2029, and is repealed as of that date."]
  -- CA:17131.10@RTC17131.10.2011181
  | .gas =>
    ["Notwithstanding any other law, for purposes of this part, the natural gas transmission line explosion on September 9, 2010, in San Bruno, California, shall be treated as a qualified disaster within the meaning of Section 139 of the Internal Revenue Code. This section shall apply to payments made on or after September 9, 2010."]
  -- US:123
  | .home =>
    ["In the case of an individual whose principal residence is damaged or destroyed by fire, storm, or other casualty, or who is denied access to his principal residence by governmental authorities because of the occurrence or threat of occurrence of such a casualty, gross income does not include amounts received by such individual under an insurance contract which are paid to compensate or reimburse such individual for living expenses incurred for himself and members of his household resulting from the loss of use or occupancy of such residence.",
     "Subsection (a) shall apply to amounts received by the taxpayer for living expenses incurred during any period only to the extent the amounts received do not exceed the amount by which—",
     "the actual living expenses incurred during such period for himself and members of his household resulting from the loss of use or occupancy of their residence, exceed",
     "the normal living expenses which would have been incurred for himself and members of his household during such period."]
  -- US:112
  | .service =>
    ["Gross income does not include compensation received for active service as a member below the grade of commissioned officer in the Armed Forces of the United States for any month during any part of which such member—",
     "served in a combat zone, or",
     "was hospitalized as a result of wounds, disease, or injury incurred while serving in a combat zone; but this paragraph shall not apply for any month beginning more than 2 years after the date of the termination of combatant activities in such zone.",
     "With respect to service in the combat zone designated for purposes of the Vietnam conflict, paragraph (2) shall not apply to any month after January 1978.",
     "Gross income does not include so much of the compensation as does not exceed the maximum enlisted amount received for active service as a commissioned officer in the Armed Forces of the United States for any month during any part of which such officer—",
     "served in a combat zone, or",
     "was hospitalized as a result of wounds, disease, or injury incurred while serving in a combat zone; but this paragraph shall not apply for any month beginning more than 2 years after the date of the termination of combatant activities in such zone.",
     "With respect to service in the combat zone designated for purposes of the Vietnam conflict, paragraph (2) shall not apply to any month after January 1978.",
     "For purposes of this section—",
     "The term “commissioned officer” does not include a commissioned warrant officer.",
     "The term “combat zone” means any area which the President of the United States by Executive Order designates, for purposes of this section or corresponding provisions of prior income tax laws, as an area in which Armed Forces of the United States are or have engaged in combat.",
     "Service is performed in a combat zone only if performed on or after the date designated by the President by Executive Order as the date of the commencing of combatant activities in such zone, and on or before the date designated by the President by Executive Order as the date of the termination of combatant activities in such zone.",
     "The term “compensation” does not include pensions and retirement pay.",
     "The term “maximum enlisted amount” means, for any month, the sum of—",
     "the highest rate of basic pay payable for such month to any enlisted member of the Armed Forces of the United States at the highest pay grade applicable to enlisted members, and",
     "in the case of an officer entitled to special pay under section 310, or paragraph (1) or (3) of section 351(a), of title 37, United States Code, for such month, the amount of such special pay payable to such officer for such month.",
     "Gross income does not include compensation received for active service as a member of the Armed Forces of the United States for any month during any part of which such member is in a missing status (as defined in section 551(2) of title 37 , United States Code) during the Vietnam conflict as a result of such conflict, other than a period with respect to which it is officially determined under section 552(c) of such title 37 that he is officially absent from his post of duty without authority.",
     "Gross income does not include compensation received for active service as an employee for any month during any part of which such employee is in a missing status during the Vietnam conflict as a result of such conflict. For purposes of this paragraph, the terms “active service”, “employee”, and “missing status” have the respective meanings given to such terms by section 5561 of title 5 of the United States Code.",
     "For purposes of this subsection, the Vietnam conflict began February 28, 1961 , and ends on the date designated by the President by Executive order as the date of the termination of combatant activities in Vietnam. For purposes of this subsection, an individual is in a missing status as a result of the Vietnam conflict if immediately before such status began he was performing service in Vietnam or was performing service in Southeast Asia in direct support of military operations in Vietnam."]
  -- CA:17142.5@RTC17142.5.199998724
  | .area =>
    ["(a) For purposes of the following provisions of the Internal Revenue Code, a qualified hazardous duty area shall be treated in the same manner as if it were a combat zone (as determined under Section 112 of the Internal Revenue Code):",
     "(1) Section 2 (a)(3) (relating to a special rule where a deceased spouse was in missing status).",
     "(2) Section 112 (relating to certain combat zone compensation of members of the Armed Forces).",
     "(3) Section 692 (relating to income taxes of members of Armed Forces upon death).",
     "(4) Section 7508 (relating to time for performing certain acts postponed by reason of service in combat zone).",
     "(b) “Qualified hazardous duty area” means Bosnia and Herzegovina, Croatia, or Macedonia, if, as of March 20, 1996, any member of the Armed Forces of the United States is entitled to special pay under Section 310 of Title 37 of the United States Code (relating to special pay; duty subject to hostile fire or imminent danger) for services performed in that country. “Qualified hazardous duty area” includes any country only during the period that entitlement is in effect. Solely for purposes of applying Section 7508 of the Internal Revenue Code, in the case of an individual who is performing services as part of Operation Joint Endeavor outside the United States while deployed away from the individual’s permanent duty station, the term “qualified hazardous duty area” includes, during the period for which that entitlement is in effect, any area in which those services are performed."]
  -- US:134
  | .benefits =>
    ["Gross income shall not include any qualified military benefit.",
     "For purposes of this section—",
     "The term “qualified military benefit” means any allowance or in-kind benefit (other than personal use of a vehicle) which—",
     "is received by any member or former member of the uniformed services of the United States or any dependent of such member by reason of such member’s status or service as a member of such uniformed services, and",
     "was excludable from gross income on September 9, 1986 , under any provision of law, regulation, or administrative practice which was in effect on such date (other than a provision of this title).",
     "Notwithstanding any other provision of law, no benefit shall be treated as a qualified military benefit unless such benefit—",
     "is a benefit described in paragraph (1), or",
     "is excludable from gross income under this title without regard to any provision of law which is not contained in this title and which is not contained in a revenue Act.",
     "Except as provided in subparagraphs (B) and (C) and paragraphs (4) and (5), no modification or adjustment of any qualified military benefit after September 9, 1986 , shall be taken into account.",
     "Subparagraph (A) shall not apply to any adjustment to any qualified military benefit payable in cash which—",
     "is pursuant to a provision of law or regulation (as in effect on September 9, 1986 ), and",
     "is determined by reference to any fluctuation in cost, price, currency, or other similar index.",
     "Subparagraph (A) shall not apply to any adjustment to the amount of death gratuity payable under chapter 75 of title 10, United States Code, which is pursuant to a provision of law enacted after September 9, 1986 .",
     "For purposes of paragraph (1), such term includes any dependent care assistance program (as in effect on the date of the enactment of this paragraph) for any individual described in paragraph (1)(A).",
     "The term “qualified military benefit” includes a travel benefit provided under section 2613 of title 10 , United States Code (as in effect on the date of the enactment of this paragraph).",
     "The term “qualified military benefit” includes any bonus payment by a State or political subdivision thereof to any member or former member of the uniformed services of the United States or any dependent of such member only by reason of such member’s service in a combat zone (as defined in section 112(c)(2), determined without regard to the parenthetical)."]
  -- US:122
  | .deferredPay =>
    ["In the case of a member or former member of the uniformed services of the United States, gross income does not include the amount of any reduction in his retired or retainer pay pursuant to the provisions of chapter 73 of title 10, United States Code.",
     "In the case of any individual referred to in subsection (a), all amounts received as retired or retainer pay shall be excluded from gross income until there has been so excluded an amount equal to the consideration for the contract. The preceding sentence shall apply only to the extent that the amounts received would, but for such sentence, be includible in gross income.",
     "For purposes of paragraph (1) and section 72(n), the term “consideration for the contract” means, in respect of any individual, the sum of—",
     "the total amount of the reductions before January 1, 1966 , in his retired or retainer pay by reason of an election under chapter 73 of title 10 of the United States Code, and",
     "any amounts deposited at any time by him pursuant to section 1438 or 1452(d) of such title 10."]
  -- CA:17132.9@RTC17132.9.20251712
  | .soldier =>
    ["(a) For taxable years beginning on or after January 1, 2025, and before January 1, 2030, gross income shall not include retirement pay received by a qualified taxpayer during the taxable year, not to exceed twenty thousand dollars ($20,000), from the federal government for service in the uniformed services.",
     "(b) For purposes of this section, the following definitions apply:",
     "(1) “Qualified taxpayer” means a taxpayer that satisfies either of the following:",
     "(A) In the case of a surviving spouse or spouses filing a joint return, adjusted gross income, as required to be shown on the federal tax return for the same taxable year, does not exceed two hundred fifty thousand dollars ($250,000).",
     "(B) In the case of any other individual, adjusted gross income, as required to be shown on the federal tax return for the same taxable year, does not exceed one hundred twenty-five thousand dollars ($125,000).",
     "(2) “Uniformed services” means the Armed Forces of the United States, the Army National Guard and the Air National Guard when engaged in active duty for training, inactive duty training, or full-time National Guard duty, the commissioned corps of the United States Public Health Service, and the National Oceanic and Atmospheric Administration Commissioned Officer Corps.",
     "(c) This section shall remain in effect only until December 1, 2030, and as of that date is repealed."]
  -- CA:17132.10@RTC17132.10.20251713
  | .partner =>
    ["(a) For taxable years beginning on or after January 1, 2025, and before January 1, 2030, gross income shall not include annuity payments received by a qualified taxpayer during the taxable year, not to exceed twenty thousand dollars ($20,000), pursuant to a United States Department of Defense Survivor Benefit Plan.",
     "(b) For purposes of this section, the following definitions apply:",
     "(1) “Qualified taxpayer” means the surviving spouse or other named beneficiary of a plan who satisfies either of the following:",
     "(A) In the case of a surviving spouse or spouses filing a joint return, adjusted gross income, as required to be shown on the federal tax return for the same taxable year, does not exceed two hundred fifty thousand dollars ($250,000).",
     "(B) In the case of any other individual, adjusted gross income, as required to be shown on the federal tax return for the same taxable year, does not exceed one hundred twenty-five thousand dollars ($125,000).",
     "(2) “United States Department of Defense Survivor Benefit Plan” or “plan” means a survivor benefit plan established pursuant to Sections 1447 to 1455, inclusive, of Title 10 of the United States Code.",
     "(c) This section shall remain in effect only until December 1, 2030, and as of that date is repealed."]
  -- CA:17132.4@RTC17132.4.20209746
  | .guard =>
    ["(a) For taxable years beginning on or after January 1, 2005, gross income does not include the death benefits received by an eligible individual.",
     "(b) For purposes of this section:",
     "(1) “Death benefit” means the entire amount of the death benefit payment made pursuant to Chapter 3.5 (commencing with Section 850) of Division 4 of the Military and Veterans Code.",
     "(2) “Eligible individual” means the surviving spouse of, or a beneficiary designated by, any member of the California National Guard, State Guard, or Naval Militia who dies or is killed in the performance of duty, as provided in Section 850 of the Military and Veterans Code."]
  -- CA:17140.5@RTC17140.5.20043882
  | .military =>
    ["(a) Pursuant to Section 206 of the Servicemembers Civil Relief Act (50 U.S.C. Appen. Sec. 526), the period of a servicemember’s military service may not be included in computing any period limited by law, regulation, or order for the bringing of any action or proceeding under this part, Part 10.2 (commencing with Section 18401), or Part 11 (commencing with Section 23001), by or against the servicemember or the servicemember’s heirs, executors, administrators, or assigns.",
     "(b) Section 19521 is modified to provide that, pursuant to Section 207 of the Servicemembers Civil Relief Act (50 U.S.C. Appen. Sec. 527), the maximum rate of interest on any underpayment incurred by a servicemember, or the servicemember and the servicemember’s spouse jointly, before the servicemember enters military service may not bear interest at a rate in excess of 6 percent per year during the period of military service.",
     "(c) Pursuant to Section 511 of the Servicemembers Civil Relief Act (50 U.S.C. Appen. Sec. 571):",
     "(1) A servicemember not domiciled in this state does not become a resident of this state by reason of being present in this state solely in compliance with military orders.",
     "(2) Compensation for military service of a servicemember not domiciled in this state is not income for services performed or from sources within this state.",
     "(3) The military compensation of a servicemember not domiciled in this state may not be used to increase the tax liability imposed on other income of that servicemember or that servicemember’s spouse.",
     "(4) A Native American servicemember whose legal residence or domicile is a federal Indian reservation shall be treated as living on the federal Indian reservation and the compensation of that servicemember for military service shall be deemed to be income derived wholly from federal Indian reservation sources.",
     "(d) For purposes of this part and Part 10.2 (commencing with Section 18401), in the case of a servicemember not domiciled in this state, all of the following shall apply:",
     "(1) Compensation for military service shall not be included in any of the following:",
     "(A) Gross income of that servicemember or the spouse of that servicemember.",
     "(B) “Entire taxable income” for purposes of computing the tax imposed under subdivision (b) or (d) of Section 17041.",
     "(C) “Alternative minimum taxable income” for purposes of computing tax imposed under subparagraph (B) of paragraph (3) of subdivision (b) of Section 17062.",
     "(2) Paragraph (2) of subdivision (h) of Section 17024.5 is modified to provide that references to “adjusted gross income” for purposes of computing limitations based upon adjusted gross income, shall mean the amount required to be shown as adjusted gross income on the federal tax return for the same taxable year reduced by the amount of the compensation for military service for that taxable year of a servicemember not domiciled in this state.",
     "(e) (1) “Federal Indian reservation,” “servicemember,” “military service,” “period of military service,” and “compensation for military service” shall have the same meanings as applicable for purposes of the Servicemembers Civil Relief Act (50 U.S.C. Appen. Sec. 501 et seq.).",
     "(2) “Native American” has the same meaning as the term “Indian” for purposes of applying Section 511(e) of the Servicemembers Civil Relief Act (50 U.S.C. Appen. Sec. 571(e)) for federal purposes.",
     "(f) The amendments made to this section by the act adding this subdivision shall apply to any taxable year for which the period for making assessments or allowing a claim for refund or credit has not expired as of December 19, 2003."]
  -- US:139B
  | .volunteer =>
    ["In the case of any member of a qualified volunteer emergency response organization, gross income shall not include—",
     "any qualified State and local tax benefit, and",
     "any qualified payment.",
     "In the case of any member of a qualified volunteer emergency response organization—",
     "the deduction under 164 shall be determined with regard to any qualified State and local tax benefit, and",
     "expenses paid or incurred by the taxpayer in connection with the performance of services as such a member shall be taken into account under section 170 only to the extent such expenses exceed the amount of any qualified payment excluded from gross income under subsection (a).",
     "For purposes of this section—",
     "The term “qualified state and local tax benefit” means any reduction or rebate of a tax described in paragraph (1), (2), or (3) of section 164(a) provided by a State or political division thereof on account of services performed as a member of a qualified volunteer emergency response organization.",
     "The term “qualified payment” means any payment (whether reimbursement or otherwise) provided by a State or political division thereof on account of the performance of services as a member of a qualified volunteer emergency response organization.",
     "The amount determined under subparagraph (A) for any taxable year shall not exceed $50 multiplied by the number of months during such year that the taxpayer performs such services.",
     "The term “qualified volunteer emergency response organization” means any volunteer organization—",
     "which is organized and operated to provide firefighting or emergency medical services for persons in the State or political subdivision, as the case may be, and",
     "which is required (by written agreement) by the State or political subdivision to furnish firefighting or emergency medical services in such State or political subdivision."]
  -- US:139C
  | .responder =>
    ["In the case of an individual who receives qualified first responder retirement payments for any taxable year, gross income shall not include so much of such payments as do not exceed the annualized excludable disability amount with respect to such individual.",
     "For purposes of this section, the term “qualified first responder retirement payments” means, with respect to any taxable year, any pension or annuity which but for this section would be includible in gross income for such taxable year and which is received—",
     "from a plan described in clause (iii), (iv), (v), or (vi) of section 402(c)(8)(B), and",
     "in connection with such individual’s qualified first responder service.",
     "For purposes of this section—",
     "The term “annualized excludable disability amount” means, with respect to any individual, the service-connected excludable disability amounts which are properly attributable to the 12-month period immediately preceding the date on which such individual attains retirement age.",
     "The term “service-connected excludable disability amount” means periodic payments received by an individual which—",
     "are not includible in such individual’s gross income under section 104(a)(1),",
     "are received in connection with such individual’s qualified first responder service, and",
     "terminate when such individual attains retirement age.",
     "In the case of an individual who only receives service-connected excludable disability amounts properly attributable to a portion of the 12-month period described in paragraph (1), such paragraph shall be applied by multiplying such amounts by the ratio of 365 to the number of days in such period to which such amounts were properly attributable.",
     "For purposes of this section, the term “qualified first responder service” means service as a law enforcement officer, firefighter, paramedic, or emergency medical technician."]
  -- CA:17156.2@RTC17156.2.202523124
  | .pension =>
    ["(a) Section 139C of the Internal Revenue Code, relating to certain disability-related first responder retirement payments, shall apply.",
     "(b) This section shall apply to amounts received with respect to taxable years beginning on or after January 1, 2027."]
  -- US:139D
  | .native =>
    ["Except as otherwise provided in this section, gross income does not include the value of any qualified Indian health care benefit.",
     "For purposes of this section, the term “qualified Indian health care benefit” means—",
     "any health service or benefit provided or purchased, directly or indirectly, by the Indian Health Service through a grant to or a contract or compact with an Indian tribe or tribal organization, or through a third-party program funded by the Indian Health Service,",
     "medical care provided or purchased by, or amounts to reimburse for such medical care provided by, an Indian tribe or tribal organization for, or to, a member of an Indian tribe, including a spouse or dependent of such a member,",
     "coverage under accident or health insurance (or an arrangement having the effect of accident or health insurance), or an accident or health plan, provided by an Indian tribe or tribal organization for medical care to a member of an Indian tribe, include a spouse or dependent of such a member, and",
     "any other medical care provided by an Indian tribe or tribal organization that supplements, replaces, or substitutes for a program or service relating to medical care provided by the Federal government to Indian tribes or members of such a tribe.",
     "For purposes of this section—",
     "The term “Indian tribe” has the meaning given such term by section 45A(c)(6).",
     "The term “tribal organization” has the meaning given such term by section 4( l ) of the Indian Self-Determination and Education Assistance Act.",
     "The term “medical care” has the same meaning as when used in section 213.",
     "The terms “accident or health insurance” and “accident or health plan” have the same meaning as when used in section 105.",
     "The term “dependent” has the meaning given such term by section 152, determined without regard to subsections (b)(1), (b)(2), and (d)(1)(B) thereof.",
     "Subsection (a) shall not apply to the amount of any qualified Indian health care benefit which is not includible in gross income of the beneficiary of such benefit under any other provision of this chapter, or to the amount of any such benefit for which a deduction is allowed to such beneficiary under any other provision of this chapter."]
  -- US:139E
  | .welfare =>
    ["Gross income does not include the value of any Indian general welfare benefit.",
     "For purposes of this section, the term “Indian general welfare benefit” includes any payment made or services provided to or on behalf of a member of an Indian tribe (or any spouse or dependent of such a member) pursuant to an Indian tribal government program, but only if—",
     "the program is administered under specified guidelines and does not discriminate in favor of members of the governing body of the tribe, and",
     "the benefits provided under such program—",
     "are available to any tribal member who meets such guidelines,",
     "are for the promotion of general welfare,",
     "are not lavish or extravagant, and",
     "are not compensation for services.",
     "For purposes of this section—",
     "For purposes of this section, the term “Indian tribal government” includes any agencies or instrumentalities of an Indian tribal government and any Alaska Native regional or village corporation, as defined in, or established pursuant to, the Alaska Native Claims Settlement Act ( 43 U.S.C. 1601 et seq.).",
     "The term “dependent” has the meaning given such term by section 152, determined without regard to subsections (b)(1), (b)(2), and (d)(1)(B).",
     "The Secretary shall, in consultation with the Tribal Advisory Committee (as established under section 3(a) of the Tribal General Welfare Exclusion Act of 2014), establish guidelines for what constitutes lavish or extravagant benefits with respect to Indian tribal government programs.",
     "A program shall not fail to be treated as an Indian tribal government program solely by reason of the program being established by tribal custom or government practice.",
     "Any items of cultural significance, reimbursement of costs, or cash honorarium for participation in cultural or ceremonial activities for the transmission of tribal culture shall not be treated as compensation for services."]
  -- US:139G
  | .trust =>
    ["In the case of a Native Corporation, gross income shall not include the value of any payments that would otherwise be made, or treated as being made, to such Native Corporation pursuant to, or as required by, any provision of the Alaska Native Claims Settlement Act ( 43 U.S.C. 1601 et seq.), including any payment that would otherwise be made to a Village Corporation pursuant to section 7(j) of the Alaska Native Claims Settlement Act ( 43 U.S.C. 1606(j) ), provided that any such payments—",
     "are assigned in writing to a Settlement Trust, and",
     "were not received by such Native Corporation prior to the assignment described in paragraph (1).",
     "In the case of a Settlement Trust which has been assigned payments described in subsection (a), gross income shall include such payments when received by such Settlement Trust pursuant to the assignment and shall have the same character as if such payments were received by the Native Corporation.",
     "The amount and scope of any assignment under subsection (a) shall be described with reasonable particularity and may either be in a percentage of one or more such payments or in a fixed dollar amount.",
     "Any assignment under subsection (a) shall specify—",
     "a duration either in perpetuity or for a period of time, and",
     "whether such assignment is revocable.",
     "Notwithstanding section 247, no deduction shall be allowed to a Native Corporation for purposes of any amounts described in subsection (a).",
     "For purposes of this section, the terms “Native Corporation” and “Settlement Trust” have the same meaning given such terms under section 646(h)."]
  -- US:140
  | .other =>
    ["For exemption of—",
     "Allowances and expenditures to meet losses sustained by persons serving the United States abroad, due to appreciation of foreign currencies, see section 5943 of title 5 , United States Code.",
     "Benefits under laws administered by the Department of Veterans Affairs, see section 5301 of title 38 , United States Code.",
     "Earnings of ship contractors deposited in special reserve funds, see section 53507 of title 46 , United States Code.",
     "Income derived from Federal Reserve banks, including capital stock and surplus, see section 7 of the Federal Reserve Act ( 12 U.S.C. 531 ).",
     "Special pensions of persons on Army and Navy medal of honor roll, see 38 U.S.C. 1562(a) –(c).",
     "For extension of military income tax-exemption benefits to commissioned officers of Public Health Service in certain circumstances, see section 212 of the Public Health Service Act ( 42 U.S.C. 213 )."]
  -- US:103
  | .municipal =>
    ["Except as provided in subsection (b), gross income does not include interest on any State or local bond.",
     "Subsection (a) shall not apply to—",
     "Any private activity bond which is not a qualified bond (within the meaning of section 141).",
     "Any arbitrage bond (within the meaning of section 148).",
     "Any bond unless such bond meets the applicable requirements of section 149.",
     "For purposes of this section and part IV—",
     "The term “State or local bond” means an obligation of a State or political subdivision thereof.",
     "The term “State” includes the District of Columbia and any possession of the United States."]
  -- CA:17133@RTC17133.1989135226
  | .issuer =>
    ["Income which this state is prohibited from taxing includes interest on bonds issued by this state or a local government in this state, and the determination of whether a bond is issued by this state or a local government in this state shall be made without regard to (a) the source of payment of that bond or the security for that bond, public or private, and (b) whether or not public improvements are financed. If there is at any time following the original issuance of such a bond a separation in ownership between the bond and any right to receive interest on the bond (whether or not evidenced by a coupon), payments or accruals on that stripped bond and stripped coupon shall be treated in a manner consistent with Section 1286(d) of the Internal Revenue Code."]
  -- CA:17133.5@RTC17133.5.19863171
  | .saleBond =>
    ["The following phrase (or its substantial equivalent) in other codes or statutes does not exempt the gain or loss from the sale or transfer of bonds from the provisions of this part:",
     "“The issuance, transfer and interest income earned on any bonds issued by an agency (state or local) under this article (chapter, section, etc.) is exempt from taxation of every kind by any state or local entity.”"]
  -- CA:24314@RTC24314.19863172
  | .firmTransfer =>
    ["The following phrase (or its substantial equivalent) in other codes or statutes does not exempt the gain or loss from the sale or transfer of bonds from the provisions of this part:",
     "“The issuance, transfer and interest income earned on any bonds issued by an agency (state or local) under this article (chapter, section, etc.) is exempt from taxation of every kind by any state or local entity.”"]
  -- CA:17141@RTC17141.1983498140
  | .energy =>
    ["Gross income does not include income derived from an obligation of a Community Energy Authority established under the provisions of Part 3 (commencing with Section 52000) of Division 1 of Title 5 of the Government Code."]
  -- CA:17143@RTC17143.199998725
  | .override =>
    ["Sections 103 and 141 to 150, inclusive, of the Internal Revenue Code, relating to interest on governmental obligations, shall not apply."]
  -- CA:17145@RTC17145.20114902
  | .portfolio =>
    ["(a) A regulated investment company, as defined in Section 851 of the Internal Revenue Code, relating to definition of regulated investment company, or series thereof, is qualified to pay exempt-interest dividends to its shareholders if, at the close of each quarter of its taxable year, at least 50 percent of the value of its total assets consists of obligations which, when held by an individual, the interest therefrom is exempt from taxation by this state.",
     "(b) For purposes of this section:",
     "(1) “Aggregate reported amount” means the aggregate amount of dividends reported by the company under paragraph (4) as exempt-interest dividends for the taxable year (including exempt-interest dividends paid after the close of the taxable year described in Section 855 of the Internal Revenue Code).",
     "(2) “Excess reported amount” means the excess of the aggregate reported amount over the exempt interest of the company for the taxable year.",
     "(3) “Exempt interest” means, with respect to any regulated investment company, the excess of the amount of interest received by it during its taxable year on obligations, interest on which, if held by an individual, is exempt from taxation by this state, over the amounts that, if it were treated as an individual, would be disallowed as deductions under Section 17280 of this part or Section 171(a)(2) of the Internal Revenue Code.",
     "(4) (A) Except as provided in subparagraph (B), “exempt-interest dividend” means any dividend or part thereof (other than a capital gain dividend) paid by a regulated investment company or series thereof and reported by the company as an exempt-interest dividend in written statements furnished to its shareholders.",
     "(B) If the aggregate reported amount with respect to the company for any taxable year exceeds the exempt interest of the company for such taxable year, an exempt-interest dividend is the excess of the reported exempt-interest dividend amount over the excess reported amount which is allocable to such reported exempt-interest dividend amount.",
     "(C) (i) Except as provided in clause (ii), the excess reported amount (if any) which is allocable to the reported exempt-interest dividend amount is that portion of the excess reported amount which bears the same ratio to the excess reported amount as the reported exempt-interest dividend amount bears to the aggregate reported amount.",
     "(ii) In the case of a taxable year which does not begin and end in the same calendar year, if the post-December reported amount equals or exceeds the excess reported amount for such taxable year, clause (i) shall be applied by substituting “post-December reported amount” for “aggregate reported amount” and no excess reported amount shall be allocated to any dividend paid on or before December 31 of such taxable year.",
     "(5) “Post-December reported amount” means the aggregate reported amount determined by taking into account only dividends paid after December 31 of the taxable year.",
     "(6) “Reported exempt-interest dividend amount” means the amount reported to its shareholders under paragraph (4) as an exempt-interest dividend.",
     "(7) “Series” means a segregated portfolio of assets, the beneficial interest in which is owned by the holders of a class or series of stock of the regulated investment company that is preferred over all other classes or series with respect to that portfolio of assets.",
     "(8) “Value” means, with respect to securities (other than those of majority-owned subsidiaries) for which market quotations are readily available, the market value of those securities; and with respect to other securities and assets, fair market value as determined in good faith by the board of directors or trustees, except that in the case of securities of majority-owned subsidiaries that are investment companies, as defined in the Investment Company Act of 1940, that fair value shall not exceed market value or asset value, whichever is higher.",
     "(c) An exempt-interest dividend shall be treated by recipients thereof as an item of interest excludable from income.",
     "(d) In the case of a qualified fund of funds, as defined in Section 852(g)(2) of the Internal Revenue Code, relating to fund of funds, that fund shall be qualified to pay tax-exempt dividends to its shareholders without regard to whether that fund satisfies the requirements of subdivision (a).",
     "(e) The amendments made to this section by the act adding this subdivision shall apply to taxable years beginning on or after December 23, 2010."]
  -- US:852
  | .fund =>
    ["The provisions of this part (other than subsection (c) of this section) shall not be applicable to a regulated investment company for a taxable year unless—",
     "the deduction for dividends paid during the taxable year (as defined in section 561, but without regard to capital gain dividends) equals or exceeds the sum of—",
     "90 percent of its investment company taxable income for the taxable year determined without regard to subsection (b)(2)(D); and",
     "90 percent of the excess of (i) its interest income excludable from gross income under section 103(a) over (ii) its deductions disallowed under sections 265 and 171(a)(2), and",
     "either—",
     "the provisions of this part applied to the investment company for all taxable years ending on or after November 8, 1983 , or",
     "as of the close of the taxable year, the investment company has no earnings and profits accumulated in any taxable year to which the provisions of this part (or the corresponding provisions of prior law) did not apply to it.",
     "The Secretary may waive the requirements of paragraph (1) for any taxable year if the regulated investment company establishes to the satisfaction of the Secretary that it was unable to meet such requirements by reason of distributions previously made to meet the requirements of section 4982.",
     "There is hereby imposed for each taxable year upon the investment company taxable income of every regulated investment company a tax computed as provided in section 11, as though the investment company taxable income were the taxable income referred to in section 11.",
     "The investment company taxable income shall be the taxable income of the regulated investment company adjusted as follows:",
     "There shall be excluded the amount of the net capital gain, if any.",
     "The net operating loss deduction provided in section 172 shall not be allowed.",
     "The deductions for corporations provided in part VIII (except section 248) in subchapter B (section 241 and following, relating to the deduction for dividends received, etc.) shall not be allowed.",
     "The deduction for dividends paid (as defined in section 561) shall be allowed, but shall be computed without regard to capital gain dividends and exempt-interest dividends.",
     "The taxable income shall be computed without regard to section 443(b) (relating to computation of tax on change of annual accounting period).",
     "The taxable income shall be computed without regard to section 454(b) (relating to short-term obligations issued on a discount basis) if the company so elects in a manner prescribed by the Secretary.",
     "There shall be deducted an amount equal to the tax imposed by subsections (d)(2) and (i) of section 851 for the taxable year.",
     "There is hereby imposed for each taxable year in the case of every regulated investment company a tax, determined as provided in section 11(b), on the excess, if any, of the net capital gain over the deduction for dividends paid (as defined in section 561) determined with reference to capital gain dividends only.",
     "A capital gain dividend shall be treated by the shareholders as a gain from the sale or exchange of a capital asset held for more than 1 year.",
     "For purposes of this part—",
     "Except as provided in clause (ii), a capital gain dividend is any dividend, or part thereof, which is reported by the company as a capital gain dividend in written statements furnished to its shareholders.",
     "If the aggregate reported amount with respect to the company for any taxable year exceeds the net capital gain of the company for such taxable year, a capital gain dividend is the excess of—",
     "the reported capital gain dividend amount, over",
     "the excess reported amount which is allocable to such reported capital gain dividend amount.",
     "Except as provided in subclause (II), the excess reported amount (if any) which is allocable to the reported capital gain dividend amount is that portion of the excess reported amount which bears the same ratio to the excess reported amount as the reported capital gain dividend amount bears to the aggregate reported amount.",
     "In the case of any taxable year which does not begin and end in the same calendar year, if the post-December reported amount equals or exceeds the excess reported amount for such taxable year, subclause (I) shall be applied by substituting “post-December reported amount” for “aggregate reported amount” and no excess reported amount shall be allocated to any dividend paid on or before December 31 of such taxable year.",
     "For purposes of this subparagraph—",
     "The term “reported capital gain dividend amount” means the amount reported to its shareholders under clause (i) as a capital gain dividend.",
     "The term “excess reported amount” means the excess of the aggregate reported amount over the net capital gain of the company for the taxable year.",
     "The term “aggregate reported amount” means the aggregate amount of dividends reported by the company under clause (i) as capital gain dividends for the taxable year (including capital gain dividends paid after the close of the taxable year described in section 855).",
     "The term “post-December reported amount” means the aggregate reported amount determined by taking into account only dividends paid after December 31 of the taxable year.",
     "If there is an increase in the excess described in subparagraph (A) for the taxable year which results from a determination (as defined in section 860(e)), the company may, subject to the limitations of this subparagraph, increase the amount of capital gain dividends reported under clause (i).",
     "",
     "For special rule for certain losses after October 31, see paragraph (8).",
     "Every shareholder of a regulated investment company at the close of the company’s taxable year shall include, in computing his long-term capital gains in his return for his taxable year in which the last day of the company’s taxable year falls, such amount as the company shall designate in respect of such shares in a written notice mailed to its shareholders at any time prior to the expiration of 60 days after close of its taxable year, but the amount so includible by any shareholder shall not exceed that part of the amount subjected to tax in subparagraph (A) which he would have received if all of such amount had been distributed as capital gain dividends by the company to the holders of such shares at the close of its taxable year.",
     "For purposes of this title, every such shareholder shall be deemed to have paid, for his taxable year under clause (i), the tax imposed by subparagraph (A) on the amounts required by this subparagraph to be included in respect of such shares in computing his long-term capital gains for that year; and such shareholder shall be allowed credit or refund, as the case may be, for the tax so deemed to have been paid by him.",
     "The adjusted basis of such shares in the hands of the shareholder shall be increased, with respect to the amounts required by this subparagraph to be included in computing his long-term capital gains, by the difference between the amount of such includible gains and the tax deemed paid by such shareholder in respect of such shares under clause (ii).",
     "In the event of such designation the tax imposed by subparagraph (A) shall be paid by the regulated investment company within 30 days after close of its taxable year.",
     "The earnings and profits of such regulated investment company, and the earnings and profits of any such shareholder which is a corporation, shall be appropriately adjusted in accordance with regulations prescribed by the Secretary.",
     "In the case of a distribution to which section 897 does not apply by reason of the second sentence of section 897(h)(1), the amount of such distribution which would be included in computing long-term capital gains for the shareholder under subparagraph (B) or (D) (without regard to this subparagraph)—",
     "shall not be included in computing such shareholder’s long-term capital gains, and",
     "shall be included in such shareholder’s gross income as a dividend from the regulated investment company.",
     "If—",
     "subparagraph (B) or (D) of paragraph (3) provides that any amount with respect to any share is to be treated as long-term capital gain, and",
     "such share is held by the taxpayer for 6 months or less,",
     "then any loss (to the extent not disallowed under subparagraph (B)) on the sale or exchange of such share shall, to the extent of the amount described in clause (i), be treated as a long-term capital loss.",
     "If—",
     "a shareholder of a regulated investment company receives an exempt-interest dividend with respect to any share, and",
     "such share is held by the taxpayer for 6 months or less,",
     "then any loss on the sale or exchange of such share shall, to the extent of the amount of such exempt-interest dividend, be disallowed.",
     "For purposes of this paragraph, in determining the period for which the taxpayer has held any share of stock—",
     "the rules of paragraphs (3) and (4) of section 246(c) shall apply, and",
     "there shall not be taken into account any day which is more than 6 months after the date on which such share becomes ex-dividend.",
     "To the extent provided in regulations, subparagraphs (A) and (B) shall not apply to losses incurred on the sale or exchange of shares of stock in a regulated investment company pursuant to a plan which provides for the periodic liquidation of such shares.",
     "Except as otherwise provided by regulations, subparagraph (B) shall not apply with respect to a regular dividend paid by a regulated investment company which declares exempt-interest dividends on a daily basis in an amount equal to at least 90 percent of its net tax-exempt interest and distributes such dividends on a monthly or more frequent basis.",
     "In the case of a regulated investment company (other than a company described in clause (i)) which regularly distributes at least 90 percent of its net tax-exempt interest, the Secretary may by regulations prescribe that subparagraph (B) (and subparagraph (C) to the extent it relates to subparagraph (B)) shall be applied on the basis of a holding period requirement shorter than 6 months; except that such shorter holding period requirement shall not be shorter than the greater of 31 days or the period between regular distributions of exempt-interest dividends.",
     "If, at the close of each quarter of its taxable year, at least 50 percent of the value (as defined in section 851(c)(4)) of the total assets of the regulated investment company consists of obligations described in section 103(a), such company shall be qualified to pay exempt-interest dividends, as defined herein, to its shareholders.",
     "Except as provided in clause (ii), an exempt-interest dividend is any dividend or part thereof (other than a capital gain dividend) paid by a regulated investment company and reported by the company as an exempt-interest dividend in written statements furnished to its shareholders.",
     "If the aggregate reported amount with respect to the company for any taxable year exceeds the exempt interest of the company for such taxable year, an exempt-interest dividend is the excess of—",
     "the reported exempt-interest dividend amount, over",
     "the excess reported amount which is allocable to such reported exempt-interest dividend amount.",
     "Except as provided in subclause (II), the excess reported amount (if any) which is allocable to the reported exempt-interest dividend amount is that portion of the excess reported amount which bears the same ratio to the excess reported amount as the reported exempt-interest dividend amount bears to the aggregate reported amount.",
     "In the case of any taxable year which does not begin and end in the same calendar year, if the post-December reported amount equals or exceeds the excess reported amount for such taxable year, subclause (I) shall be applied by substituting “post-December reported amount” for “aggregate reported amount” and no excess reported amount shall be allocated to any dividend paid on or before December 31 of such taxable year.",
     "For purposes of this subparagraph—",
     "The term “reported exempt-interest dividend amount” means the amount reported to its shareholders under clause (i) as an exempt-interest dividend.",
     "The term “excess reported amount” means the excess of the aggregate reported amount over the exempt interest of the company for the taxable year.",
     "The term “aggregate reported amount” means the aggregate amount of dividends reported by the company under clause (i) as exempt-interest dividends for the taxable year (including exempt-interest dividends paid after the close of the taxable year described in section 855).",
     "The term “post-December reported amount” means the aggregate reported amount determined by taking into account only dividends paid after December 31 of the taxable year.",
     "The term “exempt interest” means, with respect to any regulated investment company, the excess of the amount of interest excludable from gross income under section 103(a) over the amounts disallowed as deductions under sections 265 and 171(a)(2).",
     "An exempt-interest dividend shall be treated by the shareholders for all purposes of this subtitle as an item of interest excludable from gross income under section 103(a). Such purposes include but are not limited to—",
     "the determination of gross income and taxable income,",
     "the determination of distributable net income under subchapter J,",
     "the allowance of, or calculation of the amount of, any credit or deduction, and",
     "the determination of the basis in the hands of any shareholder of any share of stock of the company.",
     "Section 311(b) shall not apply to any distribution by a regulated investment company to which this part applies, if such distribution is in redemption of its stock upon the demand of the shareholder.",
     "For purposes of this title, any dividend declared by a regulated investment company in October, November, or December of any calendar year and payable to shareholders of record on a specified date in such a month shall be deemed—",
     "to have been received by each shareholder on December 31 of such calendar year, and",
     "to have been paid by such company on December 31 of such calendar year (or, if earlier, as provided in section 855).",
     "The preceding sentence shall apply only if such dividend is actually paid by the company during January of the following calendar year.",
     "Except as otherwise provided by the Secretary, a regulated investment company may elect for any taxable year to treat any portion of any qualified late-year loss for such taxable year as arising on the first day of the following taxable year for purposes of this title.",
     "For purposes of this paragraph, the term “qualified late-year loss” means—",
     "any post-October capital loss, and",
     "any late-year ordinary loss.",
     "For purposes of this paragraph, the term “post-October capital loss” means—",
     "any net capital loss attributable to the portion of the taxable year after October 31, or",
     "if there is no such loss—",
     "any net long-term capital loss attributable to such portion of the taxable year, or",
     "any net short-term capital loss attributable to such portion of the taxable year.",
     "For purposes of this paragraph, the term “late-year ordinary loss” means the sum of any post-October specified loss and any post-December ordinary loss.",
     "For purposes of this paragraph, the term “post-October specified loss” means the excess (if any) of—",
     "the specified losses (as defined in section 4982(e)(5)(B)(ii)) attributable to the portion of the taxable year after October 31, over",
     "the specified gains (as defined in section 4982(e)(5)(B)(i)) attributable to such portion of the taxable year.",
     "For purposes of this paragraph, the term “post-December ordinary loss” means the excess (if any) of—",
     "the ordinary losses not described in subparagraph (E)(i) and attributable to the portion of the taxable year after December 31, over",
     "the ordinary income not described in subparagraph (E)(ii) and attributable to such portion of the taxable year.",
     "In the case of a company to which an election under section 4982(e)(4) applies—",
     "if such company’s taxable year ends with the month of November, the amount of qualified late-year losses (if any) shall be computed without regard to any income, gain, or loss described in subparagraphs (C) and (E), and",
     "if such company’s taxable year ends with the month of December, subparagraph (A) shall not apply.",
     "For purposes of this title, if a regulated investment company is the holder of record of any share of stock on the record date for any dividend payable with respect to such stock, such dividend shall be included in gross income by such company as of the later of—",
     "the date such share became ex-dividend with respect to such dividend, or",
     "the date such company acquired such share.",
     "If a regulated investment company has a net capital loss for any taxable year—",
     "such net capital loss shall not be taken into account for purposes of determining the company’s earnings and profits, and",
     "any capital loss arising on the first day of the next taxable year by reason of clause (ii) or (iii) of section 1212(a)(3)(A) shall be treated as so arising for purposes of determining earnings and profits.",
     "The earnings and profits of a regulated investment company for any taxable year (but not its accumulated earnings and profits) shall not be reduced by any amount which is not allowable as a deduction (other than by reason of section 265 or 171(a)(2)) in computing its taxable income for such taxable year.",
     "Clause (i) shall not apply to a net capital loss to which subparagraph (A) applies.",
     "For purposes of applying this chapter to distributions made by a regulated investment company with respect to any calendar year, the earnings and profits of such company shall be determined without regard to any net capital loss attributable to the portion of the taxable year after October 31, without regard to any late-year ordinary loss (as defined in subsection (b)(8)(D)), without regard to any capital loss arising on the first day of the taxable year by reason of clauses (ii) and (iii) of section 1212(a)(3)(A), and with such other adjustments as the Secretary may prescribe. The preceding sentence shall apply—",
     "only to the extent that the amount distributed by the company with respect to the calendar year does not exceed the required distribution for such calendar year (as determined under section 4982 by substituting “100 percent” for each percentage set forth in section 4982(b)(1)), and",
     "except as provided in regulations, only if an election under section 4982(e)(4) is not in effect with respect to such company.",
     "Any distribution which is made in order to comply with the requirements of subsection (a)(2)(B)—",
     "shall be treated for purposes of this subsection and subsection (a)(2)(B) as made from earnings and profits which, but for the distribution, would result in a failure to meet such requirements (and allocated to such earnings on a first-in, first-out basis), and",
     "to the extent treated under subparagraph (A) as made from accumulated earnings and profits, shall not be treated as a distribution for purposes of subsection (b)(2)(D) and section 855.",
     "For purposes of this subsection, the term “regulated investment company” includes a domestic corporation which is a regulated investment company determined without regard to the requirements of subsection (a).",
     "In the case of a unit investment trust—",
     "which is registered under the Investment Company Act of 1940 ( 15 U.S.C. 80a–1 and following) and issues periodic payment plan certificates (as defined in such Act), and",
     "substantially all of the assets of which consist of securities issued by a management company (as defined in such Act),",
     "section 562(c) (relating to preferential dividends) shall not apply to a distribution by such trust to a holder of an interest in such trust in redemption of part or all of such interest, with respect to the capital gain net income of such trust attributable to such redemption.",
     "If—",
     "there is a determination that the provisions of this part do not apply to an investment company for any taxable year (hereinafter in this subsection referred to as the “non-RIC year”), and",
     "such investment company meets the distribution requirements of paragraph (2) with respect to the non-RIC year,",
     "for purposes of applying subsection (a)(2) to subsequent taxable years, the provisions of this part shall be treated as applying to such investment company for the non-RIC year. If the determination under subparagraph (A) is solely as a result of the failure to meet the requirements of subsection (a)(2), the preceding sentence shall also apply for purposes of applying subsection (a)(2) to the non-RIC year and the amount referred to in paragraph (2)(A)(i) shall be the portion of the accumulated earnings and profits which resulted in such failure.",
     "The distribution requirements of this paragraph are met with respect to any non-RIC year if, within the 90-day period beginning on the date of the determination (or within such longer period as the Secretary may permit), the investment company makes 1 or more qualified designated distributions and the amount of such distributions is not less than the excess of—",
     "the portion of the accumulated earnings and profits of the investment company (as of the date of the determination) which are attributable to the non-RIC year, over",
     "any interest payable under paragraph (3).",
     "For purposes of this paragraph, the term “qualified designated distribution” means any distribution made by the investment company if—",
     "section 301 applies to such distribution, and",
     "such distribution is designated (at such time and in such manner as the Secretary shall by regulations prescribe) as being taken into account under this paragraph with respect to the non-RIC year.",
     "Any qualified designated distribution shall not be included in the amount of dividends paid for purposes of computing the dividends paid deduction for any taxable year.",
     "If paragraph (1) applies to any non-RIC year of an investment company, such investment company shall pay interest at the underpayment rate established under section 6621—",
     "on an amount equal to 50 percent of the amount referred to in paragraph (2)(A)(i),",
     "for the period—",
     "which begins on the last day prescribed for payment of the tax imposed for the non-RIC year (determined without regard to extensions), and",
     "which ends on the date the determination is made.",
     "Any interest payable under subparagraph (A) may be assessed and collected at any time during the period during which any tax imposed for the taxable year in which the determination is made may be assessed and collected.",
     "The provisions of this subsection shall not apply if the determination contains a finding that the failure to meet any requirement of this part was due to fraud with intent to evade tax.",
     "For purposes of this subsection, the term “determination” has the meaning given to such term by section 860(e). Such term also includes a determination by the investment company filed with the Secretary that the provisions of this part do not apply to the investment company for a taxable year.",
     "If—",
     "the taxpayer incurs a load charge in acquiring stock in a regulated investment company and, by reason of incurring such charge or making such acquisition, the taxpayer acquires a reinvestment right,",
     "such stock is disposed of before the 91st day after the date on which such stock was acquired, and",
     "the taxpayer acquires, during the period beginning on the date of the disposition referred to in subparagraph (B) and ending on January 31 of the calendar year following the calendar year that includes the date of such disposition, stock in such regulated investment company or in another regulated investment company and the otherwise applicable load charge is reduced by reason of the reinvestment right,",
     "the load charge referred to in subparagraph (A) (to the extent it does not exceed the reduction referred to in subparagraph (C)) shall not be taken into account for purposes of determining the amount of gain or loss on the disposition referred to in subparagraph (B). To the extent such charge is not taken into account in determining the amount of such gain or loss, such charge shall be treated as incurred in connection with the acquisition referred to in subparagraph (C) (including for purposes of reapplying this paragraph).",
     "For purposes of this subsection—",
     "The term “load charge” means any sales or similar charge incurred by a person in acquiring stock of a regulated investment company. Such term does not include any charge incurred by reason of the reinvestment of a dividend.",
     "The term “reinvestment right” means any right to acquire stock of 1 or more regulated investment companies without the payment of a load charge or with the payment of a reduced charge.",
     "If the taxpayer acquires stock in a regulated investment company from another person in a transaction in which gain or loss is not recognized, the taxpayer shall succeed to the treatment of such other person under this subsection.",
     "In the case of a qualified fund of funds—",
     "such fund shall be qualified to pay exempt-interest dividends to its shareholders without regard to whether such fund satisfies the requirements of the first sentence of subsection (b)(5), and",
     "such fund may elect the application of section 853 (relating to foreign tax credit allowed to shareholders) without regard to the requirement of subsection (a)(1) thereof.",
     "For purposes of this subsection, the term “qualified fund of funds” means a regulated investment company if (at the close of each quarter of the taxable year) at least 50 percent of the value of its total assets is represented by interests in other regulated investment companies."]
  -- US:139L
  | .rural =>
    ["Gross income shall not include 25 percent of the interest received by a qualified lender on any qualified real estate loan.",
     "For purposes of this section, the term “qualified lender” means—",
     "any bank or savings association the deposits of which are insured under the Federal Deposit Insurance Act ( 12 U.S.C. 1811 et seq.),",
     "any State- or federally-regulated insurance company,",
     "any entity wholly owned, directly or indirectly, by a company that is treated as a bank holding company for purposes of section 8 of the International Banking Act of 1978 ( 12 U.S.C. 3106 ) if—",
     "such entity is organized, incorporated, or established under the laws of the United States or any State, and",
     "the principal place of business of such entity is in the United States (including any territory of the United States),",
     "any entity wholly owned, directly or indirectly, by a company that is considered an insurance holding company under the laws of any State if such entity satisfies the requirements described in subparagraphs (A) and (B) of paragraph (3), and",
     "with respect to interest received on a qualified real estate loan secured by real estate described in subsection (c)(3)(A), any federally chartered instrumentality of the United States established under section 8.1(a) of the Farm Credit Act of 1971 ( 12 U.S.C. 2279aa–1(a) ).",
     "For purposes of this section—",
     "The term “qualified real estate loan” means any loan—",
     "secured by—",
     "rural or agricultural real estate, or",
     "a leasehold mortgage (with a status as a lien) on rural or agricultural real estate,",
     "made to a person other than a specified foreign entity (as defined in section 7701(a)(51)), and",
     "made after the date of the enactment of this section.",
     "For purposes of the preceding sentence, the determination of whether property securing such loan is rural or agricultural real estate shall be made as of the time the interest income on such loan is accrued.",
     "For purposes of subparagraphs (A) and (C) of paragraph (1), a loan shall not be treated as made after the date of the enactment of this section to the extent that the proceeds of such loan are used to refinance a loan which was made on or before the date of the enactment of this section (or, in the case of any series of refinancings, the original loan was made on or before such date).",
     "The term “rural or agricultural real estate” means—",
     "any real property which is substantially used for the production of one or more agricultural products,",
     "any real property which is substantially used in the trade or business of fishing or seafood processing, and",
     "any aquaculture facility.",
     "Such term shall not include any property which is not located in a State or a possession of the United States.",
     "The term “aquaculture facility” means any land, structure, or other appurtenance that is used for aquaculture (including any hatchery, rearing pond, raceway, pen, or incubator).",
     "In the case of any qualified real estate loan, section 265 shall be applied—",
     "by treating any qualified real estate loan for purposes of subsection (a)(2) thereof as an obligation the interest on which is wholly exempt from the taxes imposed by this subtitle,",
     "by substituting “25 percent of the interest on indebtedness” for “Interest on indebtedness” in such subsection (a)(2),",
     "by treating 25 percent of the adjusted basis of any qualified real estate loan as adjusted basis of a tax-exempt obligation described in subsection (b)(4)(B) thereof, and",
     "by substituting “25 percent of the amount of such indebtedness” for “the amount of such indebtedness” in subsection (b)(6)(A)(a)(ii) 1 1 So in original. Probably should be “(b)(6)(A)(ii)”. thereof."]
  -- US:128
  | .contribution =>
    ["Gross income of an employee does not include amounts paid by the employer as a contribution to the Trump account of such employee or of any dependent of such employee if the amounts are paid or incurred pursuant to a program which is described in subsection (c).",
     "The amount which may be excluded under subsection (a) with respect to any employee shall not exceed $2,500.",
     "In the case of any taxable year beginning after 2027, the $2,500 amount in paragraph (1) shall be increased by an amount equal to—",
     "such dollar amount, multiplied by",
     "the cost-of-living adjustment determined under section 1(f)(3) for the calendar year in which the taxable year begins by substituting “calendar year 2026” for “calendar year 2016” in subparagraph (A)(ii) thereof.",
     "If any increase determined under subparagraph (A) is not a multiple of $100, such increase shall be rounded to the next lowest multiple of $100.",
     "For purposes of this section, a Trump account contribution program is a separate written plan of an employer for the exclusive benefit of his employees to provide contributions to the Trump accounts of such employees or dependents of such employees which meets requirements similar to the requirements of paragraphs (2), (3), (6), (7), and (8) of section 129(d)."]
  -- CA:17151.1@RTC17151.1.2026854
  | .matchRule =>
    ["For taxable years beginning on or after January 1, 2026, Section 128 of the Internal Revenue Code, relating to employer contributions to 530A accounts, added by Section 70204(b)(1) of Public Law 119-21, shall apply."]
  -- US:139J
  | .grant =>
    ["Gross income of an account beneficiary shall not include any qualified general contribution to a Trump account of the account beneficiary.",
     "Any term used in this section which is used in section 530A shall have the meaning given such term under section 530A."]
  -- CA:17151.2@RTC17151.2.2026855
  | .matching =>
    ["For taxable years beginning on or after January 1, 2026, Section 139J of the Internal Revenue Code, relating to certain contributions to 530A accounts, added by Section 70204(c)(1) of Public Law 119-21, shall apply."]
  -- US:530A
  | .account =>
    ["Except as provided in this section or under regulations or guidance established by the Secretary, a Trump account shall be treated for purposes of this title in the same manner as an individual retirement account under section 408(a).",
     "For purposes of this section—",
     "The term “Trump account” means an individual retirement account (as defined in section 408(a)) which is not designated as a Roth IRA and which meets the following requirements:",
     "The account—",
     "is created or organized by the Secretary for the exclusive benefit of an eligible individual or such eligible individual’s beneficiaries, or",
     "is—",
     "created or organized in the United States for the exclusive benefit of an individual who has not attained the age of 18 before the end of the calendar year, or such individual’s beneficiaries, and",
     "funded by a qualified rollover contribution.",
     "The account is designated (in such manner as the Secretary shall prescribe) at the time of the establishment of the account as a Trump account.",
     "The written governing instrument creating the account meets the following requirements:",
     "No contribution will be accepted—",
     "before the date that is 12 months after the date of the enactment of this section, or",
     "in the case of a contribution made in any calendar year before the calendar year in which the account beneficiary attains age 18, if such contribution would result in aggregate contributions (other than exempt contributions) for such calendar year in excess of the contribution limit specified in subsection (c)(2)(A).",
     "Except as provided in subsection (d), no distribution will be allowed before the first day of the calendar year in which the account beneficiary attains age 18.",
     "No part of the account funds will be invested in any asset other than an eligible investment during any period before the first day of the calendar year in which the account beneficiary attains age 18.",
     "The term “eligible individual” means any individual—",
     "who has not attained the age of 18 before the close of the calendar year in which the election under subparagraph (C) is made,",
     "for whom a social security number (within the meaning of section 24(h)(7)) has been issued before the date on which an election under subsection 1 1 So in original. Probably should be “subparagraph”. (C) is made, and",
     "for whom—",
     "an election is made under this subparagraph by the Secretary if the Secretary determines (based on information available to the Secretary from tax returns or otherwise) that such individual meets the requirements of subparagraphs (A) and (B) and no prior election has been made for such individual under clause (ii), or",
     "an election is made under this subparagraph by a person other than the Secretary (at such time and in such manner as the Secretary may prescribe) for the establishment of a Trump account if no prior election has been made for such individual under clause (i).",
     "The term “eligible investment” means any mutual fund or exchange traded fund which—",
     "tracks the returns of a qualified index,",
     "does not use leverage,",
     "does not have annual fees and expenses of more than 0.1 percent of the balance of the investment in the fund, and",
     "meets such other criteria as the Secretary determines appropriate for purposes of this section.",
     "The term “qualified index” means—",
     "the Standard and Poor’s 500 stock market index, or",
     "any other index—",
     "which is comprised of equity investments in primarily United States companies, and",
     "for which regulated futures contracts (as defined in section 1256(g)(1)) are traded on a qualified board or exchange (as defined in section 1256(g)(7)).",
     "Such term shall not include any industry or sector-specific index, but may include an index based on market capitalization.",
     "The term “account beneficiary” means the individual on whose behalf the Trump account was established.",
     "No deduction shall be allowed under section 219 for any contribution which is made before the first day of the calendar year in which the account beneficiary attains age 18.",
     "In the case of any contribution made before the calendar year in which the account beneficiary attains age 18—",
     "The aggregate amount of contributions (other than exempt contributions) for such calendar year shall not exceed $5,000.",
     "For purposes of this paragraph, the term “exempt contribution” means—",
     "a qualified rollover contribution,",
     "any qualified general contribution, or",
     "any contribution provided under section 6434.",
     "In the case of any taxable year after 2027, the $5,000 amount under subparagraph (A) shall be increased by an amount equal to—",
     "such dollar amount, multiplied by",
     "the cost-of-living adjustment determined under section 1(f)(3) for the calendar year in which the taxable year begins, determined by substituting “calendar year 2026” for “calendar year 2016” in subparagraph (A)(ii) thereof.",
     "If any increase under this subparagraph is not a multiple of $100, such amount shall be rounded to the next lowest multiple of $100.",
     "Section 219(f)(3) shall not apply to any contribution made to a Trump account for any taxable year ending before the calendar year in which the account beneficiary attains age 18.",
     "Except as otherwise provided in this subsection, no distribution shall be allowed before the first day of the calendar year in which the account beneficiary attains age 18.",
     "For purposes of applying section 72 to any amount distributed from a Trump account, the investment in the contract shall not include—",
     "any qualified general contribution,",
     "any contribution provided under section 6434, and",
     "the amount of any contribution which is excluded from gross income under section 128.",
     "Paragraph (1) shall not apply to any distribution which is a qualified rollover contribution and the amount of such distribution shall not be included in the gross income of the beneficiary.",
     "Paragraph (1) shall not apply to any distribution which is a qualified ABLE rollover contribution and the amount of such distribution shall not be included in the gross income of the beneficiary.",
     "For purposes of this section, the term “qualified ABLE rollover contribution” means an amount which is paid during the calendar year in which the account beneficiary attains age 17 in a direct trustee-to-trustee transfer from a Trump account maintained for the benefit of the account beneficiary to an ABLE account (as defined in section 529A(e)(6)) for the benefit of the such account beneficiary, but only if the amount of such payment is equal to the entire balance of the Trump account from which the payment is made.",
     "In the case of any contribution which is made before the calendar year in which the account beneficiary attains age 18 and which is in excess of the limitation in effect under subsection (c)(2)(A) for the calendar year—",
     "paragraph (1) shall not apply to the distribution of such excess,",
     "the amount of such distribution shall not be included in gross income of the account beneficiary, and",
     "the tax imposed by this chapter on the distributee for the taxable year in which the distribution is made shall be increased by 100 percent of the amount of net income attributable to such excess (determined without regard to subparagraph (B)).",
     "If, by reason of the death of the account beneficiary before the first day of the calendar year in which the account beneficiary attains age 18, any person acquires the account beneficiary’s interest in the Trump account—",
     "paragraph (1) shall not apply,",
     "such account shall cease to be a Trump account as of the date of death, and",
     "an amount equal to the fair market value of the assets (reduced by the investment in the contract) in such account on such date shall—",
     "if such person is not the estate of such beneficiary, be includible in such person’s gross income for the taxable year which includes such date, or",
     "if such person is the estate of such beneficiary, be includible in such beneficiary’s gross income for the last taxable year of such beneficiary.",
     "For purposes of this section, the term “qualified rollover contribution” means an amount which is paid in a direct trustee-to-trustee transfer from a Trump account maintained for the benefit of the account beneficiary to a Trump account maintained for such beneficiary, but only if the amount of such payment is equal to the entire balance of the Trump account from which the payment is made.",
     "For purposes of this section—",
     "The term “qualified general contribution” means any contribution which—",
     "is made by the Secretary pursuant to a general funding contribution,",
     "is made to the Trump account of an account beneficiary in the qualified class of account beneficiaries specified in the general funding contribution, and",
     "is in an amount which is equal to the ratio of—",
     "the amount of such general funding contribution, to",
     "the number of account beneficiaries in such qualified class.",
     "The term “general funding contribution” means a contribution which—",
     "is made by—",
     "an entity described in section 170(c)(1) (other than a possession of the United States or a political subdivision thereof) or an Indian tribal government, or",
     "an organization described in section 501(c)(3) and exempt from tax under section 501(a), and",
     "which specifies a qualified class of account beneficiaries to whom such contribution is to be distributed.",
     "The term “qualified class” means any of the following:",
     "All account beneficiaries who have not attained the age of 18 before the close of the calendar year in which the contribution is made.",
     "All account beneficiaries who have not attained the age of 18 before the close of the calendar year in which the contribution is made and who reside in one or more States or other qualified geographic areas specified by the terms of the general funding contribution.",
     "All account beneficiaries who have not attained the age of 18 before the close of the calendar year in which the contribution is made and who were born in one or more calendar years specified by the terms of the general funding contribution.",
     "The term “qualified geographic area” means any geographic area in which not less than 5,000 account beneficiaries reside and which is designated by the Secretary as a qualified geographic area under this subparagraph.",
     "In the case of any Trump account created or organized by the Secretary, the Secretary shall take into account the following criteria in selecting the trustee:",
     "The history of reliability and regulatory compliance of the trustee.",
     "The customer service experience of the trustee.",
     "The costs imposed by the trustee on the account or the account beneficiary.",
     "The rules of subsections (k) and (p) of section 408 shall not apply to a Trump account, and the rules of subsections (d) and (i) of section 408 shall not apply to a Trump account for any taxable year beginning before the calendar year in which the account beneficiary attains age 18.",
     "In the case of a Trump account, section 408(h) shall be applied by substituting “a Trump account described in section 530A(b)(1)” for “an individual retirement account described in subsection (a)”.",
     "In the case of any taxable year beginning before the first day of the calendar year in which the account beneficiary attains age 18, a contribution to a Trump account shall not be taken into account in applying any contribution limit to any individual retirement plan other than a Trump account.",
     "Section 408(d)(2) shall be applied separately with respect to Trump Accounts 1 1 So in original. Probably should not be capitalized. and other individual retirement plans.",
     "For purposes of applying section 4973(b) to a Trump account for any taxable year beginning before the first day of the calendar year in which the account beneficiary attains age 18, the term “excess contributions” means the sum of—",
     "the amount by which the amount contributed to the account for the calendar year in which taxable year begins exceeds the amount permitted to be contributed to the account under subsection (c)(2), and",
     "the amount determined under this paragraph for the preceding taxable year.",
     "For purposes of this paragraph, the excess contributions for a taxable year are reduced by the distributions to which subsection (d)(5) applies that are made during the taxable year or by the date prescribed by law (including extensions of time) for filing the account beneficiary’s return for the taxable year.",
     "The trustee of a Trump account shall make such reports regarding such account to the Secretary and to the beneficiary of the account at such time and in such manner as may be required by the Secretary. Such reports shall include information with respect to—",
     "contributions (including the amount and source of any contribution in excess of $25 made from a person other than the Secretary, the account beneficiary, or the parent or legal guardian of the account beneficiary),",
     "distributions (including distributions which are qualified rollover contributions),",
     "the fair market value of the account,",
     "the investment in the contract with respect to such account, and",
     "such other matters as the Secretary may require.",
     "Not later than 30 days after the date of any qualified rollover contribution, the trustee of the Trump account to which the contribution was made shall make a report to the Secretary. Such report shall include—",
     "the name, address, and social security number of the account beneficiary,",
     "the name and address of such trustee,",
     "the account number,",
     "the routing number of the trustee, and",
     "such other information as the Secretary may require.",
     "This subsection shall not apply to any period after the calendar year in which the beneficiary attains age 17."]
  -- US:6434
  | .starter =>
    ["In the case of an individual who makes an election under this section with respect to an eligible child of the individual, such eligible child shall be treated as making a payment against the tax imposed by subtitle A (for the taxable year for which the election was made) in an amount equal to $1,000.",
     "The amount treated as a payment under subsection (a) shall be paid by the Secretary to the Trump account with respect to which such eligible child is the account beneficiary.",
     "For purposes of this section, the term “eligible child” means a qualifying child (as defined in section 152(c))—",
     "who is born after December 31, 2024 , and before January 1, 2029 ,",
     "with respect to whom no prior election has been made under this section by such individual or any other individual, and",
     "who is a United States citizen.",
     "An election under this section shall be made at such time and in such manner as the Secretary shall provide.",
     "This section shall not apply to any taxpayer unless such individual includes with the election made under this section the social security number of the eligible child with respect to whom the election is made.",
     "For purposes of paragraph (1), the term “social security number” shall have the meaning given such term in section 24(h)(7), determined by substituting “before the date of the election made under section 6434” for “before the due date of 1 1 So in original. Probably should be “for”. such return” in subparagraph (B) thereof.",
     "Any payment made to any individual under this section shall not be—",
     "subject to reduction or offset pursuant to subsection (c), (d), (e), or (f) of section 6402 or any similar authority permitting offset, or",
     "reduced or offset by other assessed Federal taxes that would otherwise be subject to levy or collection.",
     "The period determined under section 6611(a) with respect to any payment under this section shall not begin before January 1, 2028 .",
     "In the case of any possession of the United States with a mirror code tax system (as defined in section 24(k)), this section shall not be treated as part of the income tax laws of the United States for purposes of determining the income tax law of such possession unless such possession elects to have this section be so treated.",
     "For purposes of this section, the terms “Trump account” and “account beneficiary” have the meaning given such terms in section 530A(b)."]
  -- CA:17509.5@RTC17509.5.2026856
  | .adopted =>
    ["(a) For taxable years beginning on or after January 1, 2026, Section 530A of the Internal Revenue Code, relating to 530A accounts, added by Section 70204(a)(1) of Public Law 119-21, shall apply, except as otherwise provided.",
     "(b) The amount of the additional tax imposed under Section 530A(d)(2) of the Internal Revenue Code, relating to tax treatment of allowable distributions, as applicable for federal income tax purposes for the same taxable year, shall be computed using a rate of 2.5 percent in lieu of the rate provided in that section.",
     "(c) Section 530A(d)(5)(C) of the Internal Revenue Code, relating to distributions of excess contributions, shall not apply.",
     "(d) Section 530A(g) of the Internal Revenue Code, relating to trustee selection, shall not apply.",
     "(e) A copy of the report required to be filed with the Secretary of the Treasury under Section 530A(i) of the Internal Revenue Code, relating to reports, shall be filed with the Franchise Tax Board at the same time and in the same manner as specified in that section."]
  -- US:25F
  | .school =>
    ["In the case of an individual who is a citizen or resident of the United States (within the meaning of section 7701(a)(9)), there shall be allowed as a credit against the tax imposed by this chapter for the taxable year an amount equal to the aggregate amount of qualified contributions made by the taxpayer during the taxable year.",
     "The credit allowed under subsection (a) to any taxpayer for any taxable year shall not exceed $1,700.",
     "The amount allowed as a credit under subsection (a) for a taxable year shall be reduced by the amount allowed as a credit on any State tax return of the taxpayer for qualified contributions made by the taxpayer during the taxable year.",
     "For purposes of this section—",
     "The term “covered State” means one of the States, or the District of Columbia, that, for a calendar year, voluntarily elects to participate under this section and to identify scholarship granting organizations in the State, in accordance with subsection (g).",
     "The term “eligible student” means an individual who—",
     "is a member of a household with an income which, for the calendar year prior to the date of the application for a scholarship, is not greater than 300 percent of the area median gross income (as such term is used in section 42), and",
     "is eligible to enroll in a public elementary or secondary school.",
     "The term “qualified contribution” means a charitable contribution of cash to a scholarship granting organization that uses the contribution to fund scholarships for eligible students solely within the State in which the organization is listed pursuant to subsection (g).",
     "The term “qualified elementary or secondary education expense” means any expense of an eligible student which is described in section 530(b)(3)(A).",
     "The term “scholarship granting organization” means any organization—",
     "which—",
     "is described in section 501(c)(3) and exempt from tax under section 501(a), and",
     "is not a private foundation,",
     "which prevents the co-mingling of qualified contributions with other amounts by maintaining one or more separate accounts exclusively for qualified contributions,",
     "which satisfies the requirements of subsection (d), and",
     "which is included on the list submitted for the applicable covered State under subsection (g) for the applicable year.",
     "An organization meets the requirements of this subsection if—",
     "such organization provides scholarships to 10 or more students who do not all attend the same school,",
     "such organization spends not less than 90 percent of the income of the organization on scholarships for eligible students,",
     "such organization does not provide scholarships for any expenses other than qualified elementary or secondary education expenses,",
     "such organization provides a scholarship to eligible students with a priority for—",
     "students awarded a scholarship the previous school year, and",
     "after application of clause (i), any eligible students who have a sibling who was awarded a scholarship from such organization,",
     "such organization does not earmark or set aside contributions for scholarships on behalf of any particular student, and",
     "such organization—",
     "verifies the annual household income and family size of eligible students who apply for scholarships to ensure such students meet the requirement of subsection (c)(2)(A), and",
     "limits the awarding of scholarships to eligible students who are a member of a household for which the income does not exceed the amount established under subsection (c)(2)(A).",
     "A scholarship granting organization may not award a scholarship to any disqualified person.",
     "For purposes of this paragraph, a disqualified person shall be determined pursuant to rules similar to the rules of section 4946.",
     "Any qualified contribution for which a credit is allowed under this section shall not be taken into account as a charitable contribution for purposes of section 170.",
     "If the credit allowable under subsection (a) for any taxable year exceeds the limitation imposed by section 26(a) for such taxable year reduced by the sum of the credits allowable under this subpart (other than this section, section 23, and section 25D), such excess shall be carried to the succeeding taxable year and added to the credit allowable under subsection (a) for such taxable year.",
     "No credit may be carried forward under this subsection to any taxable year following the fifth taxable year after the taxable year in which the credit arose. For purposes of the preceding sentence, credits shall be treated as used on a first-in first-out basis.",
     "Not later than January 1 of each calendar year (or, with respect to the first calendar year for which this section applies, as early as practicable), a State that voluntarily elects to participate under this section shall provide to the Secretary a list of the scholarship granting organizations that meet the requirements described in subsection (c)(5) and are located in the State.",
     "The election under this paragraph shall be made by the Governor of the State or by such other individual, agency, or entity as is designated under State law to make such elections on behalf of the State with respect to Federal tax benefits.",
     "Each list submitted under paragraph (1) shall include a certification that the individual, agency, or entity submitting such list on behalf of the State has the authority to perform this function.",
     "The Secretary shall issue such regulations or other guidance as the Secretary determines necessary to carry out the purposes of this section, including regulations or other guidance—",
     "providing for enforcement of the requirements under subsections (d) and (g), and",
     "with respect to recordkeeping or information reporting for purposes of administering the requirements of this section."]
  -- US:139K
  | .student =>
    ["In the case of an individual, gross income shall not include any amounts provided to such individual or any dependent of such individual pursuant to a scholarship for qualified elementary or secondary education expenses of an eligible student which is provided by a scholarship granting organization.",
     "In this section, the terms “qualified elementary or secondary education expense”, “eligible student”, and “scholarship granting organization” have the same meaning given such terms under section 25F(c)."]
  -- US:56@GPO2014
  | .preTcja =>
    ["(a) Adjustments applicable to all taxpayers",
     "In determining the amount of the alternative minimum taxable income for any taxable year the following treatment shall apply (in lieu of the treatment applicable for purposes of computing the regular tax):",
     "(1) Depreciation",
     "(A) In general",
     "(i) Property other than certain personal property",
     "Except as provided in clause (ii), the depreciation deduction allowable under section 167 with respect to any tangible property placed in service after December 31, 1986, shall be determined under the alternative system of section 168(g). In the case of property placed in service after December 31, 1998, the preceding sentence shall not apply but clause (ii) shall continue to apply.",
     "(ii) 150-percent declining balance method for certain property",
     "The method of depreciation used shall be—",
     "(I) the 150 percent declining balance method,",
     "(II) switching to the straight line method for the 1st taxable year for which using the straight line method with respect to the adjusted basis as of the beginning of the year will yield a higher allowance.",
     "The preceding sentence shall not apply to any section 1250 property (as defined in section 1250(c)) (and the straight line method shall be used for such section 1250 property) or to any other property if the depreciation deduction determined under section 168 with respect to such other property for purposes of the regular tax is determined by using the straight line method.",
     "(B) Exception for certain property",
     "This paragraph shall not apply to property described in paragraph (1), (2), (3), or (4) of section 168(f), or in section 168(e)(3)(C)(iv).",
     "(C) Coordination with transitional rules",
     "(i) In general",
     "This paragraph shall not apply to property placed in service after December 31, 1986, to which the amendments made by section 201 of the Tax Reform Act of 1986 do not apply by reason of section 203, 204, or 251(d) of such Act.",
     "(ii) Treatment of certain property placed in service before 1987",
     "This paragraph shall apply to any property to which the amendments made by section 201 of the Tax Reform Act of 1986 apply by reason of an election under section 203(a)(1)(B) of such Act without regard to the requirement of subparagraph (A) that the property be placed in service after December 31, 1986.",
     "(D) Normalization rules",
     "With respect to public utility property described in section 168(i)(10), the Secretary shall prescribe the requirements of a normalization method of accounting for this section.",
     "(2) Mining exploration and development costs",
     "(A) In general",
     "With respect to each mine or other natural deposit (other than an oil, gas, or geothermal well) of the taxpayer, the amount allowable as a deduction under section 616(a) or 617(a) (determined without regard to section 291(b)) in computing the regular tax for costs paid or incurred after December 31, 1986, shall be capitalized and amortized ratably over the 10-year period beginning with the taxable year in which the expenditures were made.",
     "(B) Loss allowed",
     "If a loss is sustained with respect to any property described in subparagraph (A), a deduction shall be allowed for the expenditures described in subparagraph (A) for the taxable year in which such loss is sustained in an amount equal to the lesser of—",
     "(i) the amount allowable under section 165(a) for the expenditures if they had remained capitalized, or",
     "(ii) the amount of such expenditures which have not previously been amortized under subparagraph (A).",
     "(3) Treatment of certain long-term contracts",
     "In the case of any long-term contract entered into by the taxpayer on or after March 1, 1986, the taxable income from such contract shall be determined under the percentage of completion method of accounting (as modified by section 460(b)). For purposes of the preceding sentence, in the case of a contract described in section 460(e)(1), the percentage of the contract completed shall be determined under section 460(b)(1) by using the simplified procedures for allocation of costs prescribed under section 460(b)(3). The first sentence of this paragraph shall not apply to any home construction contract (as defined in section 460(e)(6)).",
     "(4) Alternative tax net operating loss deduction",
     "The alternative tax net operating loss deduction shall be allowed in lieu of the net operating loss deduction allowed under section 172.",
     "(5) Pollution control facilities",
     "In the case of any certified pollution control facility placed in service after December 31, 1986, the deduction allowable under section 169 (without regard to section 291) shall be determined under the alternative system of section 168(g). In the case of such a facility placed in service after December 31, 1998, such deduction shall be determined under section 168 using the straight line method.",
     "(6) Adjusted basis",
     "The adjusted basis of any property to which paragraph (1) or (5) applies (or with respect to which there are any expenditures to which paragraph (2) or subsection (b)(2) applies) shall be determined on the basis of the treatment prescribed in paragraph (1), (2), or (5), or subsection (b)(2), whichever applies.",
     "(7) Section 87 not applicable",
     "Section 87 (relating to alcohol fuel credit) shall not apply.",
     "(b) Adjustments applicable to individuals",
     "In determining the amount of the alternative minimum taxable income of any taxpayer (other than a corporation), the following treatment shall apply (in lieu of the treatment applicable for purposes of computing the regular tax):",
     "(1) Limitation on deductions",
     "(A) In general",
     "No deduction shall be allowed—",
     "(i) for any miscellaneous itemized deduction (as defined in section 67(b)), or",
     "(ii) for any taxes described in paragraph (1), (2), or (3) of section 164(a) or clause (ii) of section 164(b)(5)(A).",
     "Clause (ii) shall not apply to any amount allowable in computing adjusted gross income.",
     "(B) Medical expenses",
     "In determining the amount allowable as a deduction under section 213, subsection (a) of section 213 shall be applied without regard to subsection (f) of such section.",
     "(C) Interest",
     "In determining the amount allowable as a deduction for interest, subsections (d) and (h) of section 163 shall apply, except that—",
     "(i) in lieu of the exception under section 163(h)(2)(D), the term \"personal interest\" shall not include any qualified housing interest (as defined in subsection (e)),",
     "(ii) interest on any specified private activity bond (and any amount treated as interest on a specified private activity bond under section 57(a)(5)(B)), and any deduction referred to in section 57(a)(5)(A), shall be treated as includible in gross income (or as deductible) for purposes of applying section 163(d),",
     "(iii) in lieu of the exception under section 163(d)(3)(B)(i), the term \"investment interest\" shall not include any qualified housing interest (as defined in subsection (e)), and",
     "(iv) the adjustments of this section and sections 57 and 58 shall apply in determining net investment income under section 163(d).",
     "(D) Treatment of certain recoveries",
     "No recovery of any tax to which subparagraph (A)(ii) applied shall be included in gross income for purposes of determining alternative minimum taxable income.",
     "(E) Standard deduction and deduction for personal exemptions not allowed",
     "The standard deduction under section 63(c), the deduction for personal exemptions under section 151, and the deduction under section 642(b) shall not be allowed. The preceding sentence shall not apply to so much of the standard deduction as is determined under subparagraphs (D) and (E) 1 of section 63(c)(1).",
     "(F) Section 68 not applicable",
     "Section 68 shall not apply.",
     "(2) Circulation and research and experimental expenditures",
     "(A) In general",
     "The amount allowable as a deduction under section 173 or 174(a) in computing the regular tax for amounts paid or incurred after December 31, 1986, shall be capitalized and—",
     "(i) in the case of circulation expenditures described in section 173, shall be amortized ratably over the 3-year period beginning with the taxable year in which the expenditures were made, or",
     "(ii) in the case of research and experimental expenditures described in section 174(a), shall be amortized ratably over the 10-year period beginning with the taxable year in which the expenditures were made.",
     "(B) Loss allowed",
     "If a loss is sustained with respect to any property described in subparagraph (A), a deduction shall be allowed for the expenditures described in subparagraph (A) for the taxable year in which such loss is sustained in an amount equal to the lesser of—",
     "(i) the amount allowable under section 165(a) for the expenditures if they had remained capitalized, or",
     "(ii) the amount of such expenditures which have not previously been amortized under subparagraph (A).",
     "(C) Special rule for personal holding companies",
     "In the case of circulation expenditures described in section 173, the adjustments provided in this paragraph shall apply also to a personal holding company (as defined in section 542).",
     "(D) Exception for certain research and experimental expenditures",
     "If the taxpayer materially participates (within the meaning of section 469(h)) in an activity, this paragraph shall not apply to any amount allowable as a deduction under section 174(a) for expenditures paid or incurred in connection with such activity.",
     "(3) Treatment of incentive stock options",
     "Section 421 shall not apply to the transfer of stock acquired pursuant to the exercise of an incentive stock option (as defined in section 422). Section 422(c)(2) shall apply in any case where the disposition and the inclusion for purposes of this part are within the same taxable year and such section shall not apply in any other case. The adjusted basis of any stock so acquired shall be determined on the basis of the treatment prescribed by this paragraph.",
     "(c) Adjustments applicable to corporations",
     "In determining the amount of the alternative minimum taxable income of a corporation, the following treatment shall apply:",
     "(1) Adjustment for adjusted current earnings",
     "Alternative minimum taxable income shall be adjusted as provided in subsection (g).",
     "(2) Merchant marine capital construction funds",
     "In the case of a capital construction fund established under chapter 535 of title 46, United States Code—",
     "(A) subparagraphs (A), (B), and (C) of section 7518(c)(1) (and the corresponding provisions of such chapter 535) shall not apply to—",
     "(i) any amount deposited in such fund after December 31, 1986, or",
     "(ii) any earnings (including gains and losses) after December 31, 1986, on amounts in such fund, and",
     "(B) no reduction in basis shall be made under section 7518(f) (or the corresponding provisions of such chapter 535) with respect to the withdrawal from the fund of any amount to which subparagraph (A) applies.",
     "For purposes of this paragraph, any withdrawal of deposits or earnings from the fund shall be treated as allocable first to deposits made before (and earnings received or accrued before) January 1, 1987.",
     "(3) Special deduction for certain organizations not allowed",
     "The deduction determined under section 833(b) shall not be allowed.",
     "(d) Alternative tax net operating loss deduction defined",
     "(1) In general",
     "For purposes of subsection (a)(4), the term \"alternative tax net operating loss deduction\" means the net operating loss deduction allowable for the taxable year under section 172, except that—",
     "(A) the amount of such deduction shall not exceed the sum of—",
     "(i) the lesser of—",
     "(I) the amount of such deduction attributable to net operating losses (other than the deduction described in clause (ii)(I)), or",
     "(II) 90 percent of alternative minimum taxable income determined without regard to such deduction and the deduction under section 199, plus",
     "(ii) the lesser of—",
     "(I) the amount of such deduction attributable to an applicable net operating loss with respect to which an election is made under section 172(b)(1)(H),1 or",
     "(II) alternative minimum taxable income determined without regard to such deduction and the deduction under section 199 reduced by the amount determined under clause (i), and",
     "(B) in determining the amount of such deduction—",
     "(i) the net operating loss (within the meaning of section 172(c)) for any loss year shall be adjusted as provided in paragraph (2), and",
     "(ii) appropriate adjustments in the application of section 172(b)(2) shall be made to take into account the limitation of subparagraph (A).",
     "(2) Adjustments to net operating loss computation",
     "(A) Post-1986 loss years",
     "In the case of a loss year beginning after December 31, 1986, the net operating loss for such year under section 172(c) shall—",
     "(i) be determined with the adjustments provided in this section and section 58, and",
     "(ii) be reduced by the items of tax preference determined under section 57 for such year.",
     "An item of tax preference shall be taken into account under clause (ii) only to the extent such item increased the amount of the net operating loss for the taxable year under section 172(c).",
     "(B) Pre-1987 years",
     "In the case of loss years beginning before January 1, 1987, the amount of the net operating loss which may be carried over to taxable years beginning after December 31, 1986, for purposes of paragraph (2), shall be equal to the amount which may be carried from the loss year to the first taxable year of the taxpayer beginning after December 31, 1986.",
     "(e) Qualified housing interest",
     "For purposes of this part—",
     "(1) In general",
     "The term \"qualified housing interest\" means interest which is qualified residence interest (as defined in section 163(h)(3)) and is paid or accrued during the taxable year on indebtedness which is incurred in acquiring, constructing, or substantially improving any property which—",
     "(A) is the principal residence (within the meaning of section 121) of the taxpayer at the time such interest accrues, or",
     "(B) is a qualified dwelling which is a qualified residence (within the meaning of section 163(h)(4)).",
     "Such term also includes interest on any indebtedness resulting from the refinancing of indebtedness meeting the requirements of the preceding sentence; but only to the extent that the amount of the indebtedness resulting from such refinancing does not exceed the amount of the refinanced indebtedness immediately before the refinancing.",
     "(2) Qualified dwelling",
     "The term \"qualified dwelling\" means any—",
     "(A) house,",
     "(B) apartment,",
     "(C) condominium, or",
     "(D) mobile home not used on a transient basis (within the meaning of section 7701(a)(19)(C)(v)),",
     "including all structures or other property appurtenant thereto.",
     "(3) Special rule for indebtedness incurred before July 1, 1982",
     "The term \"qualified housing interest\" includes interest which is qualified residence interest (as defined in section 163(h)(3)) and is paid or accrued on indebtedness which—",
     "(A) was incurred by the taxpayer before July 1, 1982, and",
     "(B) is secured by property which, at the time such indebtedness was incurred, was—",
     "(i) the principal residence (within the meaning of section 121) of the taxpayer, or",
     "(ii) a qualified dwelling used by the taxpayer (or any member of his family (within the meaning of section 267(c)(4))).",
     "[(f) Repealed. Pub. L. 101–508, title XI, §11801(a)(3), Nov. 5, 1990, 104 Stat. 1388–520]",
     "(g) Adjustments based on adjusted current earnings",
     "(1) In general",
     "The alternative minimum taxable income of any corporation for any taxable year shall be increased by 75 percent of the excess (if any) of—",
     "(A) the adjusted current earnings of the corporation, over",
     "(B) the alternative minimum taxable income (determined without regard to this subsection and the alternative tax net operating loss deduction).",
     "(2) Allowance of negative adjustments",
     "(A) In general",
     "The alternative minimum taxable income for any corporation of any taxable year, shall be reduced by 75 percent of the excess (if any) of—",
     "(i) the amount referred to in subparagraph (B) of paragraph (1), over",
     "(ii) the amount referred to in subparagraph (A) of paragraph (1).",
     "(B) Limitation",
     "The reduction under subparagraph (A) for any taxable year shall not exceed the excess (if any) of—",
     "(i) the aggregate increases in alternative minimum taxable income under paragraph (1) for prior taxable years, over",
     "(ii) the aggregate reductions under subparagraph (A) of this paragraph for prior taxable years.",
     "(3) Adjusted current earnings",
     "For purposes of this subsection, the term \"adjusted current earnings\" means the alternative minimum taxable income for the taxable year—",
     "(A) determined with the adjustments provided in paragraph (4), and",
     "(B) determined without regard to this subsection and the alternative tax net operating loss deduction.",
     "(4) Adjustments",
     "In determining adjusted current earnings, the following adjustments shall apply:",
     "(A) Depreciation",
     "(i) Property placed in service after 1989",
     "The depreciation deduction with respect to any property placed in service in a taxable year beginning after 1989 shall be determined under the alternative system of section 168(g). The preceding sentence shall not apply to any property placed in service after December 31, 1993, and the depreciation deduction with respect to such property shall be determined under the rules of subsection (a)(1)(A).",
     "(ii) Property to which new ACRS system applies",
     "In the case of any property to which the amendments made by section 201 of the Tax Reform Act of 1986 apply and which is placed in service in a taxable year beginning before 1990, the depreciation deduction shall be determined—",
     "(I) by taking into account the adjusted basis of such property (as determined for purposes of computing alternative minimum taxable income) as of the close of the last taxable year beginning before January 1, 1990, and",
     "(II) by using the straight-line method over the remainder of the recovery period applicable to such property under the alternative system of section 168(g).",
     "(iii) Property to which original ACRS system applies",
     "In the case of any property to which section 168 (as in effect on the day before the date of the enactment of the Tax Reform Act of 1986 and without regard to subsection (d)(1)(A)(ii) thereof) applies and which is placed in service in a taxable year beginning before 1990, the depreciation deduction shall be determined—",
     "(I) by taking into account the adjusted basis of such property (as determined for purposes of computing the regular tax) as of the close of the last taxable year beginning before January 1, 1990, and",
     "(II) by using the straight line method over the remainder of the recovery period which would apply to such property under the alternative system of section 168(g).",
     "(iv) Property placed in service before 1981",
     "In the case of any property not described in clause (i), (ii), or (iii), the amount allowable as depreciation or amortization with respect to such property shall be determined in the same manner as for purposes of computing taxable income.",
     "(v) Special rule for certain property",
     "In the case of any property described in paragraph (1), (2), (3), or (4) of section 168(f), the amount of depreciation allowable for purposes of the regular tax shall be treated as the amount allowable under the alternative system of section 168(g).",
     "(B) Inclusion of items included for purposes of computing earnings and profits",
     "(i) In general",
     "In the case of any amount which is excluded from gross income for purposes of computing alternative minimum taxable income but is taken into account in determining the amount of earnings and profits—",
     "(I) such amount shall be included in income in the same manner as if such amount were includible in gross income for purposes of computing alternative minimum taxable income, and",
     "(II) the amount of such income shall be reduced by any deduction which would have been allowable in computing alternative minimum taxable income if such amount were includible in gross income.",
     "The preceding sentence shall not apply in the case of any amount excluded from gross income under section 108 (or the corresponding provisions of prior law) or under section 139A or 1357. In the case of any insurance company taxable under section 831(b), this clause shall not apply to any amount not described in section 834(b).",
     "(ii) Inclusion of buildup in life insurance contracts",
     "In the case of any life insurance contract—",
     "(I) the income on such contract (as determined under section 7702(g)) for any taxable year shall be treated as includible in gross income for such year, and",
     "(II) there shall be allowed as a deduction that portion of any premium which is attributable to insurance coverage.",
     "(iii) Tax exempt interest on certain housing bonds",
     "Clause (i) shall not apply in the case of any interest on a bond to which section 57(a)(5)(C)(iii) applies.",
     "(iv) Tax exempt interest on bonds issued in 2009 and 2010",
     "(I) In general",
     "Clause (i) shall not apply in the case of any interest on a bond issued after December 31, 2008, and before January 1, 2011.",
     "(II) Treatment of refunding bonds",
     "For purposes of subclause (I), a refunding bond (whether a current or advance refunding) shall be treated as issued on the date of the issuance of the refunded bond (or in the case of a series of refundings, the original bond).",
     "(III) Exception for certain refunding bonds",
     "Subclause (II) shall not apply to any refunding bond which is issued to refund any bond which was issued after December 31, 2003, and before January 1, 2009.",
     "(C) Disallowance of items not deductible in computing earnings and profits",
     "(i) In general",
     "A deduction shall not be allowed for any item if such item would not be deductible for any taxable year for purposes of computing earnings and profits.",
     "(ii) Special rule for certain dividends",
     "(I) In general",
     "Clause (i) shall not apply to any deduction allowable under section 243 or 245 for any dividend which is a 100-percent dividend or which is received from a 20-percent owned corporation (as defined in section 243(c)(2)), but only to the extent such dividend is attributable to income of the paying corporation which is subject to tax under this chapter (determined after the application of sections 30A, 936 (including subsections (a)(4), (i), and (j) thereof) and 921 (as in effect before its repeal by the FSC Repeal and Extraterritorial Income Exclusion Act of 2000)).",
     "(II) 100-percent dividend",
     "For purposes of subclause (I), the term \"100 percent dividend\" means any dividend if the percentage used for purposes of determining the amount allowable as a deduction under section 243 or 245 with respect to such dividend is 100 percent.",
     "(iii) Treatment of taxes on dividends from 936 corporations",
     "(I) In general",
     "For purposes of determining the alternative minimum foreign tax credit, 75 percent of any withholding or income tax paid to a possession of the United States with respect to dividends received from a corporation eligible for the credit provided by section 936 shall be treated as a tax paid to a foreign country by the corporation receiving the dividend.",
     "(II) Limitation",
     "If the aggregate amount of the dividends referred to in subclause (I) for any taxable year exceeds the excess referred to in paragraph (1), the amount treated as tax paid to a foreign country under subclause (I) shall not exceed the amount which would be so treated without regard to this subclause multiplied by a fraction the numerator of which is the excess referred to in paragraph (1) and the denominator of which is the aggregate amount of such dividends.",
     "(III) Treatment of taxes imposed on 936 corporation",
     "For purposes of this clause, taxes paid by any corporation eligible for the credit provided by section 936 to a possession of the United States shall be treated as a withholding tax paid with respect to any dividend paid by such corporation to the extent such taxes would be treated as paid by the corporation receiving the dividend under rules similar to the rules of section 902 (and the amount of any such dividend shall be increased by the amount so treated).",
     "(IV) Separate application of foreign tax credit limitations",
     "In determining the alternative minimum foreign tax credit, section 904(d) shall be applied as if dividends from a corporation eligible for the credit provided by section 936 were a separate category of income referred to in a subparagraph of section 904(d)(1).",
     "(V) Coordination with limitation on 936 credit",
     "Any reference in this clause to a dividend received from a corporation eligible for the credit provided by section 936 shall be treated as a reference to the portion of any such dividend for which the dividends received deduction is disallowed under clause (i) after the application of clause (ii)(I).",
     "(VI) Application to section 30A corporations",
     "References in this clause to section 936 shall be treated as including references to section 30A.",
     "(iv) Special rule for certain dividends received by certain cooperatives",
     "In the case of an organization to which part I of subchapter T (relating to tax treatment of cooperatives) applies which is engaged in the marketing of agricultural or horticultural products, clause (i) shall not apply to any amount allowable as a deduction under section 245(c).",
     "(v) Deduction for domestic production",
     "Clause (i) shall not apply to any amount allowable as a deduction under section 199.",
     "(vi) Special rule for certain distributions from controlled foreign corporations",
     "Clause (i) shall not apply to any deduction allowable under section 965.",
     "(D) Certain other earnings and profits adjustments",
     "(i) Intangible drilling costs",
     "The adjustments provided in section 312(n)(2)(A) shall apply in the case of amounts paid or incurred in taxable years beginning after December 31, 1989. In the case of a taxpayer other than an integrated oil company (as defined in section 291(b)(4)), in the case of any oil or gas well, this clause shall not apply in the case of amounts paid or incurred in taxable years beginning after December 31, 1992.",
     "(ii) Certain amortization provisions not to apply",
     "Sections 173 and 248 shall not apply to expenditures paid or incurred in taxable years beginning after December 31, 1989.",
     "(iii) LIFO inventory adjustments",
     "The adjustments provided in section 312(n)(4) shall apply, but only with respect to taxable years beginning after December 31, 1989.",
     "(iv) Installment sales",
     "In the case of any installment sale in a taxable year beginning after December 31, 1989, adjusted current earnings shall be computed as if the corporation did not use the installment method. The preceding sentence shall not apply to the applicable percentage (as determined under section 453A) of the gain from any installment sale with respect to which section 453A(a)(1) applies.",
     "(E) Disallowance of loss on exchange of debt pools",
     "No loss shall be recognized on the exchange of any pool of debt obligations for another pool of debt obligations having substantially the same effective interest rates and maturities.",
     "(F) Depletion",
     "(i) In general",
     "The allowance for depletion with respect to any property placed in service in a taxable year beginning after December 31, 1989, shall be cost depletion determined under section 611.",
     "(ii) Exception for independent oil and gas producers and royalty owners",
     "Clause (i) (and subparagraph (C)(i)) shall not apply to any deduction for depletion computed in accordance with section 613A(c).",
     "(G) Treatment of certain ownership changes",
     "If—",
     "(i) there is an ownership change (within the meaning of section 382) in a taxable year beginning after 1989 with respect to any corporation, and",
     "(ii) there is a net unrealized built-in loss (within the meaning of section 382(h)) with respect to such corporation,",
     "then the adjusted basis of each asset of such corporation (immediately after the ownership change) shall be its proportionate share (determined on the basis of respective fair market values) of the fair market value of the assets of such corporation (determined under section 382(h)) immediately before the ownership change.",
     "(H) Adjusted basis",
     "The adjusted basis of any property with respect to which an adjustment under this paragraph applies shall be determined by applying the treatment prescribed in this paragraph.",
     "(I) Treatment of charitable contributions",
     "Notwithstanding subparagraphs (B) and (C), no adjustment related to the earnings and profits effects of any charitable contribution shall be made in computing adjusted current earnings.",
     "(5) Other definitions",
     "For purposes of paragraph (4)—",
     "(A) Earnings and profits",
     "The term \"earnings and profits\" means earnings and profits computed for purposes of subchapter C.",
     "(B) Treatment of alternative minimum taxable income",
     "The treatment of any item for purposes of computing alternative minimum taxable income shall be determined without regard to this subsection.",
     "(6) Exception for certain corporations",
     "This subsection shall not apply to any S corporation, regulated investment company, real estate investment trust, or REMIC."]
  -- CA:17156.1@RTC17156.1.20176551
  | .historic =>
    ["(a) Section 304(a) as added by Public Law 114-113, which is codified as Section 139F of the Internal Revenue Code, relating to certain amounts received by wrongfully incarcerated individuals, shall apply.",
     "(b) This section shall apply to taxable years beginning before, on, or after January 1, 2018.",
     "(c) If the credit or refund of any overpayment of tax resulting from the application of this section to a period before January 1, 2018, is prevented as of such date by the operation of any law or rule of law (including res judicata), such credit or refund may nevertheless be allowed or made if the claim therefor is filed before the close of the one-year period beginning on January 1, 2018."]
end TaxLaw.ProtectedLaw
