import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.CorporateEarningsRpiiCoverageLaw
open Lean

inductive Code where
  | coverage953
  | classification954
  | overseas982
  | currency985
  | translated986
  | remit987
  | applicable989
  | domestic991
  | status992
  | deals993
  | commission994
  | owners995
  | priority996
  | basis997
  | deferred965
  | tax17207
  | tax24347z5
  | tax17207z2
  | tax24347z7
  | tax17207z3
  | tax24347z8
  | tax17207z6
  | tax24347z9
  | tax17207z7
  | tax24347z6
  | tax17207z8
  | tax24347z10
  | tax17207z11
  | tax24347z11
  | tax17207z12
  | tax24347z12
  | tax17207z13
  | tax24347z13
  | tax17207z4
  | tax24347z4
  | tax24347z14
  | tax17138z5
  | tax17138z6
  | tax17138z7
  | tax24309z1
  | tax24309z2
  | tax24309z3
  | tax24309z6
  | tax24309z7
  | tax17138z4
  | tax24308z8
  | tax17157z5
  | tax24309z9
  | tax24308z10
  | tax17158z2
  | tax24308z2
  | tax17158z3
  | tax24308z3
  | tax17131z8
  | tax24308z6
  | tax17131z16
  | tax24308z4
  | tax17131z17
  | tax24308z5y2022320
  | tax17131z20
  | tax17138z2
  | tax24308z9
  | tax17158z1
  | tax24311
  | tax17158
  | tax24312
  | tax24310z5
  | tax17138z1
  | tax24308z1
  | tax17138z3
  | tax24308z7
  | tax17135z5
  | tax24308z5y1994223
  | tax17136
  | tax24308
  | tax24326
  | tax17133z5
  | tax24314
  | tax24310
  | tax24251
  | tax24271
  | tax24272z5
  | tax17088z3
  | tax24273
  | tax24273z5
  | tax17086
  | tax24305
  | tax24307
  | tax24309z5
  | tax24320
  | tax24321
  | tax24324
  | tax17140
  | tax24306
  | tax17140z3
  | tax23711
  | tax17140z4
  | tax23711z4
  | tax23036
  | tax23036z2
  | tax17039z3
  | tax23036z3
  | tax17039z4
  | tax23036z4
  | tax17039z5
  | tax23036z5
  | tax17039z6
  | tax23036z6
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .coverage953 => "US:953"
  | .classification954 => "US:954"
  | .overseas982 => "US:982"
  | .currency985 => "US:985"
  | .translated986 => "US:986"
  | .remit987 => "US:987"
  | .applicable989 => "US:989"
  | .domestic991 => "US:991"
  | .status992 => "US:992"
  | .deals993 => "US:993"
  | .commission994 => "US:994"
  | .owners995 => "US:995"
  | .priority996 => "US:996"
  | .basis997 => "US:997"
  | .deferred965 => "US:965"
  | .tax17207 => "17207"
  | .tax24347z5 => "24347.5"
  | .tax17207z2 => "17207.2"
  | .tax24347z7 => "24347.7"
  | .tax17207z3 => "17207.3"
  | .tax24347z8 => "24347.8"
  | .tax17207z6 => "17207.6"
  | .tax24347z9 => "24347.9"
  | .tax17207z7 => "17207.7"
  | .tax24347z6 => "24347.6"
  | .tax17207z8 => "17207.8"
  | .tax24347z10 => "24347.10"
  | .tax17207z11 => "17207.11"
  | .tax24347z11 => "24347.11"
  | .tax17207z12 => "17207.12"
  | .tax24347z12 => "24347.12"
  | .tax17207z13 => "17207.13"
  | .tax24347z13 => "24347.13"
  | .tax17207z4 => "17207.4"
  | .tax24347z4 => "24347.4"
  | .tax24347z14 => "24347.14"
  | .tax17138z5 => "17138.5"
  | .tax17138z6 => "17138.6"
  | .tax17138z7 => "17138.7"
  | .tax24309z1 => "24309.1"
  | .tax24309z2 => "24309.2"
  | .tax24309z3 => "24309.3"
  | .tax24309z6 => "24309.6"
  | .tax24309z7 => "24309.7"
  | .tax17138z4 => "17138.4"
  | .tax24308z8 => "24308.8"
  | .tax17157z5 => "17157.5"
  | .tax24309z9 => "24309.9"
  | .tax24308z10 => "24308.10"
  | .tax17158z2 => "17158.2"
  | .tax24308z2 => "24308.2"
  | .tax17158z3 => "17158.3"
  | .tax24308z3 => "24308.3"
  | .tax17131z8 => "17131.8"
  | .tax24308z6 => "24308.6"
  | .tax17131z16 => "17131.16"
  | .tax24308z4 => "24308.4"
  | .tax17131z17 => "17131.17"
  | .tax24308z5y2022320 => "24308.5@RTC24308.5.2022320"
  | .tax17131z20 => "17131.20"
  | .tax17138z2 => "17138.2"
  | .tax24308z9 => "24308.9"
  | .tax17158z1 => "17158.1"
  | .tax24311 => "24311"
  | .tax17158 => "17158"
  | .tax24312 => "24312"
  | .tax24310z5 => "24310.5"
  | .tax17138z1 => "17138.1"
  | .tax24308z1 => "24308.1"
  | .tax17138z3 => "17138.3"
  | .tax24308z7 => "24308.7"
  | .tax17135z5 => "17135.5"
  | .tax24308z5y1994223 => "24308.5@RTC24308.5.1994223"
  | .tax17136 => "17136"
  | .tax24308 => "24308"
  | .tax24326 => "24326"
  | .tax17133z5 => "17133.5"
  | .tax24314 => "24314"
  | .tax24310 => "24310"
  | .tax24251 => "24251"
  | .tax24271 => "24271"
  | .tax24272z5 => "24272.5"
  | .tax17088z3 => "17088.3"
  | .tax24273 => "24273"
  | .tax24273z5 => "24273.5"
  | .tax17086 => "17086"
  | .tax24305 => "24305"
  | .tax24307 => "24307"
  | .tax24309z5 => "24309.5"
  | .tax24320 => "24320"
  | .tax24321 => "24321"
  | .tax24324 => "24324"
  | .tax17140 => "17140"
  | .tax24306 => "24306"
  | .tax17140z3 => "17140.3"
  | .tax23711 => "23711"
  | .tax17140z4 => "17140.4"
  | .tax23711z4 => "23711.4"
  | .tax23036 => "23036"
  | .tax23036z2 => "23036.2"
  | .tax17039z3 => "17039.3"
  | .tax23036z3 => "23036.3"
  | .tax17039z4 => "17039.4"
  | .tax23036z4 => "23036.4"
  | .tax17039z5 => "17039.5"
  | .tax23036z5 => "23036.5"
  | .tax17039z6 => "17039.6"
  | .tax23036z6 => "23036.6"

def Code.words : Code → List String
  -- US:953
  | .coverage953 =>
    ["For purposes of section 952(a)(1), the term “insurance income” means any income which—",
    "is attributable to the issuing (or reinsuring) of an insurance or annuity contract, and",
    "would (subject to the modifications provided by subsection (b)) be taxed under subchapter L of this chapter if such income were the income of a domestic insurance company.",
    "Such term shall not include any exempt insurance income (as defined in subsection (e)).",
    "For purposes of subsection (a)—",
    "The following provisions of subchapter L shall not apply:",
    "So much of section 805(a)(8) as relates to the deduction allowed under section 172.",
    "Section 832(c)(5) (relating to certain capital losses).",
    "The items referred to in—",
    "section 803(a)(1) (relating to gross amount of premiums and other considerations),",
    "section 803(a)(2) (relating to net decrease in reserves),",
    "section 805(a)(2) (relating to net increase in reserves), and",
    "section 832(b)(4) (relating to premiums earned on insurance contracts),",
    "shall be taken into account only to the extent they are in respect of any reinsurance or the issuing of any insurance or annuity contract described in subsection (a)(1).",
    "Reserves for any insurance or annuity contract shall be determined in the same manner as under section 954(i).",
    "All items of income, expenses, losses, and deductions shall be properly allocated or apportioned under regulations prescribed by the Secretary.",
    "For purposes only of taking into account related person insurance income—",
    "the term “United States shareholder” means, with respect to any foreign corporation, a United States person (as defined in section 957(c)) who owns (within the meaning of section 958(a)) any stock of the foreign corporation,",
    "the term “controlled foreign corporation” has the meaning given to such term by section 957(a) determined by substituting “25 percent or more” for “more than 50 percent”, and",
    "the pro rata share referred to in section 951(a)(1)(A) shall be determined under paragraph (5) of this subsection.",
    "For purposes of this subsection, the term “related person insurance income” means any insurance income (within the meaning of subsection (a)) attributable to a policy of insurance or reinsurance with respect to which the person (directly or indirectly) insured is a United States shareholder in the foreign corporation or a related person to such a shareholder.",
    "Paragraph (1) shall not apply to any foreign corporation if at all times during the taxable year of such foreign corporation—",
    "less than 20 percent of the total combined voting power of all classes of stock of such corporation entitled to vote, and",
    "less than 20 percent of the total value of such corporation,",
    "is owned (directly or indirectly under the principles of section 883(c)(4)) by persons who are (directly or indirectly) insured under any policy of insurance or reinsurance issued by such corporation or who are related persons to any such person.",
    "Paragraph (1) shall not apply to any foreign corporation for a taxable year of such corporation if the related person insurance income (determined on a gross basis) of such corporation for such taxable year is less than 20 percent of its insurance income (as so determined) for such taxable year determined without regard to those provisions of subsection (a)(1) which limit insurance income to income from countries other than the country in which the corporation was created or organized.",
    "Paragraph (1) shall not apply to any foreign corporation for any taxable year if—",
    "such corporation elects (at such time and in such manner as the Secretary may prescribe)—",
    "to treat its related person insurance income for such taxable year as income effectively connected with the conduct of a trade or business in the United States, and",
    "to waive all benefits (other than with respect to section 884) with respect to related person insurance income granted by the United States under any treaty between the United States and any foreign country, and",
    "such corporation meets such requirements as the Secretary shall prescribe to ensure that the tax imposed by this chapter on such income is paid.",
    "An election under this subparagraph made for any taxable year shall not be effective if the corporation (or any predecessor thereof) was a disqualified corporation for the taxable year for which the election was made or for any prior taxable year beginning after 1986.",
    "Except as provided in subclause (II), any election under subparagraph (C) shall apply to the taxable year for which made and all subsequent taxable years unless revoked with the consent of the Secretary.",
    "If a foreign corporation which made an election under subparagraph (C) for any taxable year is a disqualified corporation for any subsequent taxable year, such election shall not apply to any taxable year beginning after such subsequent taxable year.",
    "The tax imposed by section 4371 shall not apply with respect to any related person insurance income treated as effectively connected with the conduct of a trade or business within the United States under subparagraph (C).",
    "For purposes of this paragraph the term “disqualified corporation” means, with respect to any taxable year, any foreign corporation which is a controlled foreign corporation for an uninterrupted period of 30 days or more during such taxable year (determined without regard to this subsection) but only if a United States shareholder (determined without regard to this subsection) owns (within the meaning of section 958(a)) stock in such corporation at some time during such taxable year.",
    "In the case of a mutual insurance company—",
    "this subsection shall apply,",
    "policyholders of such company shall be treated as shareholders, and",
    "appropriate adjustments in the application of this subpart shall be made under regulations prescribed by the Secretary.",
    "The pro rata share determined under this paragraph for any United States shareholder is the lesser of—",
    "the amount which would be determined under paragraph (2) of section 951(a) if—",
    "only related person insurance income were taken into account,",
    "stock owned (within the meaning of section 958(a)) by United States shareholders on the last day of the taxable year were the only stock in the foreign corporation, and",
    "only distributions received by United States shareholders were taken into account under subparagraph (B) of such paragraph (2), or",
    "the amount which would be determined under paragraph (2) of section 951(a) if the entire earnings and profits of the foreign corporation for the taxable year were subpart F income.",
    "The Secretary shall prescribe regulations providing for such modifications to the provisions of this subpart as may be necessary or appropriate by reason of subparagraph (A).",
    "For purposes of this subsection—",
    "Except as provided in subparagraph (B), the term “related person” has the meaning given such term by section 954(d)(3).",
    "In the case of any policy of insurance covering liability arising from services performed as a director, officer, or employee of a corporation or as a partner or employee of a partnership, the person performing such services and the entity for which such services are performed shall be treated as related persons.",
    "For purposes of section 1248, if any person is (or would be but for paragraph (3)) treated under paragraph (1) as a United States shareholder with respect to any foreign corporation which would be taxed under subchapter L if it were a domestic corporation and which is (or would be but for paragraph (3)) treated under paragraph (1) as a controlled foreign corporation—",
    "such person shall be treated as meeting the stock ownership requirements of section 1248(a)(2) with respect to such foreign corporation, and",
    "such foreign corporation shall be treated as a controlled foreign corporation.",
    "The Secretary shall prescribe such regulations as may be necessary to carry out the purposes of this subsection, including—",
    "regulations preventing the avoidance of this subsection through cross insurance arrangements or otherwise, and",
    "regulations which may provide that a person will not be treated as a United States shareholder under paragraph (1) with respect to any foreign corporation if neither such person (nor any related person to such person) is (directly or indirectly) insured under any policy of insurance or reinsurance issued by such foreign corporation.",
    "If—",
    "a foreign corporation is a controlled foreign corporation (as defined in section 957(a) by substituting “25 percent or more” for “more than 50 percent” and by using the definition of United States shareholder under 953(c)(1)(A)),",
    "such foreign corporation would qualify under part I or II of subchapter L for the taxable year if it were a domestic corporation,",
    "such foreign corporation meets such requirements as the Secretary shall prescribe to ensure that the taxes imposed by this chapter on such foreign corporation are paid, and",
    "such foreign corporation makes an election to have this paragraph apply and waives all benefits to such corporation granted by the United States under any treaty,",
    "for purposes of this title, such corporation shall be treated as a domestic corporation.",
    "Except as provided in subparagraph (B), an election under paragraph (1) shall apply to the taxable year for which made and all subsequent taxable years unless revoked with the consent of the Secretary.",
    "If a corporation which made an election under paragraph (1) for any taxable year fails to meet the requirements of subparagraphs (A), (B), and (C), of paragraph (1) for any subsequent taxable year, such election shall not apply to any taxable year beginning after such subsequent taxable year.",
    "If any corporation treated as a domestic corporation under this subsection is treated as a member of an affiliated group for purposes of chapter 6 (relating to consolidated returns), any loss of such corporation shall be treated as a dual consolidated loss for purposes of section 1503(d) without regard to paragraph (2)(B) thereof.",
    "For purposes of section 367, any foreign corporation making an election under paragraph (1) shall be treated as transferring (as of the 1st day of the 1st taxable year to which such election applies) all of its assets to a domestic corporation in connection with an exchange to which section 354 applies.",
    "Earnings and profits of the foreign corporation accumulated in taxable years beginning before January 1, 1988 , shall not be included in the gross income of the persons holding stock in such corporation by reason of subparagraph (A).",
    "For purposes of this title, any distribution made by a corporation to which an election under paragraph (1) applies out of earnings and profits accumulated in taxable years beginning before January 1, 1988 , shall be treated as a distribution made by a foreign corporation.",
    "The provisions specified in clause (iv) shall be applied without regard to paragraph (1), except that, in the case of a corporation to which an election under paragraph (1) applies, only earnings and profits accumulated in taxable years beginning before January 1, 1988 , shall be taken into account.",
    "The provisions specified in this clause are:",
    "Section 1248 (relating to gain from certain sales or exchanges of stock in certain foreign corporations).",
    "Subpart F of part III of subchapter N to the extent such subpart relates to earnings invested in United States property.",
    "Section 884 to the extent the foreign corporation reinvested 1987 earnings and profits in United States assets.",
    "For purposes of section 367, if—",
    "an election is made by a corporation under paragraph (1) for any taxable year, and",
    "such election ceases to apply for any subsequent taxable year,",
    "such corporation shall be treated as a domestic corporation transferring (as of the 1st day of such subsequent taxable year) all of its property to a foreign corporation in connection with an exchange to which section 354 applies.",
    "If a corporation makes an election under paragraph (1), the amount of tax imposed by this chapter for the 1st taxable year to which such election applies shall be increased by the amount determined under subparagraph (B).",
    "The amount of tax determined under this paragraph shall be equal to the lesser of—",
    "¾ of 1 percent of the aggregate amount of capital and accumulated surplus of the corporation as of December 31, 1987 , or",
    "$1,500,000.",
    "For purposes of this section—",
    "The term “exempt insurance income” means income derived by a qualifying insurance company which—",
    "is attributable to the issuing (or reinsuring) of an exempt contract by such company or a qualifying insurance company branch of such company, and",
    "is treated as earned by such company or branch in its home country for purposes of such country’s tax laws.",
    "Such term shall not include income attributable to the issuing (or reinsuring) of an exempt contract as the result of any arrangement whereby another corporation receives a substantially equal amount of premiums or other consideration in respect of issuing (or reinsuring) a contract which is not an exempt contract.",
    "For purposes of this subsection and section 954(i), the exempt insurance income and exempt contracts of a qualifying insurance company or any qualifying insurance company branch of such company shall be determined separately for such company and each such branch by taking into account—",
    "in the case of the qualifying insurance company, only items of income, deduction, gain, or loss, and activities of such company not properly allocable or attributable to any qualifying insurance company branch of such company, and",
    "in the case of a qualifying insurance company branch, only items of income, deduction, gain, or loss and activities properly allocable or attributable to such branch.",
    "The term “exempt contract” means an insurance or annuity contract issued or reinsured by a qualifying insurance company or qualifying insurance company branch in connection with property in, liability arising out of activity in, or the lives or health of residents of, a country other than the United States.",
    "No contract of a qualifying insurance company or of a qualifying insurance company branch shall be treated as an exempt contract unless such company or branch derives more than 30 percent of its net written premiums from exempt contracts (determined without regard to this subparagraph)—",
    "which cover applicable home country risks, and",
    "with respect to which no policyholder, insured, annuitant, or beneficiary is a related person (as defined in section 954(d)(3)).",
    "The term “applicable home country risks” means risks in connection with property in, liability arising out of activity in, or the lives or health of residents of, the home country of the qualifying insurance company or qualifying insurance company branch, as the case may be, issuing or reinsuring the contract covering the risks.",
    "A contract issued by a qualifying insurance company or qualifying insurance company branch which covers risks other than applicable home country risks (as defined in subparagraph (B)(ii)) shall not be treated as an exempt contract unless such company or branch, as the case may be—",
    "conducts substantial activity with respect to an insurance business in its home country, and",
    "performs in its home country substantially all of the activities necessary to give rise to the income generated by such contract.",
    "The term “qualifying insurance company” means any controlled foreign corporation which—",
    "is subject to regulation as an insurance (or reinsurance) company by its home country, and is licensed, authorized, or regulated by the applicable insurance regulatory body for its home country to sell insurance, reinsurance, or annuity contracts to persons other than related persons (within the meaning of section 954(d)(3)) in such home country,",
    "derives more than 50 percent of its aggregate net written premiums from the issuance or reinsurance by such controlled foreign corporation and each of its qualifying insurance company branches of contracts—",
    "covering applicable home country risks (as defined in paragraph (2)) of such corporation or branch, as the case may be, and",
    "with respect to which no policyholder, insured, annuitant, or beneficiary is a related person (as defined in section 954(d)(3)),",
    "except that in the case of a branch, such premiums shall only be taken into account to the extent such premiums are treated as earned by such branch in its home country for purposes of such country’s tax laws, and",
    "is engaged in the insurance business and would be subject to tax under subchapter L if it were a domestic corporation.",
    "The term “qualifying insurance company branch” means a qualified business unit (within the meaning of section 989(a)) of a controlled foreign corporation if—",
    "such unit is licensed, authorized, or regulated by the applicable insurance regulatory body for its home country to sell insurance, reinsurance, or annuity contracts to persons other than related persons (within the meaning of section 954(d)(3)) in such home country, and",
    "such controlled foreign corporation is a qualifying insurance company, determined under paragraph (3) as if such unit were a qualifying insurance company branch.",
    "For purposes of this section and section 954, the determination of whether a contract issued by a controlled foreign corporation or a qualified business unit (within the meaning of section 989(a)) is a life insurance contract or an annuity contract shall be made without regard to sections 72(s), 101(f), 817(h), and 7702 if—",
    "such contract is regulated as a life insurance or annuity contract by the corporation’s or unit’s home country, and",
    "no policyholder, insured, annuitant, or beneficiary with respect to the contract is a United States person.",
    "For purposes of this subsection, except as provided in regulations—",
    "The term “home country” means, with respect to a controlled foreign corporation, the country in which such corporation is created or organized.",
    "The term “home country” means, with respect to a qualified business unit (as defined in section 989(a)), the country in which the principal office of such unit is located and in which such unit is licensed, authorized, or regulated by the applicable insurance regulatory body to sell insurance, reinsurance, or annuity contracts to persons other than related persons (as defined in section 954(d)(3)) in such country.",
    "For purposes of applying this subsection and section 954(i)—",
    "the rules of section 954(h)(7) (other than subparagraph (B) thereof) shall apply,",
    "there shall be disregarded any item of income, gain, loss, or deduction of, or derived from, an entity which is not engaged in regular and continuous transactions with persons which are not related persons,",
    "there shall be disregarded any change in the method of computing reserves a principal purpose of which is the acceleration or deferral of any item in order to claim the benefits of this subsection or section 954(i),",
    "a contract of insurance or reinsurance shall not be treated as an exempt contract (and premiums from such contract shall not be taken into account for purposes of paragraph (2)(B) or (3)) if—",
    "any policyholder, insured, annuitant, or beneficiary is a resident of the United States and such contract was marketed to such resident and was written to cover a risk outside the United States, or",
    "the contract covers risks located within and without the United States and the qualifying insurance company or qualifying insurance company branch does not maintain such contemporaneous records, and file such reports, with respect to such contract as the Secretary may require,",
    "the Secretary may prescribe rules for the allocation of contracts (and income from contracts) among 2 or more qualifying insurance company branches of a qualifying insurance company in order to clearly reflect the income of such branches, and",
    "premiums from a contract shall not be taken into account for purposes of paragraph (2)(B) or (3) if such contract reinsures a contract issued or reinsured by a related person (as defined in section 954(d)(3)).",
    "For purposes of subparagraph (D), the determination of where risks are located shall be made under the principles of section 953.",
    "In determining insurance income for purposes of subsection (c), exempt insurance income shall not include income derived from exempt contracts which cover risks other than applicable home country risks.",
    "The Secretary shall prescribe such regulations as may be necessary or appropriate to carry out the purposes of this subsection and section 954(i).",
    "For income exempt from foreign personal holding company income, see section 954(i)."]
  -- US:954
  | .classification954 =>
    ["For purposes of section 952(a)(2), the term “foreign base company income” means for any taxable year the sum of—",
    "the foreign personal holding company income for the taxable year (determined under subsection (c) and reduced as provided in subsection (b)(5)),",
    "the foreign base company sales income for the taxable year (determined under subsection (d) and reduced as provided in subsection (b)(5)), and",
    "the foreign base company services income for the taxable year (determined under subsection (e) and reduced as provided in subsection (b)(5)).",
    "",
    "",
    "For purposes of subsection (a) and section 953—",
    "If the sum of foreign base company income (determined without regard to paragraph (5)) and the gross insurance income for the taxable year is less than the lesser of—",
    "5 percent of gross income, or",
    "$1,000,000,",
    "no part of the gross income for the taxable year shall be treated as foreign base company income or insurance income.",
    "If the sum of the foreign base company income (determined without regard to paragraph (5)) and the gross insurance income for the taxable year exceeds 70 percent of gross income, the entire gross income for the taxable year shall, subject to the provisions of paragraphs (4) and (5), be treated as foreign base company income or insurance income (whichever is appropriate).",
    "For purposes of subparagraphs (A) and (B), the term “gross insurance income” means any item of gross income taken into account in determining insurance income under section 953.",
    "For purposes of subsection (a) and section 953, foreign base company income and insurance income shall not include any item of income received by a controlled foreign corporation if the taxpayer establishes to the satisfaction of the Secretary that such income was subject to an effective rate of income tax imposed by a foreign country greater than 90 percent of the maximum rate of tax specified in section 11.",
    "For purposes of subsection (a), the foreign personal holding company income, the foreign base company sales income, and the foreign base company services income shall be reduced, under regulations prescribed by the Secretary, so as to take into account deductions (including taxes) properly allocable to such income. Except to the extent provided in regulations prescribed by the Secretary, any interest which is paid or accrued by the controlled foreign corporation to any United States shareholder in such corporation (or any controlled foreign corporation related to such a shareholder) shall be allocated first to foreign personal holding company income which is passive income (within the meaning of section 904(d)(2)) of such corporation to the extent thereof. The Secretary may, by regulations, provide that the preceding sentence shall apply also to interest paid or accrued to other persons.",
    "For purposes of subsection (a)(1), the term “foreign personal holding company income” means the portion of the gross income which consists of:",
    "Dividends, interest, royalties, rents, and annuities.",
    "The excess of gains over losses from the sale or exchange of property—",
    "which gives rise to income described in subparagraph (A) (after application of paragraph (2)(A)) other than property which gives rise to income not treated as foreign personal holding company income by reason of subsection (h) or (i) for the taxable year,",
    "which is an interest in a trust, partnership, or REMIC, or",
    "which does not give rise to any income.",
    "Gains and losses from the sale or exchange of any property which, in the hands of the controlled foreign corporation, is property described in section 1221(a)(1) shall not be taken into account under this subparagraph.",
    "The excess of gains over losses from transactions (including futures, forward, and similar transactions) in any commodities. This subparagraph shall not apply to gains or losses which—",
    "arise out of commodity hedging transactions (as defined in paragraph (5)(A)),",
    "are active business gains or losses from the sale of commodities, but only if substantially all of the controlled foreign corporation’s commodities are property described in paragraph (1), (2), or (8) of section 1221(a), or",
    "are foreign currency gains or losses (as defined in section 988(b)) attributable to any section 988 transactions.",
    "The excess of foreign currency gains over foreign currency losses (as defined in section 988(b)) attributable to any section 988 transactions. This subparagraph shall not apply in the case of any transaction directly related to the business needs of the controlled foreign corporation.",
    "Any income equivalent to interest, including income from commitment fees (or similar amounts) for loans actually made.",
    "Net income from notional principal contracts.",
    "Any item of income, gain, deduction, or loss from a notional principal contract entered into for purposes of hedging any item described in any preceding subparagraph shall not be taken into account for purposes of this subparagraph but shall be taken into account under such other subparagraph.",
    "Payments in lieu of dividends which are made pursuant to an agreement to which section 1058 applies.",
    "Amounts received under a contract under which the corporation is to furnish personal services if—",
    "some person other than the corporation has the right to designate (by name or by description) the individual who is to perform the services, or",
    "the individual who is to perform the services is designated (by name or by description) in the contract, and",
    "amounts received from the sale or other disposition of such a contract. This subparagraph shall apply with respect to amounts received for services under a particular contract only if at some time during the taxable year 25 percent or more in value of the outstanding stock of the corporation is owned, directly or indirectly, by or for the individual who has performed, is to perform, or may be designated (by name or by description) as the one to perform, such services.",
    "Foreign personal holding company income shall not include rents and royalties which are derived in the active conduct of a trade or business and which are received from a person other than a related person (within the meaning of subsection (d)(3)). For purposes of the preceding sentence, rents derived from leasing an aircraft or vessel in foreign commerce shall not fail to be treated as derived in the active conduct of a trade or business if, as determined under regulations prescribed by the Secretary, the active leasing expenses are not less than 10 percent of the profit on the lease.",
    "Foreign personal holding company income shall not include any interest which is derived in the conduct of a banking business and which is export financing interest (as defined in section 904(d)(2)(G)).",
    "Except as provided by regulations, in the case of a regular dealer in property which is property described in paragraph (1)(B), forward contracts, option contracts, or similar financial instruments (including notional principal contracts and all instruments referenced to commodities), there shall not be taken into account in computing foreign personal holding company income—",
    "any item of income, gain, deduction, or loss (other than any item described in subparagraph (A), (E), or (G) of paragraph (1)) from any transaction (including hedging transactions and transactions involving physical settlement) entered into in the ordinary course of such dealer’s trade or business as such a dealer, and",
    "if such dealer is a dealer in securities (within the meaning of section 475), any interest or dividend or equivalent amount described in subparagraph (E) or (G) of paragraph (1) from any transaction (including any hedging transaction or transaction described in section 956(c)(2)(I)) entered into in the ordinary course of such dealer’s trade or business as such a dealer in securities, but only if the income from the transaction is attributable to activities of the dealer in the country under the laws of which the dealer is created or organized (or in the case of a qualified business unit described in section 989(a), is attributable to activities of the unit in the country in which the unit both maintains its principal office and conducts substantial business activity).",
    "Except as provided in subparagraph (B), the term “foreign personal holding company income” does not include—",
    "dividends and interest received from a related person which (I) is a corporation created or organized under the laws of the same foreign country under the laws of which the controlled foreign corporation is created or organized, and (II) has a substantial part of its assets used in its trade or business located in such same foreign country, and",
    "rents and royalties received from a corporation which is a related person for the use of, or the privilege of using, property within the country under the laws of which the controlled foreign corporation is created or organized.",
    "To the extent provided in regulations, payments made by a partnership with 1 or more corporate partners shall be treated as made by such corporate partners in proportion to their respective interests in the partnership.",
    "Subparagraph (A) shall not apply in the case of any interest, rent, or royalty to the extent such interest, rent, or royalty reduces the payor’s subpart F income or creates (or increases) a deficit which under section 952(c) may reduce the subpart F income of the payor or another controlled foreign corporation.",
    "Subparagraph (A)(i) shall not apply to any dividend with respect to any stock which is attributable to earnings and profits of the distributing corporation accumulated during any period during which the person receiving such dividend did not hold such stock either directly, or indirectly through a chain of one or more subsidiaries each of which meets the requirements of subparagraph (A)(i).",
    "In the case of any sale by a controlled foreign corporation of an interest in a partnership with respect to which such corporation is a 25-percent owner, such corporation shall be treated for purposes of this subsection as selling the proportionate share of the assets of the partnership attributable to such interest. The Secretary shall prescribe such regulations as may be appropriate to prevent abuse of the purposes of this paragraph, including regulations providing for coordination of this paragraph with the provisions of subchapter K.",
    "For purposes of this paragraph, the term “25-percent owner” means a controlled foreign corporation which owns directly 25 percent or more of the capital or profits interest in a partnership. For purposes of the preceding sentence, if a controlled foreign corporation is a shareholder or partner of a corporation or partnership, the controlled foreign corporation shall be treated as owning directly its proportionate share of any such capital or profits interest held directly or indirectly by such corporation or partnership. If a controlled foreign corporation is treated as owning a capital or profits interest in a partnership under constructive ownership rules similar to the rules of section 958(b), the controlled foreign corporation shall be treated as owning such interest directly for purposes of this subparagraph.",
    "For purposes of paragraph (1)(C)(i), the term “commodity hedging transaction” means any transaction with respect to a commodity if such transaction—",
    "is a hedging transaction as defined in section 1221(b)(2), determined—",
    "without regard to subparagraph (A)(ii) thereof,",
    "by applying subparagraph (A)(i) thereof by substituting “ordinary property or property described in section 1231(b)” for “ordinary property”, and",
    "by substituting “controlled foreign corporation” for “taxpayer” each place it appears, and",
    "is clearly identified as such in accordance with section 1221(a)(7).",
    "Commodities with respect to which gains and losses are not taken into account under paragraph (2)(C) in computing a controlled foreign corporation’s foreign personal holding company income shall not be taken into account in applying the substantially all test under paragraph (1)(C)(ii) to such corporation.",
    "The Secretary shall prescribe such regulations as are appropriate to carry out the purposes of paragraph (1)(C) in the case of transactions involving related parties.",
    "For purposes of this subsection, dividends, interest, rents, and royalties received or accrued from a controlled foreign corporation which is a related person shall not be treated as foreign personal holding company income to the extent attributable or properly allocable (determined under rules similar to the rules of subparagraphs (C) and (D) of section 904(d)(3)) to income of the related person which is neither subpart F income nor income treated as effectively connected with the conduct of a trade or business in the United States. For purposes of this subparagraph, interest shall include factoring income which is treated as income equivalent to interest for purposes of paragraph (1)(E). The Secretary shall prescribe such regulations as may be necessary or appropriate to carry out this paragraph, including such regulations as may be necessary or appropriate to prevent the abuse of the purposes of this paragraph.",
    "Subparagraph (A) shall not apply in the case of any interest, rent, or royalty to the extent such interest, rent, or royalty creates (or increases) a deficit which under section 952(c) may reduce the subpart F income of the payor or another controlled foreign corporation.",
    "Subparagraph (A) shall apply to taxable years of foreign corporations beginning after December 31, 2005 , and to taxable years of United States shareholders with or within which such taxable years of foreign corporations end.",
    "For purposes of subsection (a)(2), the term “foreign base company sales income” means income (whether in the form of profits, commissions, fees, or otherwise) derived in connection with the purchase of personal property from a related person and its sale to any person, the sale of personal property to any person on behalf of a related person, the purchase of personal property from any person and its sale to a related person, or the purchase of personal property from any person on behalf of a related person where—",
    "the property which is purchased (or in the case of property sold on behalf of a related person, the property which is sold) is manufactured, produced, grown, or extracted outside the country under the laws of which the controlled foreign corporation is created or organized, and",
    "the property is sold for use, consumption, or disposition outside such foreign country, or, in the case of property purchased on behalf of a related person, is purchased for use, consumption, or disposition outside such foreign country.",
    "For purposes of this subsection, personal property does not include agricultural commodities which are not grown in the United States in commercially marketable quantities.",
    "For purposes of determining foreign base company sales income in situations in which the carrying on of activities by a controlled foreign corporation through a branch or similar establishment outside the country of incorporation of the controlled foreign corporation has substantially the same effect as if such branch or similar establishment were a wholly owned subsidiary corporation deriving such income, under regulations prescribed by the Secretary the income attributable to the carrying on of such activities of such branch or similar establishment shall be treated as income derived by a wholly owned subsidiary of the controlled foreign corporation and shall constitute foreign base company sales income of the controlled foreign corporation.",
    "For purposes of this section, a person is a related person with respect to a controlled foreign corporation, if—",
    "such person is an individual, corporation, partnership, trust, or estate which controls, or is controlled by, the controlled foreign corporation, or",
    "such person is a corporation, partnership, trust, or estate which is controlled by the same person or persons which control the controlled foreign corporation.",
    "For purposes of the preceding sentence, control means, with respect to a corporation, the ownership, directly or indirectly, of stock possessing more than 50 percent of the total voting power of all classes of stock entitled to vote or of the total value of stock of such corporation. In the case of a partnership, trust, or estate, control means the ownership, directly or indirectly, of more than 50 percent (by value) of the beneficial interests in such partnership, trust, or estate. For purposes of this paragraph, rules similar to the rules of section 958 shall apply.",
    "For purposes of subsection (a)(2), the term “foreign base company sales income” includes any income (whether in the form of profits, commissions, fees, or otherwise) derived in connection with—",
    "the sale of any unprocessed timber referred to in section 865(b), or",
    "the milling of any such timber outside the United States.",
    "Subpart G shall not apply to any amount treated as subpart F income by reason of this paragraph.",
    "For purposes of subsection (a)(3), the term “foreign base company services income” means income (whether in the form of compensation, commissions, fees, or otherwise) derived in connection with the performance of technical, managerial, engineering, architectural, scientific, skilled, industrial, commercial, or like services which—",
    "are performed for or on behalf of any related person (within the meaning of subsection (d)(3)), and",
    "are performed outside the country under the laws of which the controlled foreign corporation is created or organized.",
    "Paragraph (1) shall not apply to income derived in connection with the performance of services which are directly related to—",
    "the sale or exchange by the controlled foreign corporation of property manufactured, produced, grown, or extracted by it and which are performed before the time of the sale or exchange, or",
    "an offer or effort to sell or exchange such property.",
    "Paragraph (1) shall also not apply to income which is exempt insurance income (as defined in section 953(e)) or which is not treated as foreign personal holding income by reason of subsection (c)(2)(C)(ii), (h), or (i).",
    "",
    "",
    "For purposes of subsection (c)(1), foreign personal holding company income shall not include qualified banking or financing income of an eligible controlled foreign corporation.",
    "For purposes of this subsection—",
    "The term “eligible controlled foreign corporation” means a controlled foreign corporation which—",
    "is predominantly engaged in the active conduct of a banking, financing, or similar business, and",
    "conducts substantial activity with respect to such business.",
    "A controlled foreign corporation shall be treated as predominantly engaged in the active conduct of a banking, financing, or similar business if—",
    "more than 70 percent of the gross income of the controlled foreign corporation is derived directly from the active and regular conduct of a lending or finance business from transactions with customers which are not related persons,",
    "it is engaged in the active conduct of a banking business and is an institution licensed to do business as a bank in the United States (or is any other corporation not so licensed which is specified by the Secretary in regulations), or",
    "it is engaged in the active conduct of a securities business and is registered as a securities broker or dealer under section 15(a) of the Securities Exchange Act of 1934 or is registered as a Government securities broker or dealer under section 15C(a) of such Act (or is any other corporation not so registered which is specified by the Secretary in regulations).",
    "For purposes of this subsection—",
    "The term “qualified banking or financing income” means income of an eligible controlled foreign corporation which—",
    "is derived in the active conduct of a banking, financing, or similar business by—",
    "such eligible controlled foreign corporation, or",
    "a qualified business unit of such eligible controlled foreign corporation,",
    "is derived from one or more transactions—",
    "with customers located in a country other than the United States, and",
    "substantially all of the activities in connection with which are conducted directly by the corporation or unit in its home country, and",
    "is treated as earned by such corporation or unit in its home country for purposes of such country’s tax laws.",
    "No income of an eligible controlled foreign corporation not described in clause (ii) or (iii) of paragraph (2)(B) (or of a qualified business unit of such corporation) shall be treated as qualified banking or financing income unless more than 30 percent of such corporation’s or unit’s gross income is derived directly from the active and regular conduct of a lending or finance business from transactions with customers which are not related persons and which are located within such corporation’s or unit’s home country.",
    "The term “qualified banking or financing income” shall not include income derived from 1 or more transactions with customers located in a country other than the home country of the eligible controlled foreign corporation or a qualified business unit of such corporation unless such corporation or unit conducts substantial activity with respect to a banking, financing, or similar business in its home country.",
    "For purposes of this paragraph, the qualified banking or financing income of an eligible controlled foreign corporation and each qualified business unit of such corporation shall be determined separately for such corporation and each such unit by taking into account—",
    "in the case of the eligible controlled foreign corporation, only items of income, deduction, gain, or loss and activities of such corporation not properly allocable or attributable to any qualified business unit of such corporation, and",
    "in the case of a qualified business unit, only items of income, deduction, gain, or loss and activities properly allocable or attributable to such unit.",
    "For purposes of subparagraph (A)(ii)(II), an activity shall be treated as conducted directly by an eligible controlled foreign corporation or qualified business unit in its home country if the activity is performed by employees of a related person and—",
    "the related person is an eligible controlled foreign corporation the home country of which is the same as the home country of the corporation or unit to which subparagraph (A)(ii)(II) is being applied,",
    "the activity is performed in the home country of the related person, and",
    "the related person is compensated on an arm’s-length basis for the performance of the activity by its employees and such compensation is treated as earned by such person in its home country for purposes of the home country’s tax laws.",
    "For purposes of this subsection, the term “lending or finance business” means the business of—",
    "making loans,",
    "purchasing or discounting accounts receivable, notes, or installment obligations,",
    "engaging in leasing (including entering into leases and purchasing, servicing, and disposing of leases and leased assets),",
    "issuing letters of credit or providing guarantees,",
    "providing charge and credit card services, or",
    "rendering services or making facilities available in connection with activities described in subparagraphs (A) through (E) carried on by—",
    "the corporation (or qualified business unit) rendering services or making facilities available, or",
    "another corporation (or qualified business unit of a corporation) which is a member of the same affiliated group (as defined in section 1504, but determined without regard to section 1504(b)(3)).",
    "For purposes of this subsection—",
    "The term “customer” means, with respect to any controlled foreign corporation or qualified business unit, any person which has a customer relationship with such corporation or unit and which is acting in its capacity as such.",
    "Except as provided in regulations—",
    "The term “home country” means, with respect to any controlled foreign corporation, the country under the laws of which the corporation was created or organized.",
    "The term “home country” means, with respect to any qualified business unit, the country in which such unit maintains its principal office.",
    "The determination of where a customer is located shall be made under rules prescribed by the Secretary.",
    "The term “qualified business unit” has the meaning given such term by section 989(a).",
    "The term “related person” has the meaning given such term by subsection (d)(3).",
    "Paragraph (1) shall not apply to income described in subsection (c)(2)(C)(ii) of a dealer in securities (within the meaning of section 475) which is an eligible controlled foreign corporation described in paragraph (2)(B)(iii).",
    "For purposes of applying this subsection and subsection (c)(2)(C)(ii)—",
    "there shall be disregarded any item of income, gain, loss, or deduction with respect to any transaction or series of transactions one of the principal purposes of which is qualifying income or gain for the exclusion under this section, including any transaction or series of transactions a principal purpose of which is the acceleration or deferral of any item in order to claim the benefits of such exclusion through the application of this subsection,",
    "there shall be disregarded any item of income, gain, loss, or deduction of an entity which is not engaged in regular and continuous transactions with customers which are not related persons,",
    "there shall be disregarded any item of income, gain, loss, or deduction with respect to any transaction or series of transactions utilizing, or doing business with—",
    "one or more entities in order to satisfy any home country requirement under this subsection, or",
    "a special purpose entity or arrangement, including a securitization, financing, or similar entity or arrangement,",
    "if one of the principal purposes of such transaction or series of transactions is qualifying income or gain for the exclusion under this subsection, and",
    "a related person, an officer, a director, or an employee with respect to any controlled foreign corporation (or qualified business unit) which would otherwise be treated as a customer of such corporation or unit with respect to any transaction shall not be so treated if a principal purpose of such transaction is to satisfy any requirement of this subsection.",
    "The Secretary shall prescribe such regulations as may be necessary or appropriate to carry out the purposes of this subsection, subsection (c)(1)(B)(i), subsection (c)(2)(C)(ii), and the last sentence of subsection (e)(2).",
    "For purposes of subsection (c)(1), foreign personal holding company income shall not include qualified insurance income of a qualifying insurance company.",
    "The term “qualified insurance income” means income of a qualifying insurance company which is—",
    "received from a person other than a related person (within the meaning of subsection (d)(3)) and derived from the investments made by a qualifying insurance company or a qualifying insurance company branch of its reserves allocable to exempt contracts or of 80 percent of its unearned premiums from exempt contracts (as both are determined in the manner prescribed under paragraph (4)), or",
    "received from a person other than a related person (within the meaning of subsection (d)(3)) and derived from investments made by a qualifying insurance company or a qualifying insurance company branch of an amount of its assets allocable to exempt contracts equal to—",
    "in the case of property, casualty, or health insurance contracts, one-third of its premiums earned on such insurance contracts during the taxable year (as defined in section 832(b)(4)), and",
    "in the case of life insurance or annuity contracts, 10 percent of the reserves described in subparagraph (A) for such contracts.",
    "Except as provided by the Secretary, for purposes of subparagraphs (A) and (B) of paragraph (2)—",
    "in the case of any contract which is a separate account-type contract (including any variable contract not meeting the requirements of section 817), income credited under such contract shall be allocable only to such contract, and",
    "income not allocable under subparagraph (A) shall be allocated ratably among contracts not described in subparagraph (A).",
    "For purposes of paragraph (2)(A)—",
    "The unearned premiums and reserves of a qualifying insurance company or a qualifying insurance company branch with respect to property, casualty, or health insurance contracts shall be determined using the same methods and interest rates which would be used if such company or branch were subject to tax under subchapter L, except that—",
    "the interest rate determined for the functional currency of the company or branch, and which, except as provided by the Secretary, is calculated in the same manner as the Federal mid-term rate under section 1274(d), shall be substituted for the applicable Federal interest rate, and",
    "such company or branch shall use the appropriate foreign loss payment pattern.",
    "Except as provided in clause (ii), the amount of the reserve of a qualifying insurance company or qualifying insurance company branch for any life insurance or annuity contract shall be equal to the greater of—",
    "the net surrender value of such contract (as defined in section 807(e)(1)(A)), or",
    "the reserve determined under paragraph (5).",
    "The amount of the reserve under clause (i) shall be the foreign statement reserve for the contract (less any catastrophe, deficiency, equalization, or similar reserves), if, pursuant to a ruling request submitted by the taxpayer or as provided in published guidance, the Secretary determines that the factors taken into account in determining the foreign statement reserve provide an appropriate means of measuring income.",
    "In no event shall the reserve determined under this paragraph for any contract as of any time exceed the amount which would be taken into account with respect to such contract as of such time in determining foreign statement reserves (less any catastrophe, deficiency, equalization, or similar reserves).",
    "The amount of the reserve determined under this paragraph with respect to any contract shall be determined in the same manner as it would be determined if the qualifying insurance company or qualifying insurance company branch were subject to tax under subchapter L, except that in applying such subchapter—",
    "the interest rate determined for the functional currency of the company or branch, and which, except as provided by the Secretary, is calculated in the same manner as the Federal mid-term rate under section 1274(d), shall be substituted for the applicable Federal interest rate,",
    "the highest assumed interest rate permitted to be used in determining foreign statement reserves shall apply, and",
    "tables for mortality and morbidity which reasonably reflect the current mortality and morbidity risks in the company’s or branch’s home country shall be substituted for the mortality and morbidity tables otherwise used for such subchapter.",
    "The Secretary may provide that the interest rate and mortality and morbidity tables of a qualifying insurance company may be used for 1 or more of its qualifying insurance company branches when appropriate.",
    "For purposes of this subsection, any term used in this subsection which is also used in section 953(e) shall have the meaning given such term by section 953."]
  -- US:982
  | .overseas982 =>
    ["If the taxpayer fails to substantially comply with any formal document request arising out of the examination of the tax treatment of any item (hereinafter in this section referred to as the “examined item”) before the 90th day after the date of the mailing of such request on motion by the Secretary, any court having jurisdiction of a civil proceeding in which the tax treatment of the examined item is an issue shall prohibit the introduction by the taxpayer of any foreign-based documentation covered by such request.",
    "Subsection (a) shall not apply with respect to any documentation if the taxpayer establishes that the failure to provide the documentation as requested by the Secretary is due to reasonable cause.",
    "For purposes of paragraph (1), the fact that a foreign jurisdiction would impose a civil or criminal penalty on the taxpayer (or any other person) for disclosing the requested documentation is not reasonable cause.",
    "For purposes of this section—",
    "The term “formal document request” means any request (made after the normal request procedures have failed to produce the requested documentation) for the production of foreign-based documentation which is mailed by registered or certified mail to the taxpayer at his last known address and which sets forth—",
    "the time and place for the production of the documentation,",
    "a statement of the reason the documentation previously produced (if any) is not sufficient,",
    "a description of the documentation being sought, and",
    "the consequences to the taxpayer of the failure to produce the documentation described in subparagraph (C).",
    "Notwithstanding any other law or rule of law, any person to whom a formal document request is mailed shall have the right to begin a proceeding to quash such request not later than the 90th day after the day such request was mailed. In any such proceeding, the Secretary may seek to compel compliance with such request.",
    "The United States district court for the district in which the person (to whom the formal document request is mailed) resides or is found shall have jurisdiction to hear any proceeding brought under subparagraph (A). An order denying the petition shall be deemed a final order which may be appealed.",
    "The running of the 90-day period referred to in subsection (a) shall be suspended during any period during which a proceeding brought under subparagraph (A) is pending.",
    "For purposes of this section—",
    "The term “foreign-based documentation” means any documentation which is outside the United States and which may be relevant or material to the tax treatment of the examined item.",
    "The term “documentation” includes books and records.",
    "The Secretary, and any court having jurisdiction over a proceeding under subsection (c)(2), may extend the 90-day period referred to in subsection (a).",
    "If any person takes any action as provided in subsection (c)(2), the running of any period of limitations under section 6501 (relating to the assessment and collection of tax) or under section 6531 (relating to criminal prosecutions) with respect to such person shall be suspended for the period during which the proceeding under such subsection, and appeals therein, are pending."]
  -- US:985
  | .currency985 =>
    ["Unless otherwise provided in regulations, all determinations under this subtitle shall be made in the taxpayer’s functional currency.",
    "For purposes of this subtitle, the term “functional currency” means—",
    "except as provided in subparagraph (B), the dollar, or",
    "in the case of a qualified business unit, the currency of the economic environment in which a significant part of such unit’s activities are conducted and which is used by such unit in keeping its books and records.",
    "The functional currency of any qualified business unit shall be the dollar if activities of such unit are primarily conducted in dollars.",
    "To the extent provided in regulations, the taxpayer may elect to use the dollar as the functional currency for any qualified business unit if—",
    "such unit keeps its books and records in dollars, or",
    "the taxpayer uses a method of accounting that approximates a separate transactions method.",
    "Any such election shall apply to the taxable year for which made and all subsequent taxable years unless revoked with the consent of the Secretary.",
    "Any change in the functional currency shall be treated as a change in the taxpayer’s method of accounting for purposes of section 481 under procedures to be established by the Secretary."]
  -- US:986
  | .translated986 =>
    ["For purposes of determining the amount of the foreign tax credit, in the case of a taxpayer who takes foreign income taxes into account when accrued, the amount of any foreign income taxes (and any adjustment thereto) shall be translated into dollars by using the average exchange rate for the taxable year to which such taxes relate.",
    "Subparagraph (A) shall not apply to any foreign income taxes—",
    "paid after the date 2 years after the close of the taxable year to which such taxes relate, or",
    "paid before the beginning of the taxable year to which such taxes relate.",
    "Subparagraph (A) shall not apply to any foreign income taxes the liability for which is denominated in any inflationary currency (as determined under regulations).",
    "At the election of the taxpayer, subparagraph (A) shall not apply to any foreign income taxes the liability for which is denominated in any currency other than in the taxpayer’s functional currency.",
    "An election under this subparagraph may apply to foreign income taxes attributable to a qualified business unit in accordance with regulations prescribed by the Secretary.",
    "Any such election shall apply to the taxable year for which made and all subsequent taxable years unless revoked with the consent of the Secretary.",
    "In the case of a regulated investment company which takes into account income on an accrual basis, subparagraphs (A) through (D) shall not apply and foreign income taxes paid or accrued with respect to such income shall be translated into dollars using the exchange rate as of the date the income accrues.",
    "For adjustments where tax is not paid within 2 years, see section 905(c).",
    "For purposes of determining the amount of the foreign tax credit, in the case of any foreign income taxes to which subparagraph (A) or (E) of paragraph (1) does not apply—",
    "such taxes shall be translated into dollars using the exchange rates as of the time such taxes were paid to the foreign country or possession of the United States, and",
    "any adjustment to the amount of such taxes shall be translated into dollars using—",
    "except as provided in clause (ii), the exchange rate as of the time when such adjustment is paid to the foreign country or possession, or",
    "in the case of any refund or credit of foreign income taxes, using the exchange rate as of the time of the original payment of such foreign income taxes.",
    "To the extent prescribed in regulations, the average exchange rate for the period (specified in such regulations) during which the taxes or adjustment is paid may be used instead of the exchange rate as of the time of such payment.",
    "For purposes of this subsection, the term “foreign income taxes” means any income, war profits, or excess profits taxes paid or accrued to any foreign country or to any possession of the United States.",
    "For purposes of determining the tax under this subtitle—",
    "of any shareholder of any foreign corporation, the earnings and profits of such corporation shall be determined in the corporation’s functional currency, and",
    "in the case of any United States person, the earnings and profits determined under paragraph (1) (when distributed, deemed distributed, or otherwise taken into account under this subtitle) shall (if necessary) be translated into dollars using the appropriate exchange rate.",
    "Foreign currency gain or loss with respect to distributions of previously taxed earnings and profits (as described in section 959 or 1293(c)) attributable to movements in exchange rates between the times of deemed and actual distribution shall be recognized and treated as ordinary income or loss from the same source as the associated income inclusion.",
    "The Secretary shall prescribe regulations with respect to the treatment of distributions of previously taxed earnings and profits through tiers of foreign corporations."]
  -- US:987
  | .remit987 =>
    ["In the case of any taxpayer having 1 or more qualified business units with a functional currency other than the dollar, taxable income of such taxpayer shall be determined—",
    "by computing the taxable income or loss separately for each such unit in its functional currency,",
    "by translating the income or loss separately computed under paragraph (1) at the appropriate exchange rate, and",
    "by making proper adjustments (as prescribed by the Secretary) for transfers of property between qualified business units of the taxpayer having different functional currencies, including—",
    "treating post-1986 remittances from each such unit as made on a pro rata basis out of post-1986 accumulated earnings, and",
    "treating gain or loss determined under this paragraph as ordinary income or loss, respectively, and sourcing such gain or loss by reference to the source of the income giving rise to post-1986 accumulated earnings."]
  -- US:989
  | .applicable989 =>
    ["For purposes of this subpart, the term “qualified business unit” means any separate and clearly identified unit of a trade or business of a taxpayer which maintains separate books and records.",
    "Except as provided in regulations, for purposes of this subpart, the term “appropriate exchange rate” means—",
    "in the case of an actual distribution of earnings and profits, the spot rate on the date such distribution is included in income,",
    "in the case of an actual or deemed sale or exchange of stock in a foreign corporation treated as a dividend under section 1248, the spot rate on the date the deemed dividend is included in income,",
    "in the case of any amounts included in income under section 951(a)(1)(A) or 1293(a), the average exchange rate for the taxable year of the foreign corporation, or",
    "in the case of any other qualified business unit of a taxpayer, the average exchange rate for the taxable year of such qualified business unit.",
    "For purposes of the preceding sentence, any amount included in income under section 951(a)(1)(B) shall be treated as an actual distribution made on the last day of the taxable year for which such amount was so included.",
    "The Secretary shall prescribe such regulations as may be necessary or appropriate to carry out the purposes of this subpart, including regulations—",
    "setting forth procedures to be followed by taxpayers with qualified business units using a net worth method of accounting before the enactment of this subpart,",
    "limiting the recognition of foreign currency loss on certain remittances from qualified business units,",
    "providing for the recharacterization of interest and principal payments with respect to obligations denominated in certain hyperinflationary currencies,",
    "providing for alternative adjustments to the application of section 905(c),",
    "providing for the appropriate treatment of related party transactions (including transactions between qualified business units of the same taxpayer), and",
    "setting forth procedures for determining the average exchange rate for any period."]
  -- US:991
  | .domestic991 =>
    ["For purposes of the taxes imposed by this subtitle upon a DISC (as defined in section 992(a)), a DISC shall not be subject to the taxes imposed by this subtitle."]
  -- US:992
  | .status992 =>
    ["For purposes of this title, the term “DISC” means, with respect to any taxable year, a corporation which is incorporated under the laws of any State and satisfies the following conditions for the taxable year:",
    "95 percent or more of the gross receipts (as defined in section 993(f)) of such corporation consist of qualified export receipts (as defined in section 993(a)),",
    "the adjusted basis of the qualified export assets (as defined in section 993(b)) of the corporation at the close of the taxable year equals or exceeds 95 percent of the sum of the adjusted basis of all assets of the corporation at the close of the taxable year,",
    "such corporation does not have more than one class of stock and the par or stated value of its outstanding stock is at least $2,500 on each day of the taxable year, and",
    "the corporation has made an election pursuant to subsection (b) to be treated as a DISC and such election is in effect for the taxable year.",
    "The Secretary shall prescribe regulations setting forth the conditions under and the extent to which a corporation which has filed a return as a DISC for a taxable year shall be treated as a DISC for such taxable year for all purposes of this title, notwithstanding the fact that the corporation has failed to satisfy the conditions of paragraph (1).",
    "For purposes of this title, the term “former DISC” means, with respect to any taxable year, a corporation which is not a DISC for such year but was a DISC in a preceding taxable year and at the beginning of the taxable year has undistributed previously taxed income or accumulated DISC income.",
    "An election by a corporation to be treated as a DISC shall be made by such corporation for a taxable year at any time during the 90–day period immediately preceding the beginning of the taxable year, except that the Secretary may give his consent to the making of an election at such other times as he may designate.",
    "Such election shall be made in such manner as the Secretary shall prescribe and shall be valid only if all persons who are shareholders in such corporation on the first day of the first taxable year for which such election is effective consent to such election.",
    "If a corporation makes an election under paragraph (1), then the provisions of this part shall apply to such corporation for the taxable year of the corporation for which made and for all succeeding taxable years and shall apply to each person who at any time is a shareholder of such corporation for all periods on or after the first day of the first taxable year of the corporation for which the election is effective.",
    "An election under this subsection made by any corporation may be terminated by revocation of such election for any taxable year of the corporation after the first taxable year of the corporation for which the election is effective. A termination under this paragraph shall be effective with respect to such election—",
    "for the taxable year in which made, if made at any time during the first 90 days of such taxable year, or",
    "for the taxable year following the taxable year in which made, if made after the close of such 90 days,",
    "and for all succeeding taxable years of the corporation. Such termination shall be made in such manner as the Secretary shall prescribe by regulations.",
    "If a corporation is not a DISC for each of any 5 consecutive taxable years of the corporation for which an election under this subsection is effective, the election shall be terminated and not be in effect for any taxable year of the corporation after such 5th year.",
    "Subject to the conditions provided by paragraph (2), a corporation which for a taxable year does not satisfy a condition specified in paragraph (1)(A) (relating to gross receipts) or (1)(B) (relating to assets) of subsection (a) shall nevertheless be deemed to satisfy such condition for such year if it makes a pro rata distribution of property after the close of the taxable year to its shareholders (designated at the time of such distribution as a distribution to meet qualification requirements) with respect to their stock in an amount which is equal to—",
    "if the condition of subsection (a)(1)(A) is not satisfied, the portion of such corporation’s taxable income attributable to its gross receipts which are not qualified export receipts for such year,",
    "if the condition of subsection (a)(1)(B) is not satisfied, the fair market value of those assets which are not qualified export assets on the last day of such taxable year, or",
    "if neither of such conditions is satisfied, the sum of the amounts required by subparagraphs (A) and (B).",
    "The conditions under paragraph (1) shall be deemed satisfied in the case of a distribution made under such paragraph—",
    "if the failure to meet the requirements of subsection (a)(1)(A) or (B), and the failure to make such distribution prior to the date on which made, are due to reasonable cause; and",
    "the corporation pays, within the 30–day period beginning with the day on which such distribution is made, to the Secretary, if such corporation makes such distribution after the 15th day of the 9th month after the close of the taxable year, an amount determined by multiplying (i) the amount equal to 4½ percent of such distribution, by (ii) the number of its taxable years which begin after the taxable year with respect to which such distribution is made and before such distribution is made. For purposes of this title, any payment made pursuant to this paragraph shall be treated as interest.",
    "A distribution made on or before the 15th day of the 9th month after the close of the taxable year shall be deemed for reasonable cause for purposes of paragraph (2)(A) if—",
    "at least 70 percent of the gross receipts of such corporation for such taxable year consist of qualified export receipts, and",
    "the adjusted basis of the qualified export assets held by the corporation on the last day of each month of the taxable year equals or exceeds 70 percent of the sum of the adjusted basis of all assets held by the corporation on such day.",
    "The following corporations shall not be eligible to be treated as a DISC—",
    "a corporation exempt from tax by reason of section 501,",
    "a personal holding company (as defined in section 542),",
    "a financial institution to which section 581 applies,",
    "an insurance company subject to the tax imposed by subchapter L,",
    "a regulated investment company (as defined in section 851(a)), or",
    "an S corporation.",
    "If—",
    "a corporation (hereinafter in this subsection referred to as “subsidiary”) was established to take advantage of the provisions of this part, and",
    "a second corporation (hereinafter in this subsection referred to as “parent”) throughout the taxable year owns directly at least 80 percent of the stock of the subsidiary,",
    "then, for purposes of applying subsection (d)(2) and section 541 (relating to personal holding company tax) to the subsidiary for the taxable year, there shall be taken into account under section 543(a)(5) (relating to produced film rents) any interest in a film acquired by the parent and transferred to the subsidiary as if such interest were acquired by the subsidiary at the time it was acquired by the parent."]
  -- US:993
  | .deals993 =>
    ["For purposes of this part, except as provided by regulations under paragraph (2), the qualified export receipts of a corporation are—",
    "gross receipts from the sale, exchange, or other disposition of export property,",
    "gross receipts from the lease or rental of export property, which is used by the lessee of such property outside the United States,",
    "gross receipts for services which are related and subsidiary to any qualified sale, exchange, lease, rental, or other disposition of export property by such corporation,",
    "gross receipts from the sale, exchange, or other disposition of qualified export assets (other than export property),",
    "dividends (or amounts includible in gross income under section 951) with respect to stock of a related foreign export corporation (as defined in subsection (e)),",
    "interest on any obligation which is a qualified export asset,",
    "gross receipts for engineering or architectural services for construction projects located (or proposed for location) outside the United States, and",
    "gross receipts for the performance of managerial services in furtherance of the production of other qualified export receipts of a DISC.",
    "The Secretary may under regulations designate receipts from the sale, exchange, lease, rental, or other disposition of export property, and from services, as not being receipts described in paragraph (1) if he determines that such sale, exchange, lease, rental, or other disposition, or furnishing of services—",
    "is for ultimate use in the United States;",
    "is accomplished by a subsidy granted by the United States or any instrumentality thereof;",
    "is for use by the United States or any instrumentality thereof where the use of such export property or services is required by law or regulation.",
    "For purposes of this part, the term “qualified export receipts” does not include receipts from a corporation which is a DISC for its taxable year in which the receipts arise and which is a member of a controlled group (as defined in paragraph (3)) which includes the recipient corporation.",
    "For purposes of this part, the term “controlled group” has the meaning assigned to the term “controlled group of corporations” by section 1563(a), except that the phrase “more than 50 percent” shall be substituted for the phrase “at least 80 percent” each place it appears therein, and section 1563(b) shall not apply.",
    "For purposes of this part, the qualified export assets of a corporation are—",
    "export property (as defined in subsection (c));",
    "assets used primarily in connection with the sale, lease, rental, storage, handling, transportation, packaging, assembly, or servicing of export property, or the performance of engineering or architectural services described in subparagraph (G) of subsection (a)(1) or managerial services in furtherance of the production of qualified export receipts described in subparagraphs (A), (B), (C), and (G) of subsection (a)(1);",
    "accounts receivable and evidences of indebtedness which arise by reason of transactions of such corporation or of another corporation which is a DISC and which is a member of a controlled group which includes such corporation described in subparagraph (A), (B), (C), (D), (G), or (H), of subsection (a)(1);",
    "money, bank deposits, and other similar temporary investments, which are reasonably necessary to meet the working capital requirements of such corporation;",
    "obligations arising in connection with a producer’s loan (as defined in subsection (d));",
    "stock or securities of a related foreign export corporation (as defined in subsection (e));",
    "obligations issued, guaranteed, or insured, in whole or in part, by the Export-Import Bank of the United States or the Foreign Credit Insurance Association in those cases where such obligations are acquired from such Bank or Association or from the seller or purchaser of the goods or services with respect to which such obligations arose;",
    "obligations issued by a domestic corporation organized solely for the purpose of financing sales of export property pursuant to an agreement with the Export-Import Bank of the United States under which such corporation makes export loans guaranteed by such bank; and",
    "amounts (other than reasonable working capital) on deposit in the United States that are utilized during the period provided for in, and otherwise in accordance with, regulations prescribed by the Secretary to acquire other qualified export assets.",
    "For purposes of this part, the term “export property” means property—",
    "manufactured, produced, grown, or extracted in the United States by a person other than a DISC,",
    "held primarily for sale, lease, or rental, in the ordinary course of trade or business, by, or to, a DISC, for direct use, consumption, or disposition outside the United States, and",
    "not more than 50 percent of the fair market value of which is attributable to articles imported into the United States.",
    "In applying subparagraph (C), the fair market value of any article imported into the United States shall be its appraised value, as determined by the Secretary under section 402 of the Tariff Act of 1930 ( 19 U.S.C. 1401a ) in connection with its importation.",
    "For purposes of this part, the term “export property” does not include—",
    "property leased or rented by a DISC for use by any member of a controlled group (as defined in subsection (a)(3)) which includes the DISC,",
    "patents, inventions, models, designs, formulas, or processes, whether or not patented, copyrights (other than films, tapes, records, or similar reproductions, for commercial or home use), goodwill, trademarks, trade brands, franchises, or other like property,",
    "products of a character with respect to which a deduction for depletion is allowable (including oil, gas, coal, or uranium products) under section 613 or 613A,",
    "products the export of which is prohibited or curtailed under section 7(a) 1 1 See References in Text note below. of the Export Administration Act of 1979 to effectuate the policy set forth in paragraph (2)(C) of section 3 1 of such Act (relating to the protection of the domestic economy), or",
    "any unprocessed timber which is a softwood.",
    "Subparagraph (C) shall not apply to any commodity or product at least 50 percent of the fair market value of which is attributable to manufacturing or processing, except that subparagraph (C) shall apply to any primary product from oil, gas, coal, or uranium. For purposes of the preceding sentence, the term “processing” does not include extracting or handling, packing, packaging, grading, storing, or transporting. For purposes of subparagraph (E), the term “unprocessed timber” means any log, cant, or similar form of timber.",
    "If the President determines that the supply of any property described in paragraph (1) is insufficient to meet the requirements of the domestic economy, he may by Executive order designate the property as in short supply. Any property so designated shall be treated as property not described in paragraph (1) during the period beginning with the date specified in the Executive order and ending with the date specified in an Executive order setting forth the President’s determination that the property is no longer in short supply.",
    "An obligation, subject to the rules provided in paragraphs (2) and (3), shall be treated as arising out of a producer’s loan if—",
    "the loan, when added to the unpaid balance of all other producer’s loans made by the DISC, does not exceed the accumulated DISC income at the beginning of the month in which the loan is made;",
    "the obligation is evidenced by a note (or other evidence of indebtedness) with a stated maturity date not more than 5 years from the date of the loan;",
    "the loan is made to a person engaged in the United States in the manufacturing, production, growing, or extraction of export property determined without regard to subparagraph (C) or (D) of subsection (c)(2), (referred to hereinafter as the “borrower”); and",
    "at the time of such loan it is designated as a producer’s loan.",
    "An obligation shall be treated as arising out of a producer’s loan only to the extent that such loan, when added to the unpaid balance of all other producer’s loans to the borrower outstanding at the time such loan is made, does not exceed an amount determined by multiplying the sum of—",
    "the amount of the borrower’s adjusted basis determined at the beginning of the borrower’s taxable year in which the loan is made, in plant, machinery, and equipment, and supporting production facilities in the United States;",
    "the amount of the borrower’s property held primarily for sale, lease, or rental, to customers in the ordinary course of trade or business, at the beginning of such taxable year; and",
    "the aggregate amount of the borrower’s research and experimental expenditures (within the meaning of section 174) in the United States during all preceding taxable years beginning after December 31, 1971 ,",
    "by the percentage which the borrower’s receipts, during the 3 taxable years immediately preceding the taxable year (but not including any taxable year commencing prior to 1972) in which the loan is made, from the sale, lease, or rental outside the United States of property which would be export property (determined without regard to subparagraph (C) or (D) of subsection (c)(2)) if held by a DISC is of the gross receipts during such 3 taxable years from the sale, lease, or rental of property held by such borrower primarily for sale, lease, or rental to customers in the ordinary course of the trade or business of such borrower.",
    "An obligation shall be treated as arising out of a producer’s loan in a taxable year only to the extent that such loan, when added to the unpaid balance of all other producer’s loans to the borrower made during such taxable year, does not exceed an amount equal to—",
    "the amount by which the sum of the adjusted basis of assets described in paragraph (2)(A) and (B) on the last day of the taxable year in which the loan is made exceeds the sum of the adjusted basis of such assets on the first day of such taxable year; plus",
    "the aggregate amount of the borrower’s research and experimental expenditures (within the meaning of section 174) in the United States during such taxable year.",
    "In the case of a borrower who is a domestic film maker and who incurs an obligation to a DISC for the making of a film, and such DISC is engaged in the trade or business of selling, leasing, or renting films which are export property, the limitation described in paragraph (2) may be determined (to the extent provided under regulations prescribed by the Secretary) on the basis of—",
    "the sum of the amounts described in subparagraphs (A), (B), and (C) thereof plus reasonable estimates of all such amounts to be incurred at any time by the borrower with respect to films which are commenced within the taxable year in which the loan is made, and",
    "the percentage which, based on the experience of producers of similar films, the annual receipts of such producers from the sale, lease, or rental of such films outside the United States is of the annual gross receipts of such producers from the sale, lease, or rental of such films.",
    "For purposes of this paragraph, a borrower is a domestic film maker with respect to a film if—",
    "such borrower is a United States person within the meaning of section 7701(a)(30), except that with respect to a partnership, all of the partners must be United States persons, and with respect to a corporation, all of its officers and at least a majority of its directors must be United States persons;",
    "such borrower is engaged in the trade or business of making the film with respect to which the loan is made;",
    "the studio, if any, used or to be used for the taking of photographs and the recording of sound incorporated into such film is located in the United States;",
    "the aggregate playing time of portions of such film photographed outside the United States does not or will not exceed 20 percent of the playing time of such film; and",
    "not less than 80 percent of the total amount paid or to be paid for services performed in the making of such film is paid or to be paid to persons who are United States persons at the time such services are performed or consists of amounts which are fully taxable by the United States.",
    "For purposes of clause (v) of subparagraph (B)—",
    "there shall not be taken into account any amount which is contingent upon receipts or profits of the film and which is fully taxable by the United States (within the meaning of clause (ii)); and",
    "any amount paid or to be paid to a United States person, to a non-resident alien individual, or to a corporation which furnishes the services of an officer or employee to the borrower with respect to the making of a film, shall be treated as fully taxable by the United States only if the total amount received by such person, individual, officer, or employee for services performed in the making of such film is fully included in gross income for purposes of this chapter.",
    "In determining whether a corporation (hereinafter in this subsection referred to as “the domestic corporation”) is a DISC—",
    "A foreign corporation is a related foreign export corporation if—",
    "stock possessing more than 50 percent of the total combined voting power of all classes of stock entitled to vote is owned directly by the domestic corporation,",
    "95 percent or more of such foreign corporation’s gross receipts for its taxable year ending with or within the taxable year of the domestic corporation consists of qualified export receipts described in subparagraphs (A), (B), (C), and (D) of subsection (a)(1) and interest on any obligation described in paragraphs (3) and (4) of subsection (b), and",
    "the adjusted basis of the qualified export assets (described in paragraphs (1), (2), (3), and (4) of subsection (b)) held by such foreign corporation at the close of such taxable year equals or exceeds 95 percent of the sum of the adjusted basis of all assets held by it at the close of such taxable year.",
    "A foreign corporation is a related foreign export corporation if—",
    "stock possessing more than 50 percent of the total combined voting power of all classes of stock entitled to vote is owned directly by the domestic corporation, and",
    "its exclusive function is to hold real property for the exclusive use (under a lease or otherwise) of the domestic corporation.",
    "A foreign corporation is a related foreign export corporation if—",
    "less than 10 percent of the total combined voting power of all classes of stock entitled to vote of such foreign corporation is owned (within the meaning of section 1563 (d) and (e)) by the domestic corporation or by a controlled group of corporations (within the meaning of section 1563) of which the domestic corporation is a member, and",
    "the ownership of stock or securities in such foreign corporation by the domestic corporation is determined (under regulations prescribed by the Secretary) to be reasonably in furtherance of a transaction or transactions giving rise to qualified export receipts of the domestic corporation.",
    "For purposes of this part, the term “gross receipts” means the total receipts from the sale, lease, or rental of property held primarily for sale, lease, or rental in the ordinary course of trade or business, and gross income from all other sources. In the case of commissions on the sale, lease, or rental of property, the amount taken into account for purposes of this part as gross receipts shall be the gross receipts on the sale, lease, or rental of the property on which such commissions arose.",
    "For purposes of this part, the term “United States” includes the Commonwealth of Puerto Rico and the possessions of the United States."]
  -- US:994
  | .commission994 =>
    ["In the case of a sale of export property to a DISC by a person described in section 482, the taxable income of such DISC and such person shall be based upon a transfer price which would allow such DISC to derive taxable income attributable to such sale (regardless of the sales price actually charged) in an amount which does not exceed the greatest of—",
    "4 percent of the qualified export receipts on the sale of such property by the DISC plus 10 percent of the export promotion expenses of such DISC attributable to such receipts,",
    "50 percent of the combined taxable income of such DISC and such person which is attributable to the qualified export receipts on such property derived as the result of a sale by the DISC plus 10 percent of the export promotion expenses of such DISC attributable to such receipts, or",
    "taxable income based upon the sale price actually charged (but subject to the rules provided in section 482).",
    "The Secretary shall prescribe regulations setting forth—",
    "rules which are consistent with the rules set forth in subsection (a) for the application of this section in the case of commissions, rentals, and other income, and",
    "rules for the allocation of expenditures in computing combined taxable income under subsection (a)(2) in those cases where a DISC is seeking to establish or maintain a market for export property.",
    "For purposes of this section, the term “export promotion expenses” means those expenses incurred to advance the distribution or sale of export property for use, consumption, or distribution outside of the United States, but does not include income taxes. Such expenses shall also include freight expenses to the extent of 50 percent of the cost of shipping export property aboard airplanes owned and operated by United States persons or ships documented under the laws of the United States in those cases where law or regulations does not require that such property be shipped aboard such airplanes or ships."]
  -- US:995
  | .owners995 =>
    ["A shareholder of a DISC or former DISC shall be subject to taxation on the earnings and profits of a DISC as provided in this chapter, but subject to the modifications of this subpart.",
    "A shareholder of a DISC shall be treated as having received a distribution taxable as a dividend with respect to his stock in an amount which is equal to his pro rata share of the sum (or, if smaller, the earnings and profits for the taxable year) of—",
    "the gross interest derived during the taxable year from producer’s loans,",
    "the gain recognized by the DISC during the taxable year on the sale or exchange of property, other than property which in the hands of the DISC is a qualified export asset, previously transferred to it in a transaction in which gain was not recognized in whole or in part, but only to the extent that the transferor’s gain on the previous transfer was not recognized,",
    "the gain (other than the gain described in subparagraph (B)) recognized by the DISC during the taxable year on the sale or exchange of property (other than property which in the hands of the DISC is stock in trade or other property described in section 1221(a)(1)) previously transferred to it in a transaction in which gain was not recognized in whole or in part, but only to the extent that the transferor’s gain on the previous transfer was not recognized and would have been treated as ordinary income if the property had been sold or exchanged rather than transferred to the DISC,",
    "50 percent of the taxable income of the DISC for the taxable year attributable to military property,",
    "the taxable income of the DISC attributable to qualified export receipts of the DISC for the taxable year which exceed $10,000,000,",
    "the sum of—",
    "in the case of a shareholder which is a C corporation, one-seventeenth of the excess of the taxable income of the DISC for the taxable year, before reduction for any distributions during the year, over the sum of the amounts deemed distributed for the taxable year under subparagraphs (A), (B), (C), (D), and (E),",
    "an amount equal to 16 ⁄ 17 of the excess referred to in clause (i), multiplied by the international boycott factor determined under section 999, and",
    "any illegal bribe, kickback, or other payment (within the meaning of section 162(c)) paid by or on behalf of the DISC directly or indirectly to an official, employee, or agent in fact of a government, and",
    "the amount of foreign investment attributable to producer’s loans (as defined in subsection (d)) of a DISC for the taxable year.",
    "Distributions described in this paragraph shall be deemed to be received on the last day of the taxable year of the DISC in which the income was derived. In the case of a distribution described in subparagraph (G), earnings and profits for the taxable year shall include accumulated earnings and profits.",
    "A shareholder of a corporation which revoked its election to be treated as a DISC or failed to satisfy the conditions of section 992(a)(1) for a taxable year shall be deemed to have received (at the time specified in subparagraph (B)) a distribution taxable as a dividend equal to his pro rata share of the DISC income of such corporation accumulated during the immediately preceding consecutive taxable years for which the corporation was a DISC.",
    "Distributions described in subparagraph (A) shall be deemed to be received in equal installments on the last day of each of the 10 taxable years of the corporation following the year of the termination or disqualification described in subparagraph (A) (but in no case over more than twice the number of immediately preceding consecutive taxable years during which the corporation was a DISC).",
    "For purposes of paragraph (1)(D), taxable income of a DISC for the taxable year attributable to military property shall be determined by only taking into account—",
    "the gross income of the DISC for the taxable year which is attributable to military property, and",
    "the deductions which are properly apportioned or allocated to such income.",
    "For purposes of subparagraph (A), the term “military property” means any property which is an arm, ammunition, or implement of war designated in the munitions list published pursuant to section 38 of the Arms Export Control Act ( 22 U.S.C. 2778 ).",
    "For purposes of applying paragraph (1)(E), all DISC’s which are members of the same controlled group shall be treated as a single corporation.",
    "The dollar amount under paragraph (1)(E) shall be allocated among the DISC’s which are members of the same controlled group in a manner provided in regulations prescribed by the Secretary.",
    "If—",
    "a shareholder disposes of stock in a DISC or former DISC any gain recognized on such disposition shall be included in gross income as a dividend to the extent provided in paragraph (2), or",
    "stock of a DISC or former DISC is disposed of in a transaction in which the separate corporate existence of the DISC or former DISC is terminated other than by a mere change in place of organization, however effected, any gain realized on the disposition of such stock in the transaction shall be recognized notwithstanding any other provision of this title to the extent provided in paragraph (2) and to the extent so recognized shall be included in gross income as a dividend.",
    "The amounts described in paragraph (1) shall be included in gross income as a dividend to the extent of the accumulated DISC income of the DISC or former DISC which is attributable to the stock disposed of and which was accumulated in taxable years of such corporation during the period or periods the stock disposed of was held by the shareholder which disposed of such stock.",
    "For the purposes of this part—",
    "The amount of foreign investment attributable to producer’s loans of a DISC for a taxable year shall be the smallest of—",
    "the net increase in foreign assets by members of the controlled group (as defined in section 993(a)(3)) which includes the DISC,",
    "the actual foreign investment by domestic members of such group, or",
    "the amount of outstanding producer’s loans by such DISC to members of such controlled group.",
    "The term “net increase in foreign assets” of a controlled group means the excess of—",
    "the amount incurred by such group to acquire assets (described in section 1231(b)) located outside the United States over,",
    "the sum of—",
    "the depreciation with respect to assets of such group located outside the United States;",
    "the outstanding amount of stock or debt obligations of such group issued after December 31, 1971 , to persons other than the United States persons or any member of such group;",
    "one-half the earnings and profits of foreign members of such group and foreign branches of domestic members of such group;",
    "one-half the royalties and fees paid by foreign members of such group to domestic members of such group; and",
    "the uncommitted transitional funds of the group as determined under paragraph (4).",
    "For purposes of this paragraph, assets which are qualified export assets of a DISC (or would be qualified export assets if owned by a DISC) shall not be taken into account. Amounts described in this paragraph (other than in subparagraphs (B)(ii) and (v)) shall be taken into account only to the extent they are attributable to taxable years beginning after December 31, 1971 .",
    "The term “actual foreign investment” by domestic members of a controlled group means the sum of—",
    "contributions to capital of foreign members of the group by domestic members of the group after December 31, 1971 ,",
    "the outstanding amount of stock or debt obligations of foreign members of such group (other than normal trade indebtedness) issued after December 31, 1971 , to domestic members of such group,",
    "amounts transferred by domestic members of the group after December 31, 1971 , to foreign branches of such members, and",
    "one-half the earnings and profits of foreign members of such group and foreign branches of domestic members of such group for taxable years beginning after December 31, 1971 .",
    "As used in this subsection, the term “domestic member” means a domestic corporation which is a member of a controlled group (as defined in section 993(a)(3)), and the term “foreign member” means a foreign corporation which is a member of such a controlled group.",
    "The uncommitted transitional funds of the group shall be an amount equal to the sum of—",
    "the excess of—",
    "the amount of stock or debt obligations of domestic members of such group outstanding on December 31, 1971 , and issued on or after January 1, 1968 , to persons other than United States persons or any members of such group, but only to the extent the taxpayer establishes that such amount constitutes a long-term borrowing for purposes of the foreign direct investment program, over",
    "the net amount of actual foreign investment by domestic members of such group during the period that such stock or debt obligations have been outstanding; and",
    "the amount of liquid assets to the extent not included in subparagraph (A) held by foreign members of such group and foreign branches of domestic members of such group on October 31, 1971 , in excess of their reasonable working capital needs on such date.",
    "For purposes of this paragraph, the term “liquid assets” means money, bank deposits (not including time deposits), and indebtedness of 2 years or less to maturity on the date of acquisition; and the actual foreign investment shall be determined under paragraph (3) without regard to the date in subparagraph (A) of such paragraph and without regard to subparagraph (D) of such paragraph.",
    "Under regulations prescribed by the Secretary the determinations under this subsection shall be made on a cumulative basis with proper adjustments for amounts previously taken into account.",
    "If—",
    "a corporation owns, directly or indirectly, all of the stock of a subsidiary and a DISC,",
    "the subsidiary has been engaged in the active conduct of a trade or business (within the meaning of section 355(b)) throughout the 5–year period ending on the date of the transfer and continues to be so engaged thereafter, and",
    "during the taxable year of the subsidiary in which its stock is transferred and its preceding taxable year, such trade or business gives rise to qualified export receipts of the subsidiary and the DISC,",
    "then, under such terms and conditions as the Secretary by regulations shall prescribe, transfers of assets, stock, or both, will be deemed to be a reorganization within the meaning of section 368, a transaction to which section 355 applies, an exchange of stock to which section 351 applies, or a combination thereof. The preceding sentence shall apply only to the extent that the transfer or transfers involved are for the purpose of preventing the separation of the ownership of the stock in the DISC from the ownership of the trade or business which (during the base period) produced the export gross receipts of the DISC.",
    "A shareholder of a DISC shall pay for each taxable year interest in an amount equal to the product of—",
    "the shareholder’s DISC-related deferred tax liability for such year, and",
    "the base period T-bill rate.",
    "For purposes of this subsection—",
    "The term “shareholder’s DISC-related deferred tax liability” means, with respect to any taxable year of a shareholder of a DISC, the excess of—",
    "the amount which would be the tax liability of the shareholder for the taxable year if the deferred DISC income of such shareholder for such taxable year were included in gross income as ordinary income, over",
    "the actual amount of the tax liability of such shareholder for such taxable year.",
    "Determinations under the preceding sentence shall be made without regard to carrybacks to such taxable year.",
    "The Secretary shall prescribe regulations which provide such adjustments—",
    "to the accounts of the DISC, and",
    "to the amount of any carryover or carryback of the shareholder,",
    "as may be necessary or appropriate in the case of net operating losses, credits, and carryovers, and carrybacks of losses and credits.",
    "The term “tax liability” means the amount of the tax imposed by this chapter for the taxable year reduced by credits allowable against such tax (other than credits allowable under sections 31, 32, and 34).",
    "For purposes of this subsection—",
    "The term “deferred DISC income” means, with respect to any taxable year of a shareholder, the excess of—",
    "the shareholder’s pro rata share of accumulated DISC income (for periods after 1984) of the DISC as of the close of the computation year, over",
    "the amount of the distributions-in-excess-of-income for the taxable year of the DISC following the computation year.",
    "For purposes of applying subparagraph (A) with respect to any taxable year of a shareholder, the computation year is the taxable year of the DISC which ends with (or within) the taxable year of the shareholder which precedes the taxable year of the shareholder for which the amount of deferred DISC income is being determined.",
    "For purposes of subparagraph (A), the term “distributions-in-excess-of-income” means, with respect to any taxable year of a DISC, the excess (if any) of—",
    "the amount of actual distributions to the shareholder out of accumulated DISC income, over",
    "the shareholder’s pro rata share of the DISC income for such taxable year.",
    "For purposes of this subsection, the term “base period T-bill rate” means the annual rate of interest determined by the Secretary to be equivalent to the average of the 1-year constant maturity Treasury yields, as published by the Board of Governors of the Federal Reserve System, for the 1-year period ending on September 30 of the calendar year ending with (or of the most recent calendar year ending before) the close of the taxable year of the shareholder.",
    "The Secretary shall prescribe such regulations as may be necessary for the application of this subsection to short years of the DISC, the shareholder, or both.",
    "The interest accrued during any taxable year which a shareholder is required to pay under paragraph (1) shall be treated, for purposes of this title, as interest payable under section 6601 and shall be paid by the shareholder at the time the tax imposed by this chapter for such taxable year is required to be paid.",
    "For purposes of this subsection, the term “DISC” includes a former DISC.",
    "If any organization described in subsection (a)(2) or (b)(2) of section 511 (or any other person otherwise subject to tax under section 511) is a shareholder in a DISC—",
    "any amount deemed distributed to such shareholder under subsection (b),",
    "any actual distribution to such shareholder which under section 996 is treated as out of accumulated DISC income, and",
    "any gain which is treated as a dividend under subsection (c),",
    "shall be treated as derived from the conduct of an unrelated trade or business (and the modifications of section 512(b) shall not apply). The rules of the preceding sentence shall apply also for purposes of determining any such shareholder’s DISC-related deferred tax liability under subsection (f)."]
  -- US:996
  | .priority996 =>
    ["Any actual distribution (other than a distribution described in paragraph (2) or to which section 995(c) applies) to a shareholder by a DISC (or former DISC) which is made out of earnings and profits shall be treated as made—",
    "first, out of previously taxed income, to the extent thereof,",
    "second, out of accumulated DISC income, to the extent thereof, and",
    "finally, out of other earnings and profits.",
    "Any actual distribution made pursuant to section 992(c) (relating to distributions to meet qualification requirements), and any deemed distribution pursuant to section 995(b)(1)(G) (relating to foreign investment attributable to producer’s loans), shall be treated as made—",
    "first, out of accumulated DISC income, to the extent thereof,",
    "second, out of the earnings and profits described in paragraph (1)(C), to the extent thereof, and",
    "finally, out of previously taxed income.",
    "In the case of any amount of any actual distribution to a C corporation made pursuant to section 992(c) which is required to satisfy the condition of section 992(a)(1)(A), the preceding sentence shall apply to 16/17ths of such amount and paragraph (1) shall apply to the remaining 1/17th of such amount.",
    "Amounts distributed out of previously taxed income shall be excluded by the distributee from gross income except for gains described in subsection (e)(2), and shall reduce the amount of the previously taxed income.",
    "If for any taxable year a DISC, or a former DISC, incurs a deficit in earnings and profits, such deficit shall be chargeable—",
    "first, to earnings and profits described in subsection (a)(1)(C), to the extent thereof,",
    "second, to accumulated DISC income, to the extent thereof, and",
    "finally, to previously taxed income, except that a deficit in earnings and profits shall not be applied against accumulated DISC income which has been determined is to be deemed distributed to the shareholders (pursuant to section 995(b)(2)(A)) as a result of a revocation of election or other disqualification.",
    "Any actual distribution made during a taxable year shall be treated as being made subsequent to any deemed distribution made during such year. Any actual distribution made pursuant to section 992(c) (relating to distributions to meet qualification requirements) shall be treated as being made before any other actual distributions during the taxable year.",
    "If—",
    "gain with respect to a share of stock of a DISC or former DISC is treated under section 995(c) as a dividend or as ordinary income, and",
    "any person subsequently receives an actual distribution made out of accumulated DISC income, or a deemed distribution made pursuant to section 995(b)(2), with respect to such share,",
    "such person shall treat such distribution in the same manner as a distribution from previously taxed income to the extent that (i) the gain referred to in subparagraph (A), exceeds (ii) any other amounts with respect to such share which were treated under this paragraph as made from previously taxed income. In applying this paragraph with respect to a share of stock in a DISC or former DISC, gain on the acquisition of such share by the DISC or former DISC or gain on a transaction prior to such acquisition shall not be considered gain referred to in subparagraph (A).",
    "If section 995(c) applies to a redemption of stock in a DISC or former DISC, the accumulated DISC income shall be reduced by an amount equal to the gain described in section 995(c) with respect to such stock which is (or has been) treated as ordinary income, except to the extent distributions with respect to such stock have been treated under paragraph (1).",
    "Amounts representing deemed distributions as provided in section 995(b) shall increase the basis of the stock with respect to which the distribution is made.",
    "The portion of an actual distribution made out of previously taxed income shall reduce the basis of the stock with respect to which it is made, and to the extent that it exceeds the adjusted basis of such stock, shall be treated as gain from the sale or exchange of property. In the case of stock includible in the gross estate of a decedent for which an election is made under section 2032 (relating to alternate valuation), this paragraph shall not apply to any distribution made after the date of the decedent’s death and before the alternate valuation date provided by section 2032.",
    "For purposes of this part:",
    "The earnings and profits derived by a corporation during a taxable year in which such corporation is a DISC, before reduction for any distributions during the year, but reduced by amounts deemed distributed under section 995(b)(1), shall constitute the DISC income for such year. The earnings and profits of a DISC for a taxable year include any amounts includible in such DISC’s gross income pursuant to section 951(a) for such year. Accumulated DISC income shall be reduced by deemed distributions under section 995(b)(2).",
    "Earnings and profits deemed distributed under section 995(b) for a taxable year shall constitute previously taxed income for such year.",
    "The earnings and profits for a taxable year which are described in neither paragraph (1) nor (2) shall constitute the other earnings and profits for such year.",
    "In the case of a shareholder who is a nonresident alien individual or a foreign corporation, trust, or estate, gains referred to in section 995(c) and all distributions out of accumulated DISC income including deemed distributions shall be treated as gains and distributions which are effectively connected with the conduct of a trade or business conducted through a permanent establishment of such shareholder within the United States and which are derived from sources within the United States."]
  -- US:997
  | .basis997 =>
    ["For purposes of applying the provisions of subchapter C of chapter 1, any distribution in property to a corporation by a DISC or former DISC which is made out of previously taxed income or accumulated DISC income shall—",
    "be treated as a distribution in the same amount as if such distribution of property were made to an individual, and",
    "have a basis, in the hands of the recipient corporation, equal to the amount determined under paragraph (1)."]
  -- US:965
  | .deferred965 =>
    ["In the case of the last taxable year of a deferred foreign income corporation which begins before January 1, 2018 , the subpart F income of such foreign corporation (as otherwise determined for such taxable year under section 952) shall be increased by the greater of—",
    "the accumulated post-1986 deferred foreign income of such corporation determined as of November 2, 2017 , or",
    "the accumulated post-1986 deferred foreign income of such corporation determined as of December 31, 2017 .",
    "In the case of a taxpayer which is a United States shareholder with respect to at least one deferred foreign income corporation and at least one E&P deficit foreign corporation, the amount which would (but for this subsection) be taken into account under section 951(a)(1) by reason of subsection (a) as such United States shareholder’s pro rata share of the subpart F income of each deferred foreign income corporation shall be reduced by the amount of such United States shareholder’s aggregate foreign E&P deficit which is allocated under paragraph (2) to such deferred foreign income corporation.",
    "The aggregate foreign E&P deficit of any United States shareholder shall be allocated among the deferred foreign income corporations of such United States shareholder in an amount which bears the same proportion to such aggregate as—",
    "such United States shareholder’s pro rata share of the accumulated post-1986 deferred foreign income of each such deferred foreign income corporation, bears to",
    "the aggregate of such United States shareholder’s pro rata share of the accumulated post-1986 deferred foreign income of all deferred foreign income corporations of such United States shareholder.",
    "For purposes of this subsection—",
    "The term “aggregate foreign E&P deficit” means, with respect to any United States shareholder, the lesser of—",
    "the aggregate of such shareholder’s pro rata shares of the specified E&P deficits of the E&P deficit foreign corporations of such shareholder, or",
    "the amount determined under paragraph (2)(B).",
    "If the amount described in clause (i)(II) is less than the amount described in clause (i)(I), then the shareholder shall designate, in such form and manner as the Secretary determines—",
    "the amount of the specified E&P deficit which is to be taken into account for each E&P deficit corporation with respect to the taxpayer, and",
    "in the case of an E&P deficit corporation which has a qualified deficit (as defined in section 952), the portion (if any) of the deficit taken into account under subclause (I) which is attributable to a qualified deficit, including the qualified activities to which such portion is attributable.",
    "The term “E&P deficit foreign corporation” means, with respect to any taxpayer, any specified foreign corporation with respect to which such taxpayer is a United States shareholder, if, as of November 2, 2017 —",
    "such specified foreign corporation has a deficit in post-1986 earnings and profits,",
    "such corporation was a specified foreign corporation, and",
    "such taxpayer was a United States shareholder of such corporation.",
    "The term “specified E&P deficit” means, with respect to any E&P deficit foreign corporation, the amount of the deficit referred to in subparagraph (B).",
    "For purposes of applying section 959 in any taxable year beginning with the taxable year described in subsection (a), with respect to any United States shareholder of a deferred foreign income corporation, an amount equal to such shareholder’s reduction under paragraph (1) which is allocated to such deferred foreign income corporation under this subsection shall be treated as an amount which was included in the gross income of such United States shareholder under section 951(a).",
    "For purposes of this title, with respect to any taxable year beginning with the taxable year described in subsection (a), a United States shareholder’s pro rata share of the earnings and profits of any E&P deficit foreign corporation under this subsection shall be increased by the amount of the specified E&P deficit of such corporation taken into account by such shareholder under paragraph (1), and, for purposes of section 952, such increase shall be attributable to the same activity to which the deficit so taken into account was attributable.",
    "In the case of any affiliated group which includes at least one E&P net surplus shareholder and one E&P net deficit shareholder, the amount which would (but for this paragraph) be taken into account under section 951(a)(1) by reason of subsection (a) by each such E&P net surplus shareholder shall be reduced (but not below zero) by such shareholder’s applicable share of the affiliated group’s aggregate unused E&P deficit.",
    "For purposes of this paragraph, the term “E&P net surplus shareholder” means any United States shareholder which would (determined without regard to this paragraph) take into account an amount greater than zero under section 951(a)(1) by reason of subsection (a).",
    "For purposes of this paragraph, the term “E&P net deficit shareholder” means any United States shareholder if—",
    "the aggregate foreign E&P deficit with respect to such shareholder (as defined in paragraph (3)(A) without regard to clause (i)(II) thereof), exceeds",
    "the amount which would (but for this subsection) be taken into account by such shareholder under section 951(a)(1) by reason of subsection (a).",
    "For purposes of this paragraph—",
    "The term “aggregate unused E&P deficit” means, with respect to any affiliated group, the lesser of—",
    "the sum of the excesses described in subparagraph (C), determined with respect to each E&P net deficit shareholder in such group, or",
    "the amount determined under subparagraph (E)(ii).",
    "If the group ownership percentage of any E&P net deficit shareholder is less than 100 percent, the amount of the excess described in subparagraph (C) which is taken into account under clause (i)(I) with respect to such E&P net deficit shareholder shall be such group ownership percentage of such amount.",
    "For purposes of this paragraph, the term “applicable share” means, with respect to any E&P net surplus shareholder in any affiliated group, the amount which bears the same proportion to such group’s aggregate unused E&P deficit as—",
    "the product of—",
    "such shareholder’s group ownership percentage, multiplied by",
    "the amount which would (but for this paragraph) be taken into account under section 951(a)(1) by reason of subsection (a) by such shareholder, bears to",
    "the aggregate amount determined under clause (i) with respect to all E&P net surplus shareholders in such group.",
    "For purposes of this paragraph, the term “group ownership percentage” means, with respect to any United States shareholder in any affiliated group, the percentage of the value of the stock of such United States shareholder which is held by other includible corporations in such affiliated group. Notwithstanding the preceding sentence, the group ownership percentage of the common parent of the affiliated group is 100 percent. Any term used in this subparagraph which is also used in section 1504 shall have the same meaning as when used in such section.",
    "In the case of a United States shareholder of a deferred foreign income corporation, there shall be allowed as a deduction for the taxable year in which an amount is included in the gross income of such United States shareholder under section 951(a)(1) by reason of this section an amount equal to the sum of—",
    "the United States shareholder’s 8 percent rate equivalent percentage of the excess (if any) of—",
    "the amount so included as gross income, over",
    "the amount of such United States shareholder’s aggregate foreign cash position, plus",
    "the United States shareholder’s 15.5 percent rate equivalent percentage of so much of the amount described in subparagraph (A)(ii) as does not exceed the amount described in subparagraph (A)(i).",
    "For purposes of this subsection—",
    "The term “8 percent rate equivalent percentage” means, with respect to any United States shareholder for any taxable year, the percentage which would result in the amount to which such percentage applies being subject to a 8 percent rate of tax determined by only taking into account a deduction equal to such percentage of such amount and the highest rate of tax specified in section 11 for such taxable year. In the case of any taxable year of a United States shareholder to which section 15 applies, the highest rate of tax under section 11 before the effective date of the change in rates and the highest rate of tax under section 11 after the effective date of such change shall each be taken into account under the preceding sentence in the same proportions as the portion of such taxable year which is before and after such effective date, respectively.",
    "The term “15.5 percent rate equivalent percentage” means, with respect to any United States shareholder for any taxable year, the percentage determined under subparagraph (A) applied by substituting “15.5 percent rate of tax” for “8 percent rate of tax”.",
    "For purposes of this subsection—",
    "The term “aggregate foreign cash position” means, with respect to any United States shareholder, the greater of—",
    "the aggregate of such United States shareholder’s pro rata share of the cash position of each specified foreign corporation of such United States shareholder determined as of the close of the last taxable year of such specified foreign corporation which begins before January 1, 2018 , or",
    "one half of the sum of—",
    "the aggregate described in clause (i) determined as of the close of the last taxable year of each such specified foreign corporation which ends before November 2, 2017 , plus",
    "the aggregate described in clause (i) determined as of the close of the taxable year of each such specified foreign corporation which precedes the taxable year referred to in subclause (I).",
    "For purposes of this paragraph, the cash position of any specified foreign corporation is the sum of—",
    "cash held by such foreign corporation,",
    "the net accounts receivable of such foreign corporation, plus",
    "the fair market value of the following assets held by such corporation:",
    "Personal property which is of a type that is actively traded and for which there is an established financial market.",
    "Commercial paper, certificates of deposit, the securities of the Federal government and of any State or foreign government.",
    "Any foreign currency.",
    "Any obligation with a term of less than one year.",
    "Any asset which the Secretary identifies as being economically equivalent to any asset described in this subparagraph.",
    "For purposes of this paragraph, the term “net accounts receivable” means, with respect to any specified foreign corporation, the excess (if any) of—",
    "such corporation’s accounts receivable, over",
    "such corporation’s accounts payable (determined consistent with the rules of section 461).",
    "Cash positions of a specified foreign corporation described in clause (ii), (iii)(I), or (iii)(IV) of subparagraph (B) shall not be taken into account by a United States shareholder under subparagraph (A) to the extent that such United States shareholder demonstrates to the satisfaction of the Secretary that such amount is so taken into account by such United States shareholder with respect to another specified foreign corporation.",
    "An entity (other than a corporation) shall be treated as a specified foreign corporation of a United States shareholder for purposes of determining such United States shareholder’s aggregate foreign cash position if any interest in such entity is held by a specified foreign corporation of such United States shareholder (determined after application of this subparagraph) and such entity would be a specified foreign corporation of such United States shareholder if such entity were a foreign corporation.",
    "If the Secretary determines that a principal purpose of any transaction was to reduce the aggregate foreign cash position taken into account under this subsection, such transaction shall be disregarded for purposes of this subsection.",
    "For purposes of this section—",
    "The term “deferred foreign income corporation” means, with respect to any United States shareholder, any specified foreign corporation of such United States shareholder which has accumulated post-1986 deferred foreign income (as of the date referred to in paragraph (1) or (2) of subsection (a)) greater than zero.",
    "The term “accumulated post-1986 deferred foreign income” means the post-1986 earnings and profits except to the extent such earnings—",
    "are attributable to income of the specified foreign corporation which is effectively connected with the conduct of a trade or business within the United States and subject to tax under this chapter, or",
    "in the case of a controlled foreign corporation, if distributed, would be excluded from the gross income of a United States shareholder under section 959.",
    "To the extent provided in regulations or other guidance prescribed by the Secretary, in the case of any controlled foreign corporation which has shareholders which are not United States shareholders, accumulated post-1986 deferred foreign income shall be appropriately reduced by amounts which would be described in subparagraph (B) if such shareholders were United States shareholders.",
    "The term “post-1986 earnings and profits” means the earnings and profits of the foreign corporation (computed in accordance with sections 964(a) and 986, and by only taking into account periods when the foreign corporation was a specified foreign corporation) accumulated in taxable years beginning after December 31, 1986 , and determined—",
    "as of the date referred to in paragraph (1) or (2) of subsection (a), whichever is applicable with respect to such foreign corporation, and",
    "without diminution by reason of dividends distributed during the taxable year described in subsection (a) other than dividends distributed to another specified foreign corporation.",
    "For purposes of this section, the term “specified foreign corporation” means—",
    "any controlled foreign corporation, and",
    "any foreign corporation with respect to which one or more domestic corporations is a United States shareholder.",
    "For purposes of sections 951 and 961, a foreign corporation described in paragraph (1)(B) shall be treated as a controlled foreign corporation solely for purposes of taking into account the subpart F income of such corporation under subsection (a) (and for purposes of applying subsection (f)).",
    "Such term shall not include any corporation which is a passive foreign investment company (as defined in section 1297) with respect to the shareholder and which is not a controlled foreign corporation.",
    "For purposes of this section, the determination of any United States shareholder’s pro rata share of any amount with respect to any specified foreign corporation shall be determined under rules similar to the rules of section 951(a)(2) by treating such amount in the same manner as subpart F income (and by treating such specified foreign corporation as a controlled foreign corporation).",
    "The portion which is included in the income of a United States shareholder under section 951(a)(1) by reason of subsection (a) which is equal to the deduction allowed under subsection (c) by reason of such inclusion—",
    "shall be treated as income exempt from tax for purposes of sections 705(a)(1)(B) and 1367(a)(1)(A), and",
    "shall not be treated as income exempt from tax for purposes of determining whether an adjustment shall be made to an accumulated adjustment account under section 1368(e)(1)(A).",
    "No credit shall be allowed under section 901 for the applicable percentage of any taxes paid or accrued (or treated as paid or accrued) with respect to any amount for which a deduction is allowed under this section.",
    "For purposes of this subsection, the term “applicable percentage” means the amount (expressed as a percentage) equal to the sum of—",
    "0.771 multiplied by the ratio of—",
    "the excess to which subsection (c)(1)(A) applies, divided by",
    "the sum of such excess plus the amount to which subsection (c)(1)(B) applies, plus",
    "0.557 multiplied by the ratio of—",
    "the amount to which subsection (c)(1)(B) applies, divided by",
    "the sum described in subparagraph (A)(ii).",
    "No deduction shall be allowed under this chapter for any tax for which credit is not allowable under section 901 by reason of paragraph (1) (determined by treating the taxpayer as having elected the benefits of subpart A of part III of subchapter N).",
    "With respect to the taxes treated as paid or accrued by a domestic corporation with respect to amounts which are includible in gross income of such domestic corporation by reason of this section, section 78 shall apply only to so much of such taxes as bears the same proportion to the amount of such taxes as—",
    "the excess of—",
    "the amounts which are includible in gross income of such domestic corporation by reason of this section, over",
    "the deduction allowable under subsection (c) with respect to such amounts, bears to",
    "such amounts.",
    "In the case of a United States shareholder of a deferred foreign income corporation, such United States shareholder may elect to pay the net tax liability under this section in 8 installments of the following amounts:",
    "8 percent of the net tax liability in the case of each of the first 5 of such installments,",
    "15 percent of the net tax liability in the case of the 6th such installment,",
    "20 percent of the net tax liability in the case of the 7th such installment, and",
    "25 percent of the net tax liability in the case of the 8th such installment.",
    "If an election is made under paragraph (1), the first installment shall be paid on the due date (determined without regard to any extension of time for filing the return) for the return of tax for the taxable year described in subsection (a) and each succeeding installment shall be paid on the due date (as so determined) for the return of tax for the taxable year following the taxable year with respect to which the preceding installment was made.",
    "If there is an addition to tax for failure to timely pay any installment required under this subsection, a liquidation or sale of substantially all the assets of the taxpayer (including in a title 11 or similar case), a cessation of business by the taxpayer, or any similar circumstance, then the unpaid portion of all remaining installments shall be due on the date of such event (or in the case of a title 11 or similar case, the day before the petition is filed). The preceding sentence shall not apply to the sale of substantially all the assets of a taxpayer to a buyer if such buyer enters into an agreement with the Secretary under which such buyer is liable for the remaining installments due under this subsection in the same manner as if such buyer were the taxpayer.",
    "If an election is made under paragraph (1) to pay the net tax liability under this section in installments and a deficiency has been assessed with respect to such net tax liability, the deficiency shall be prorated to the installments payable under paragraph (1). The part of the deficiency so prorated to any installment the date for payment of which has not arrived shall be collected at the same time as, and as a part of, such installment. The part of the deficiency so prorated to any installment the date for payment of which has arrived shall be paid upon notice and demand from the Secretary. This subsection shall not apply if the deficiency is due to negligence, to intentional disregard of rules and regulations, or to fraud with intent to evade tax.",
    "Any election under paragraph (1) shall be made not later than the due date for the return of tax for the taxable year described in subsection (a) and shall be made in such manner as the Secretary shall provide.",
    "For purposes of this subsection—",
    "The net tax liability under this section with respect to any United States shareholder is the excess (if any) of—",
    "such taxpayer’s net income tax for the taxable year in which an amount is included in the gross income of such United States shareholder under section 951(a)(1) by reason of this section, over",
    "such taxpayer’s net income tax for such taxable year determined—",
    "without regard to this section, and",
    "without regard to any income or deduction properly attributable to a dividend received by such United States shareholder from any deferred foreign income corporation.",
    "The term “net income tax” means the regular tax liability reduced by the credits allowed under subparts A, B, and D of part IV of subchapter A.",
    "In the case of any S corporation which is a United States shareholder of a deferred foreign income corporation, each shareholder of such S corporation may elect to defer payment of such shareholder’s net tax liability under this section with respect to such S corporation until the shareholder’s taxable year which includes the triggering event with respect to such liability. Any net tax liability payment of which is deferred under the preceding sentence shall be assessed on the return of tax as an addition to tax in the shareholder’s taxable year which includes such triggering event.",
    "In the case of any shareholder’s net tax liability under this section with respect to any S corporation, the triggering event with respect to such liability is whichever of the following occurs first:",
    "Such corporation ceases to be an S corporation (determined as of the first day of the first taxable year that such corporation is not an S corporation).",
    "A liquidation or sale of substantially all the assets of such S corporation (including in a title 11 or similar case), a cessation of business by such S corporation, such S corporation ceases to exist, or any similar circumstance.",
    "A transfer of any share of stock in such S corporation by the taxpayer (including by reason of death, or otherwise).",
    "In the case of a transfer of less than all of the taxpayer’s shares of stock in the S corporation, such transfer shall only be a triggering event with respect to so much of the taxpayer’s net tax liability under this section with respect to such S corporation as is properly allocable to such stock.",
    "A transfer described in clause (iii) of subparagraph (A) shall not be treated as a triggering event if the transferee enters into an agreement with the Secretary under which such transferee is liable for net tax liability with respect to such stock in the same manner as if such transferee were the taxpayer.",
    "A shareholder’s net tax liability under this section with respect to any S corporation is the net tax liability under this section which would be determined under subsection (h)(6) if the only subpart F income taken into account by such shareholder by reason of this section were allocations from such S corporation.",
    "In the case of a taxpayer which elects to defer payment under paragraph (1)—",
    "subsection (h) shall be applied separately with respect to the liability to which such election applies,",
    "an election under subsection (h) with respect to such liability shall be treated as timely made if made not later than the due date for the return of tax for the taxable year in which the triggering event with respect to such liability occurs,",
    "the first installment under subsection (h) with respect to such liability shall be paid not later than such due date (but determined without regard to any extension of time for filing the return), and",
    "if the triggering event with respect to any net tax liability is described in paragraph (2)(A)(ii), an election under subsection (h) with respect to such liability may be made only with the consent of the Secretary.",
    "If any shareholder of an S corporation elects to defer payment under paragraph (1), such S corporation shall be jointly and severally liable for such payment and any penalty, addition to tax, or additional amount attributable thereto.",
    "Any limitation on the time period for the collection of a liability deferred under this subsection shall not be treated as beginning before the date of the triggering event with respect to such liability.",
    "Any shareholder of an S corporation which makes an election under paragraph (1) shall report the amount of such shareholder’s deferred net tax liability on such shareholder’s return of tax for the taxable year for which such election is made and on the return of tax for each taxable year thereafter until such amount has been fully assessed on such returns.",
    "For purposes of this paragraph, the term “deferred net tax liability” means, with respect to any taxable year, the amount of net tax liability payment of which has been deferred under paragraph (1) and which has not been assessed on a return of tax for any prior taxable year.",
    "In the case of any failure to report any amount required to be reported under subparagraph (A) with respect to any taxable year before the due date for the return of tax for such taxable year, there shall be assessed on such return as an addition to tax 5 percent of such amount.",
    "Any election under paragraph (1)—",
    "shall be made by the shareholder of the S corporation not later than the due date for such shareholder’s return of tax for the taxable year which includes the close of the taxable year of such S corporation in which the amount described in subsection (a) is taken into account, and",
    "shall be made in such manner as the Secretary shall provide.",
    "Each S corporation which is a United States shareholder of a specified foreign corporation shall report in its return of tax under section 6037(a) the amount includible in its gross income for such taxable year by reason of this section and the amount of the deduction allowable by subsection (c). Any copy provided to a shareholder under section 6037(b) shall include a statement of such shareholder’s pro rata share of such amounts.",
    "Notwithstanding section 6501, the limitation on the time period for the assessment of the net tax liability under this section (as defined in subsection (h)(6)) shall not expire before the date that is 6 years after the return for the taxable year described in such subsection was filed.",
    "If a deduction is allowed under subsection (c) to a United States shareholder and such shareholder first becomes an expatriated entity at any time during the 10-year period beginning on the date of the enactment of the Tax Cuts and Jobs Act 1 1 See References in Text note below. (with respect to a surrogate foreign corporation which first becomes a surrogate foreign corporation during such period), then—",
    "the tax imposed by this chapter shall be increased for the first taxable year in which such taxpayer becomes an expatriated entity by an amount equal to 35 percent of the amount of the deduction allowed under subsection (c), and",
    "no credits shall be allowed against the increase in tax under subparagraph (A).",
    "For purposes of this subsection, the term “expatriated entity” has the same meaning given such term under section 7874(a)(2), except that such term shall not include an entity if the surrogate foreign corporation with respect to the entity is treated as a domestic corporation under section 7874(b).",
    "For purposes of this subsection, the term “surrogate foreign corporation” has the meaning given such term in section 7874(a)(2)(B).",
    "If a real estate investment trust is a United States shareholder in 1 or more deferred foreign income corporations—",
    "any amount required to be taken into account under section 951(a)(1) by reason of this section shall not be taken into account as gross income of the real estate investment trust for purposes of applying paragraphs (2) and (3) of section 856(c) to any taxable year for which such amount is taken into account under section 951(a)(1), and",
    "if the real estate investment trust elects the application of this subparagraph, notwithstanding subsection (a), any amount required to be taken into account under section 951(a)(1) by reason of this section shall, in lieu of the taxable year in which it would otherwise be included in gross income (for purposes of the computation of real estate investment trust taxable income under section 857(b)), be included in gross income as follows:",
    "8 percent of such amount in the case of each of the taxable years in the 5-taxable year period beginning with the taxable year in which such amount would otherwise be included.",
    "15 percent of such amount in the case of the 1st taxable year following such period.",
    "20 percent of such amount in the case of the 2nd taxable year following such period.",
    "25 percent of such amount in the case of the 3rd taxable year following such period.",
    "Any election under paragraph (1)(B) shall be made not later than the due date for the first taxable year in the 5-taxable year period described in clause (i) of paragraph (1)(B) and shall be made in such manner as the Secretary shall provide.",
    "If an election under paragraph (1)(B) is in effect with respect to any real estate investment trust, the following rules shall apply:",
    "For purposes of subsection (c)(1)—",
    "the aggregate amount to which subparagraph (A) or (B) of subsection (c)(1) applies shall be determined without regard to the election,",
    "each such aggregate amount shall be allocated to each taxable year described in paragraph (1)(B) in the same proportion as the amount included in the gross income of such United States shareholder under section 951(a)(1) by reason of this section is allocated to each such taxable year.",
    "The real estate investment trust may not make an election under subsection (g) for any taxable year described in paragraph (1)(B).",
    "If there is a liquidation or sale of substantially all the assets of the real estate investment trust (including in a title 11 or similar case), a cessation of business by such trust, or any similar circumstance, then any amount not yet included in gross income under paragraph (1)(B) shall be included in gross income as of the day before the date of the event and the unpaid portion of any tax liability with respect to such inclusion shall be due on the date of such event (or in the case of a title 11 or similar case, the day before the petition is filed).",
    "If a United States shareholder of a deferred foreign income corporation elects the application of this subsection for the taxable year described in subsection (a), then the amount described in paragraph (2) shall not be taken into account—",
    "in determining the amount of the net operating loss deduction under section 172 of such shareholder for such taxable year, or",
    "in determining the amount of taxable income for such taxable year which may be reduced by net operating loss carryovers or carrybacks to such taxable year under section 172.",
    "The amount described in this paragraph is the sum of—",
    "the amount required to be taken into account under section 951(a)(1) by reason of this section (determined after the application of subsection (c)), plus",
    "in the case of a domestic corporation which chooses to have the benefits of subpart A of part III of subchapter N for the taxable year, the taxes deemed to be paid by such corporation under subsections (a) and (b) of section 960 for such taxable year with respect to the amount described in subparagraph (A) which are treated as a dividends 2 2 So in original. under section 78.",
    "Any election under this subsection shall be made not later than the due date (including extensions) for filing the return of tax for the taxable year and shall be made in such manner as the Secretary shall prescribe.",
    "The Secretary shall prescribe such regulations or other guidance as may be necessary or appropriate to carry out the provisions of this section, including—",
    "regulations or other guidance to provide appropriate basis adjustments, and",
    "regulations or other guidance to prevent the avoidance of the purposes of this section, including through a reduction in earnings and profits, through changes in entity classification or accounting methods, or otherwise."]
  -- CA:17207@RTC17207.20092992
  | .tax17207 =>
    ["(a) An excess disaster loss, as defined in subdivision (c), shall be carried to other taxable years as provided in subdivision (b), with respect to losses resulting from any of the following disasters:",
    "(1) Forest fire or any other related casualty occurring in 1985 in California.",
    "(2) Storm, flooding, or any other related casualty occurring in 1986 in California.",
    "(3) Any loss sustained during 1987 as a result of a forest fire or any other related casualty.",
    "(4) Earthquake, aftershock, or any other related casualty occurring in 1987 in California.",
    "(5) Earthquake, aftershock, or any other related casualty occurring in 1989 in California.",
    "(6) Any loss sustained during 1990 as a result of fire or any other related casualty in California.",
    "(7) Any loss sustained as a result of the Oakland/Berkeley Fire of 1991, or any other related casualty.",
    "(8) Any loss sustained as a result of storm, flooding, or any other related casualty occurring in February 1992 in California.",
    "(9) Earthquake, aftershock, or any other related casualty occurring in April 1992 in the County of Humboldt.",
    "(10) Riots, arson, or any other related casualty occurring in April or May 1992 in California.",
    "(11) Any loss sustained as a result of the earthquakes that occurred in the County of San Bernardino in June and July of 1992, or any other related casualty.",
    "(12) Any loss sustained as a result of the Fountain Fire that occurred in the County of Shasta, or as a result of either of the fires in the Counties of Calaveras and Trinity that occurred in August 1992, or any other related casualty.",
    "(13) Any loss sustained as a result of storm, flooding, or any other related casualty that occurred in the Counties of Alpine, Contra Costa, Fresno, Humboldt, Imperial, Lassen, Los Angeles, Madera, Mendocino, Modoc, Monterey, Napa, Orange, Plumas, Riverside, San Bernardino, San Diego, Santa Barbara, Sierra, Siskiyou, Sonoma, Tehama, Trinity, and Tulare, and the City of Fillmore in January 1993.",
    "(14) Any loss sustained as a result of a fire that occurred in the Counties of Los Angeles, Orange, Riverside, San Bernardino, San Diego, and Ventura, during October or November of 1993, or any other related casualty.",
    "(15) Any loss sustained as a result of the earthquake, aftershocks, or any other related casualty that occurred in the Counties of Los Angeles, Orange, and Ventura on or after January 17, 1994.",
    "(16) Any loss sustained as a result of a fire that occurred in the County of San Luis Obispo during August of 1994, or any other related casualty.",
    "(17) Any loss sustained as a result of the storms or flooding occurring in 1995, or any other related casualty, sustained in any county of this state subject to a disaster declaration with respect to the storms and flooding.",
    "(18) Any loss sustained as a result of the storms or flooding occurring in December 1996 or January 1997, or any related casualty, sustained in any county of this state subject to a disaster declaration with respect to the storms or flooding.",
    "(19) Any loss sustained as a result of the storms or flooding occurring in February 1998, or any related casualty, sustained in any county of this state subject to a disaster declaration with respect to the storms or flooding.",
    "(20) Any loss sustained as a result of a freeze occurring in the winter of 1998–99, or any related casualty, sustained in any county of this state subject to a disaster declaration with respect to the freeze.",
    "(21) Any loss sustained as a result of an earthquake occurring in September 2000, that was included in the Governor’s proclamation of a state of emergency for the County of Napa.",
    "(22) Any loss sustained as a result of the Middle River levee break in San Joaquin County occurring in June 2004.",
    "(23) Any losses sustained as a result of the fires that occurred in the Counties of Los Angeles, Riverside, San Bernardino, San Diego, and Ventura in October and November 2003, or as a result of floods, mudflows, and debris flows, directly related to fires.",
    "(24) Any losses sustained in the Counties of Santa Barbara and San Luis Obispo as a result of the San Simeon earthquake, aftershocks, and any other related casualties.",
    "(25) Any losses sustained as a result of the wildfires that occurred in Shasta County, commencing August 11, 2004, and any other related casualty.",
    "(26) Any loss sustained in the Counties of Kern, Los Angeles, Orange, Riverside, San Bernardino, San Diego, Santa Barbara, and Ventura as a result of the severe rainstorms, related flooding and slides, and any other related casualties, that occurred in December 2004, January 2005, February 2005, March 2005, or June 2005.",
    "(27) Any loss sustained in the Counties of Alameda, Alpine, Amador, Butte, Calaveras, Colusa, Contra Costa, Del Norte, El Dorado, Fresno, Humboldt, Kings, Lake, Lassen, Madera, Marin, Mariposa, Mendocino, Merced, Monterey, Napa, Nevada, Placer, Plumas, Sacramento, San Joaquin, San Luis Obispo, San Mateo, Santa Cruz, Shasta, Sierra, Siskiyou, Solano, Sonoma, Stanislaus, Sutter, Trinity, Tulare, Tuolumne, Yolo, and Yuba as a result of the severe rainstorms, related flooding and slides, and any other related casualties, that occurred in December 2005, January 2006, March 2006, or April 2006.",
    "(28) Any loss sustained in the County of San Bernardino as a result of the wildfires that occurred in July 2006.",
    "(29) Any loss sustained in the Counties of Riverside and Ventura as a result of wildfires that occurred during the 2006 calendar year.",
    "(30) Any loss sustained in the Counties of El Dorado, Fresno, Imperial, Kern, Kings, Madera, Merced, Monterey, Riverside, San Bernardino, San Diego, San Luis Obispo, Santa Barbara, Santa Clara, Stanislaus, Tulare, Ventura, and Yuba that were the subject of the Governor’s proclamations of a state of emergency for the severe freezing conditions that occurred in January 2007.",
    "(31) Any loss sustained in the County of El Dorado as a result of wildfires that occurred in June 2007.",
    "(32) Any loss sustained in the Counties of Santa Barbara and Ventura as a result of the Zaca Fire that occurred during the 2007 calendar year.",
    "(33) Any loss sustained in the County of Inyo as a result of wildfires that commenced in July 2007.",
    "(34) Any loss sustained in the Counties of Los Angeles, Orange, Riverside, San Bernardino, San Diego, Santa Barbara, and Ventura as a result of wildfires that occurred during the 2007 calendar year that were the subject of the Governor’s disaster proclamations of September 15, 2007, and October 21, 2007.",
    "(35) Any loss sustained in the County of Riverside as a result of extremely strong and damaging winds that occurred in October 2007.",
    "(36) Any loss sustained in the Counties of Butte, Kern, Mariposa, Mendocino, Monterey, Plumas, Santa Clara, Santa Cruz, Shasta, and Trinity as a result of wildfires that occurred in May or June 2008 that were the subject of the Governor’s proclamations of a state of emergency.",
    "(37) Any loss sustained in the County of Santa Barbara as a result of wildfires that occurred in July 2008.",
    "(38) Any loss sustained in the County of Inyo as a result of the severe rainstorms, related flooding and landslides, and any other related casualties, that occurred in July 2008.",
    "(39) Any loss sustained in the County of Humboldt as a result of wildfires that commenced in May 2008.",
    "(40) Any loss sustained in the County of Santa Barbara as a result of wildfires that commenced in November 2008.",
    "(41) Any loss sustained in the Counties of Los Angeles and Ventura as a result of wildfires that commenced in October 2008 or November 2008 that were the subject of the Governor’s proclamations of a state of emergency.",
    "(42) Any loss sustained in the Counties of Orange, Riverside, and San Bernardino as a result of wildfires that commenced in November 2008.",
    "(43) Any loss sustained in the County of Santa Barbara as a result of wildfires that commenced in May 2009.",
    "(b) (1) In the case of any loss allowed under Section 165(c) of the Internal Revenue Code, relating to limitation of losses of individuals, any excess disaster loss shall be carried forward to each of the five taxable years following the taxable year for which the loss is claimed. However, if there is any excess disaster loss remaining after the five-year period, then the applicable percentage, as set forth in paragraph (1) of subdivision (b) of Section 17276, of that excess disaster loss shall be carried forward to each of the next 10 taxable years.",
    "(2) The entire amount of any excess disaster loss as defined in subdivision (c) shall be carried to the earliest of the taxable years to which, by reason of subdivision (b), the loss may be carried. The portion of the loss which shall be carried to each of the other taxable years shall be the excess, if any, of the amount of excess disaster loss over the sum of the adjusted taxable income for each of the prior taxable years to which that excess disaster loss is carried.",
    "(c) “Excess disaster loss” means a disaster loss computed pursuant to Section 165 of the Internal Revenue Code which exceeds the adjusted taxable income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the adjusted taxable income of the year preceding the loss.",
    "(d) The provisions of this section and Section 165(i) of the Internal Revenue Code shall be applicable to any of the losses listed in subdivision (a) sustained in any county or city in this state which was proclaimed by the Governor to be in a state of disaster.",
    "(e) Losses allowable under this section may not be taken into account in computing a net operating loss deduction under Section 172 of the Internal Revenue Code.",
    "(f) For purposes of this section, “adjusted taxable income” shall be defined by Section 1212(b)(2)(B) of the Internal Revenue Code.",
    "(g) For losses described in paragraphs (15) to (43), inclusive, of subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return (determined with regard to extension) for the taxable year in which the disaster occurred."]
  -- CA:24347.5@RTC24347.5.20092993
  | .tax24347z5 =>
    ["(a) An excess disaster loss, as defined in subdivision (c), shall be carried to other taxable years as provided in subdivision (b), with respect to losses resulting from any of the following disasters:",
    "(1) Forest fire or any other related casualty occurring in 1985 in California.",
    "(2) Storm, flooding, or any other related casualty occurring in 1986 in California.",
    "(3) Any loss sustained during 1987 as a result of a forest fire or any other related casualty.",
    "(4) Earthquake, aftershock, or any other related casualty occurring in October 1987 in California.",
    "(5) Earthquake, aftershock, or any other related casualty occurring in October 1989 in California.",
    "(6) Any loss sustained during 1990 as a result of fire or any other related casualty in California.",
    "(7) Any loss sustained as a result of the Oakland/Berkeley Fire of 1991, or any other related casualty.",
    "(8) Any loss sustained as a result of storm, flooding, or any other related casualty occurring in February 1992 in California.",
    "(9) Earthquake, aftershock, or any other related casualty occurring in April 1992 in the County of Humboldt.",
    "(10) Riots, arson, or any other related casualty occurring in April or May 1992 in California.",
    "(11) Any loss sustained as a result of the earthquakes or any other related casualty that occurred in the County of San Bernardino in June and July of 1992.",
    "(12) Any loss sustained as a result of the Fountain Fire that occurred in the County of Shasta, or as a result of either of the fires in the Counties of Calaveras and Trinity that occurred in August 1992, or any other related casualty.",
    "(13) Any loss sustained as a result of storm, flooding, or any other related casualty that occurred in the Counties of Alpine, Contra Costa, Fresno, Humboldt, Imperial, Lassen, Los Angeles, Madera, Mendocino, Modoc, Monterey, Napa, Orange, Plumas, Riverside, San Bernardino, San Diego, Santa Barbara, Sierra, Siskiyou, Sonoma, Tehama, Trinity, and Tulare, and the City of Fillmore in January 1993.",
    "(14) Any loss sustained as a result of a fire that occurred in the Counties of Los Angeles, Orange, Riverside, San Bernardino, San Diego, and Ventura, during October or November of 1993, or any other related casualty.",
    "(15) Any loss sustained as a result of the earthquake, aftershocks, or any other related casualty that occurred in the Counties of Los Angeles, Orange, and Ventura on or after January 17, 1994.",
    "(16) Any loss sustained as a result of a fire that occurred in the County of San Luis Obispo during August of 1994, or any other related casualty.",
    "(17) Any loss sustained as a result of the storms or flooding occurring in 1995, or any other related casualty, sustained in any county of this state subject to a disaster declaration with respect to the storms and flooding.",
    "(18) Any loss sustained as a result of the storms or flooding occurring in December 1996 or January 1997, or any related casualty, sustained in any county of this state subject to a disaster declaration with respect to the storms or flooding.",
    "(19) Any loss sustained as a result of the storms or flooding occurring in February 1998, or any related casualty, sustained in any county of this state subject to a disaster declaration with respect to the storms or flooding.",
    "(20) Any loss sustained as a result of a freeze occurring in the winter of 1998–99, or any related casualty, sustained in any county of this state subject to a disaster declaration with respect to the freeze.",
    "(21) Any loss sustained as a result of an earthquake occurring in September 2000, that was included in the Governor’s proclamation of a state of emergency for the County of Napa.",
    "(22) Any loss sustained as a result of the Middle River levee break in San Joaquin County occurring in June 2004.",
    "(23) Any losses sustained as a result of the fires that occurred in the Counties of Los Angeles, Riverside, San Bernardino, San Diego, and Ventura in October and November 2003, or as a result of floods, mudflows, and debris flows, directly related to fires.",
    "(24) Any losses sustained in the Counties of Santa Barbara and San Luis Obispo as a result of the San Simeon earthquake, aftershocks, and any other related casualties.",
    "(25) Any losses sustained as a result of the wildfires that occurred in Shasta County, commencing August 11, 2004, and any other related casualty.",
    "(26) Any loss sustained in the Counties of Kern, Los Angeles, Orange, Riverside, San Bernardino, San Diego, Santa Barbara, and Ventura as a result of the severe rainstorms, related flooding and slides, and any other related casualties, that occurred in December 2004, January 2005, February 2005, March 2005, or June 2005.",
    "(27) Any loss sustained in the Counties of Alameda, Alpine, Amador, Butte, Calaveras, Colusa, Contra Costa, Del Norte, El Dorado, Fresno, Humboldt, Kings, Lake, Lassen, Madera, Marin, Mariposa, Mendocino, Merced, Monterey, Napa, Nevada, Placer, Plumas, Sacramento, San Joaquin, San Luis Obispo, San Mateo, Santa Cruz, Shasta, Sierra, Siskiyou, Solano, Sonoma, Stanislaus, Sutter, Trinity, Tulare, Tuolumne, Yolo, and Yuba as a result of the severe rainstorms, related flooding and slides, and any other related casualties, that occurred in December 2005, January 2006, March 2006, or April 2006.",
    "(28) Any loss sustained in the County of San Bernardino as a result of the wildfires that occurred in July 2006.",
    "(29) Any loss sustained in the Counties of Riverside and Ventura as a result of wildfires that occurred during the 2006 calendar year.",
    "(30) Any loss sustained in the Counties of El Dorado, Fresno, Imperial, Kern, Kings, Madera, Merced, Monterey, Riverside, San Bernardino, San Diego, San Luis Obispo, Santa Barbara, Santa Clara, Stanislaus, Tulare, Ventura, and Yuba that were the subject of the Governor’s proclamations of a state of emergency for the severe freezing conditions that occurred in January 2007.",
    "(31) Any loss sustained in the County of El Dorado as a result of wildfires that occurred in June 2007.",
    "(32) Any loss sustained in the Counties of Santa Barbara and Ventura as a result of the Zaca Fire that occurred during the 2007 calendar year.",
    "(33) Any loss sustained in the County of Inyo as a result of wildfires that commenced in July 2007.",
    "(34) Any loss sustained in the Counties of Los Angeles, Orange, Riverside, San Bernardino, San Diego, Santa Barbara, and Ventura as a result of wildfires that occurred during the 2007 calendar year that were the subject of the Governor’s disaster proclamations of September 15, 2007, and October 21, 2007.",
    "(35) Any loss sustained in the County of Riverside as a result of extremely strong and damaging winds that occurred in October 2007.",
    "(36) Any loss sustained in the Counties of Butte, Kern, Mariposa, Mendocino, Monterey, Plumas, Santa Clara, Santa Cruz, Shasta, and Trinity as a result of wildfires that occurred in May or June 2008 that were the subject of the Governor’s proclamations of a state of emergency.",
    "(37) Any loss sustained in the County of Santa Barbara as a result of wildfires that occurred in July 2008.",
    "(38) Any loss sustained in the County of Inyo as a result of the severe rainstorms, related flooding and landslides, and any other related casualties, that occurred in July 2008.",
    "(39) Any loss sustained in the County of Humboldt as a result of wildfires that commenced in May 2008.",
    "(40) Any loss sustained in the County of Santa Barbara as a result of wildfires that commenced in November 2008.",
    "(41) Any loss sustained in the Counties of Los Angeles and Ventura as a result of wildfires that commenced in October 2008 or November 2008 that were the subject of the Governor’s proclamations of a state of emergency.",
    "(42) Any loss sustained in the Counties of Orange, Riverside, and San Bernardino as a result of wildfires that commenced in November 2008.",
    "(43) Any loss sustained in the County of Santa Barbara as a result of wildfires that commenced in May 2009.",
    "(b) (1) In the case of any loss allowed under Section 165 of the Internal Revenue Code, relating to losses, any excess disaster loss shall be carried forward to each of the five taxable years following the taxable year for which the loss is claimed. However, if there is any excess disaster loss remaining after the five-year period, then the applicable percentage, as set forth in paragraph (1) of subdivision (b) of Section 24416, of that excess disaster loss shall be carried forward to each of the next 10 taxable years.",
    "(2) The entire amount of any excess disaster loss as defined in subdivision (c) shall be carried to the earliest of the taxable years to which, by reason of subdivision (b), the loss may be carried. The portion of the loss which shall be carried to each of the other taxable years shall be the excess, if any, of the amount of excess disaster loss over the sum of the net income for each of the prior taxable years to which that excess disaster loss is carried.",
    "(c) “Excess disaster loss” means a disaster loss computed pursuant to Section 165 of the Internal Revenue Code, which exceeds the net income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the net income of the year preceding the loss.",
    "(d) The provisions of this section and Section 165(i) of the Internal Revenue Code shall be applicable to any of the losses listed in subdivision (a) sustained in any county or city in this state which was proclaimed by the Governor to be in a state of disaster.",
    "(e) Any corporation subject to the provisions of Section 25101 or 25101.15 that has disaster losses pursuant to this section, shall determine the excess disaster loss to be carried to other taxable years under the principles specified in Section 25108 relating to net operating losses.",
    "(f) Losses allowable under this section may not be taken into account in computing a net operating loss deduction under Section 172 of the Internal Revenue Code.",
    "(g) For losses described in paragraphs (15) to (43), inclusive, of subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return (determined with regard to extension) for the taxable year in which the disaster occurred."]
  -- CA:17207.2@RTC17207.2.20104495
  | .tax17207z2 =>
    ["(a) An excess disaster loss, as defined in subdivision (c), shall be carried to other taxable years as provided in subdivision (b), with respect to losses sustained in the County of Humboldt as a result of the earthquake that occurred in January 2010.",
    "(b) (1) In the case of any loss allowed under Section 165(c) of the Internal Revenue Code, relating to limitation of losses of individuals, any excess disaster loss shall be carried forward to each of the five taxable years following the taxable year for which the loss is claimed. However, if there is any excess disaster loss remaining after the five-year period, then the applicable percentage, as set forth in paragraph (1) of subdivision (b) of Section 17276, of that excess disaster loss shall be carried forward to each of the next 10 taxable years.",
    "(2) The entire amount of any excess disaster loss as defined in subdivision (c) shall be carried to the earliest of the taxable years to which, by reason of subdivision (b), the loss may be carried. The portion of the loss which shall be carried to each of the other taxable years shall be the excess, if any, of the amount of excess disaster loss over the sum of the adjusted taxable income for each of the prior taxable years to which that excess disaster loss is carried.",
    "(c) “Excess disaster loss” means a disaster loss computed pursuant to Section 165 of the Internal Revenue Code which exceeds the adjusted taxable income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the adjusted taxable income of the year preceding the loss.",
    "(d) The provisions of this section and Section 165(i) of the Internal Revenue Code shall be applicable to any of the losses listed in subdivision (a) sustained in any county or city in this state which was proclaimed by the Governor to be in a state of disaster.",
    "(e) Losses allowable under this section may not be taken into account in computing a net operating loss deduction under Section 172 of the Internal Revenue Code.",
    "(f) For purposes of this section, “adjusted taxable income” shall be defined by Section 1212(b)(2)(B) of the Internal Revenue Code.",
    "(g) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return (determined with regard to extension) for the taxable year in which the disaster occurred."]
  -- CA:24347.7@RTC24347.7.20104496
  | .tax24347z7 =>
    ["(a) An excess disaster loss, as defined in subdivision (c), shall be carried to other taxable years as provided in subdivision (b), with respect to losses sustained in the County of Humboldt as a result of the earthquake that occurred in January 2010.",
    "(b) (1) In the case of any loss allowed under Section 165 of the Internal Revenue Code, relating to losses, any excess disaster loss shall be carried forward to each of the five taxable years following the taxable year for which the loss is claimed. However, if there is any excess disaster loss remaining after the five-year period, then the applicable percentage, as set forth in paragraph (1) of subdivision (b) of Section 24416, of that excess disaster loss shall be carried forward to each of the next 10 taxable years.",
    "(2) The entire amount of any excess disaster loss as defined in subdivision (c) shall be carried to the earliest of the taxable years to which, by reason of subdivision (b), the loss may be carried. The portion of the loss which shall be carried to each of the other taxable years shall be the excess, if any, of the amount of excess disaster loss over the sum of the net income for each of the prior taxable years to which that excess disaster loss is carried.",
    "(c) “Excess disaster loss” means a disaster loss computed pursuant to Section 165 of the Internal Revenue Code, which exceeds the net income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the net income of the year preceding the loss.",
    "(d) The provisions of this section and Section 165(i) of the Internal Revenue Code shall be applicable to any of the losses listed in subdivision (a) sustained in any county or city in this state which was proclaimed by the Governor to be in a state of disaster.",
    "(e) Any corporation subject to the provisions of Section 25101 or 25101.15 that has disaster losses pursuant to this section, shall determine the excess disaster loss to be carried to other taxable years under the principles specified in Section 25108 relating to net operating losses.",
    "(f) Losses allowable under this section may not be taken into account in computing a net operating loss deduction under Section 172 of the Internal Revenue Code.",
    "(g) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return (determined with regard to extension) for the taxable year in which the disaster occurred."]
  -- CA:17207.3@RTC17207.3.20104616
  | .tax17207z3 =>
    ["(a) An excess disaster loss, as defined in subdivision (c), shall be carried to other taxable years as provided in subdivision (b), with respect to losses sustained in the County of Imperial as a result of the earthquake that occurred in April 2010.",
    "(b) (1) In the case of any loss allowed under Section 165(c) of the Internal Revenue Code, relating to limitation of losses of individuals, any excess disaster loss shall be carried forward to each of the five taxable years following the taxable year for which the loss is claimed. However, if there is any excess disaster loss remaining after the five-year period, then the applicable percentage, as set forth in paragraph (1) of subdivision (b) of Section 17276, of that excess disaster loss shall be carried forward to each of the next 10 taxable years.",
    "(2) The entire amount of any excess disaster loss as defined in subdivision (c) shall be carried to the earliest of the taxable years to which, by reason of subdivision (b), the loss may be carried. The portion of the loss which shall be carried to each of the other taxable years shall be the excess, if any, of the amount of excess disaster loss over the sum of the adjusted taxable income for each of the prior taxable years to which that excess disaster loss is carried.",
    "(c) “Excess disaster loss” means a disaster loss computed pursuant to Section 165 of the Internal Revenue Code which exceeds the adjusted taxable income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the adjusted taxable income of the year preceding the loss.",
    "(d) The provisions of this section and Section 165(i) of the Internal Revenue Code shall be applicable to any of the losses listed in subdivision (a) sustained in any county or city in this state which was proclaimed by the Governor to be in a state of disaster.",
    "(e) Losses allowable under this section may not be taken into account in computing a net operating loss deduction under Section 172 of the Internal Revenue Code.",
    "(f) For purposes of this section, “adjusted taxable income” shall be defined by Section 1212(b)(2)(B) of the Internal Revenue Code.",
    "(g) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return (determined with regard to extension) for the taxable year in which the disaster occurred."]
  -- CA:24347.8@RTC24347.8.20104617
  | .tax24347z8 =>
    ["(a) An excess disaster loss, as defined in subdivision (c), shall be carried to other taxable years as provided in subdivision (b), with respect to losses sustained in the County of Imperial as a result of the earthquake that occurred in April 2010.",
    "(b) (1) In the case of any loss allowed under Section 165 of the Internal Revenue Code, relating to losses, any excess disaster loss shall be carried forward to each of the five taxable years following the taxable year for which the loss is claimed. However, if there is any excess disaster loss remaining after the five-year period, then the applicable percentage, as set forth in paragraph (1) of subdivision (b) of Section 24416, of that excess disaster loss shall be carried forward to each of the next 10 taxable years.",
    "(2) The entire amount of any excess disaster loss as defined in subdivision (c) shall be carried to the earliest of the taxable years to which, by reason of subdivision (b), the loss may be carried. The portion of the loss which shall be carried to each of the other taxable years shall be the excess, if any, of the amount of excess disaster loss over the sum of the net income for each of the prior taxable years to which that excess disaster loss is carried.",
    "(c) “Excess disaster loss” means a disaster loss computed pursuant to Section 165 of the Internal Revenue Code, which exceeds the net income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the net income of the year preceding the loss.",
    "(d) The provisions of this section and Section 165(i) of the Internal Revenue Code shall be applicable to any of the losses listed in subdivision (a) sustained in any county or city in this state which was proclaimed by the Governor to be in a state of disaster.",
    "(e) Any corporation subject to the provisions of Section 25101 or 25101.15 that has disaster losses pursuant to this section, shall determine the excess disaster loss to be carried to other taxable years under the principles specified in Section 25108 relating to net operating losses.",
    "(f) Losses allowable under this section may not be taken into account in computing a net operating loss deduction under Section 172 of the Internal Revenue Code.",
    "(g) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return (determined with regard to extension) for the taxable year in which the disaster occurred."]
  -- CA:17207.6@RTC17207.6.20104475
  | .tax17207z6 =>
    ["(a) An excess disaster loss, as defined in subdivision (c), shall be carried to other taxable years as provided in subdivision (b), with respect to losses resulting from any of the following disasters:",
    "(1) Any loss sustained in the Counties of Los Angeles and Monterey as a result of wildfires that commenced in August 2009.",
    "(2) Any loss sustained in the County of Placer as a result of wildfires that commenced in August 2009.",
    "(3) Any loss sustained in the Counties of Calaveras, Imperial, Los Angeles, Orange, Riverside, San Bernardino, San Francisco, and Siskiyou as a result of winter storms that commenced in January 2010.",
    "(4) Any loss sustained in the County of Kern as a result of the wildfires that commenced in July 2010.",
    "(b) (1) In the case of any loss allowed under Section 165(c) of the Internal Revenue Code, relating to limitation of losses of individuals, any excess disaster loss shall be carried forward to each of the five taxable years following the taxable year for which the loss is claimed. However, if there is any excess disaster loss remaining after the five-year period, then the applicable percentage, as set forth in paragraph (1) of subdivision (b) of Section 17276, of that excess disaster loss shall be carried forward to each of the next 10 taxable years.",
    "(2) The entire amount of any excess disaster loss as defined in subdivision (c) shall be carried to the earliest of the taxable years to which, by reason of subdivision (b), the loss may be carried. The portion of the loss which shall be carried to each of the other taxable years shall be the excess, if any, of the amount of excess disaster loss over the sum of the adjusted taxable income for each of the prior taxable years to which that excess disaster loss is carried.",
    "(c) “Excess disaster loss” means a disaster loss computed pursuant to Section 165 of the Internal Revenue Code which exceeds the adjusted taxable income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the adjusted taxable income of the year preceding the loss.",
    "(d) The provisions of this section and Section 165(i) of the Internal Revenue Code shall be applicable to any of the losses listed in subdivision (a) sustained in any county or city in this state which was proclaimed by the Governor to be in a state of disaster.",
    "(e) Losses allowable under this section may not be taken into account in computing a net operating loss deduction under Section 172 of the Internal Revenue Code.",
    "(f) For purposes of this section, “adjusted taxable income” shall be defined by Section 1212(b)(2)(B) of the Internal Revenue Code.",
    "(g) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return (determined with regard to extension) for the taxable year in which the disaster occurred."]
  -- CA:24347.9@RTC24347.9.20104476
  | .tax24347z9 =>
    ["(a) An excess disaster loss, as defined in subdivision (c), shall be carried to other taxable years as provided in subdivision (b), with respect to losses resulting from any of the following disasters:",
    "(1) Any loss sustained in the Counties of Los Angeles and Monterey as a result of wildfires that commenced in August 2009.",
    "(2) Any loss sustained in the County of Placer as a result of wildfires that commenced in August 2009.",
    "(3) Any loss sustained in the Counties of Calaveras, Imperial, Los Angeles, Orange, Riverside, San Bernardino, San Francisco, and Siskiyou as a result of winter storms that commenced in January 2010.",
    "(4) Any loss sustained in the County of Kern as a result of the wildfires that commenced in July 2010.",
    "(b) (1) In the case of any loss allowed under Section 165 of the Internal Revenue Code, relating to losses, any excess disaster loss shall be carried forward to each of the five taxable years following the taxable year for which the loss is claimed. However, if there is any excess disaster loss remaining after the five-year period, then the applicable percentage, as set forth in paragraph (1) of subdivision (b) of Section 24416, of that excess disaster loss shall be carried forward to each of the next 10 taxable years.",
    "(2) The entire amount of any excess disaster loss as defined in subdivision (c) shall be carried to the earliest of the taxable years to which, by reason of subdivision (b), the loss may be carried. The portion of the loss which shall be carried to each of the other taxable years shall be the excess, if any, of the amount of excess disaster loss over the sum of the net income for each of the prior taxable years to which that excess disaster loss is carried.",
    "(c) “Excess disaster loss” means a disaster loss computed pursuant to Section 165 of the Internal Revenue Code, which exceeds the net income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the net income of the year preceding the loss.",
    "(d) The provisions of this section and Section 165(i) of the Internal Revenue Code shall be applicable to any of the losses listed in subdivision (a) sustained in any county or city in this state which was proclaimed by the Governor to be in a state of disaster.",
    "(e) Any corporation subject to the provisions of Section 25101 or 25101.15 that has disaster losses pursuant to this section, shall determine the excess disaster loss to be carried to other taxable years under the principles specified in Section 25108 relating to net operating losses.",
    "(f) Losses allowable under this section may not be taken into account in computing a net operating loss deduction under Section 172 of the Internal Revenue Code.",
    "(g) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return (determined with regard to extension) for the taxable year in which the disaster occurred."]
  -- CA:17207.7@RTC17207.7.2015303469
  | .tax17207z7 =>
    ["(a) An excess disaster loss, as defined in subdivision (c), shall be carried to other taxable years as provided in subdivision (b), with respect to losses sustained in the County of Mendocino as a result of the tsunami that occurred in March 2011.",
    "(b) (1) In the case of any loss allowed under Section 165(c) of the Internal Revenue Code, relating to limitation of losses of individuals, any excess disaster loss shall be carried forward to each of the five taxable years following the taxable year for which the loss is claimed. However, if there is any excess disaster loss remaining after the five-year period, then the applicable percentage, as set forth in paragraph (1) of subdivision (b) of Section 17276, of that excess disaster loss shall be carried forward to each of the next 10 taxable years.",
    "(2) The entire amount of any excess disaster loss as defined in subdivision (c) shall be carried to the earliest of the taxable years to which, by reason of subdivision (b), the loss may be carried. The portion of the loss which shall be carried to each of the other taxable years shall be the excess, if any, of the amount of excess disaster loss over the sum of the adjusted taxable income for each of the prior taxable years to which that excess disaster loss is carried.",
    "(c) “Excess disaster loss” means a disaster loss computed pursuant to Section 165 of the Internal Revenue Code which exceeds the adjusted taxable income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the adjusted taxable income of the year preceding the loss.",
    "(d) This section and Section 165(i) of the Internal Revenue Code apply to any of the losses listed in subdivision (a) sustained in any county or city in this state which was proclaimed by the Governor to be in a state of disaster.",
    "(e) Losses allowable under this section shall not be taken into account in computing a net operating loss deduction under Section 172 of the Internal Revenue Code.",
    "(f) For purposes of this section, “adjusted taxable income” shall be defined by Section 1212(b)(2)(B) of the Internal Revenue Code.",
    "(g) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return (determined with regard to extension) for the taxable year in which the disaster occurred."]
  -- CA:24347.6@RTC24347.6.2015303491
  | .tax24347z6 =>
    ["(a) An excess disaster loss, as defined in subdivision (c), shall be carried to other taxable years as provided in subdivision (b), with respect to losses sustained in the County of Mendocino as a result of the tsunami that occurred in March 2011.",
    "(b) (1) In the case of any loss allowed under Section 165 of the Internal Revenue Code, relating to losses, any excess disaster loss shall be carried forward to each of the five taxable years following the taxable year for which the loss is claimed. However, if there is any excess disaster loss remaining after the five-year period, then the applicable percentage, as set forth in paragraph (1) of subdivision (b) of Section 24416, of that excess disaster loss shall be carried forward to each of the next 10 taxable years.",
    "(2) The entire amount of any excess disaster loss as defined in subdivision (c) shall be carried to the earliest of the taxable years to which, by reason of subdivision (b), the loss may be carried. The portion of the loss which shall be carried to each of the other taxable years shall be the excess, if any, of the amount of excess disaster loss over the sum of the net income for each of the prior taxable years to which that excess disaster loss is carried.",
    "(c) “Excess disaster loss” means a disaster loss computed pursuant to Section 165 of the Internal Revenue Code, which exceeds the net income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the net income of the year preceding the loss.",
    "(d) This section and Section 165(i) of the Internal Revenue Code apply to any of the losses listed in subdivision (a) sustained in any county or city in this state which was proclaimed by the Governor to be in a state of disaster.",
    "(e) A corporation subject to Section 25101 or 25101.15 that has disaster losses pursuant to this section shall determine the excess disaster loss to be carried to other taxable years under the principles specified in Section 25108 relating to net operating losses.",
    "(f) Losses allowable under this section shall not be taken into account in computing a net operating loss deduction under Section 172 of the Internal Revenue Code.",
    "(g) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return (determined with regard to extension) for the taxable year in which the disaster occurred."]
  -- CA:17207.8@RTC17207.8.2015303470
  | .tax17207z8 =>
    ["(a) An excess disaster loss, as defined in subdivision (c), shall be carried to other taxable years as provided in subdivision (b), with respect to losses sustained in the County of San Mateo as a result of the explosion and fire that occurred in September 2010.",
    "(b) (1) In the case of any loss allowed under Section 165(c) of the Internal Revenue Code, relating to limitation of losses of individuals, any excess disaster loss shall be carried forward to each of the five taxable years following the taxable year for which the loss is claimed. However, if there is any excess disaster loss remaining after the five-year period, then the applicable percentage, as set forth in paragraph (1) of subdivision (b) of Section 17276, of that excess disaster loss shall be carried forward to each of the next 10 taxable years.",
    "(2) The entire amount of any excess disaster loss as defined in subdivision (c) shall be carried to the earliest of the taxable years to which, by reason of subdivision (b), the loss may be carried. The portion of the loss which shall be carried to each of the other taxable years shall be the excess, if any, of the amount of excess disaster loss over the sum of the adjusted taxable income for each of the prior taxable years to which that excess disaster loss is carried.",
    "(c) “Excess disaster loss” means a disaster loss computed pursuant to Section 165 of the Internal Revenue Code which exceeds the adjusted taxable income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the adjusted taxable income of the year preceding the loss.",
    "(d) This section and Section 165(i) of the Internal Revenue Code apply to any of the losses listed in subdivision (a) sustained in any county or city in this state which was proclaimed by the Governor to be in a state of disaster.",
    "(e) Losses allowable under this section shall not be taken into account in computing a net operating loss deduction under Section 172 of the Internal Revenue Code.",
    "(f) For purposes of this section, “adjusted taxable income” shall be defined by Section 1212(b)(2)(B) of the Internal Revenue Code.",
    "(g) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return (determined with regard to extension) for the taxable year in which the disaster occurred."]
  -- CA:24347.10@RTC24347.10.2015303492
  | .tax24347z10 =>
    ["(a) An excess disaster loss, as defined in subdivision (c), shall be carried to other taxable years as provided in subdivision (b), with respect to losses sustained in the County of San Mateo as a result of the explosion and fire that occurred in September 2010.",
    "(b) (1) In the case of any loss allowed under Section 165 of the Internal Revenue Code, relating to losses, any excess disaster loss shall be carried forward to each of the five taxable years following the taxable year for which the loss is claimed. However, if there is any excess disaster loss remaining after the five-year period, then the applicable percentage, as set forth in paragraph (1) of subdivision (b) of Section 24416, of that excess disaster loss shall be carried forward to each of the next 10 taxable years.",
    "(2) The entire amount of any excess disaster loss as defined in subdivision (c) shall be carried to the earliest of the taxable years to which, by reason of subdivision (b), the loss may be carried. The portion of the loss which shall be carried to each of the other taxable years shall be the excess, if any, of the amount of excess disaster loss over the sum of the net income for each of the prior taxable years to which that excess disaster loss is carried.",
    "(c) “Excess disaster loss” means a disaster loss computed pursuant to Section 165 of the Internal Revenue Code, which exceeds the net income of the year of loss or, if the election under Section 165(i) of the Internal Revenue Code is made, the net income of the year preceding the loss.",
    "(d) This section and Section 165(i) of the Internal Revenue Code apply to any of the losses listed in subdivision (a) sustained in any county or city in this state which was proclaimed by the Governor to be in a state of disaster.",
    "(e) A corporation subject to Section 25101 or 25101.15 that has disaster losses pursuant to this section shall determine the excess disaster loss to be carried to other taxable years under the principles specified in Section 25108 relating to net operating losses.",
    "(f) Losses allowable under this section shall not be taken into account in computing a net operating loss deduction under Section 172 of the Internal Revenue Code.",
    "(g) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return (determined with regard to extension) for the taxable year in which the disaster occurred."]
  -- CA:17207.11@RTC17207.11.20122031
  | .tax17207z11 =>
    ["(a) Section 165(i) of the Internal Revenue Code shall be applicable to any losses sustained in the County of Santa Cruz as a result of the severe storms that occurred in March 2011.",
    "(b) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return, determined with regard to extension, for the taxable year in which the disaster occurred.",
    "(c) Unless specifically provided otherwise, any law that suspends, defers, reduces, or otherwise diminishes the deduction of a net operating loss shall not apply to a net operating loss attributable to the loss described in subdivision (a)."]
  -- CA:24347.11@RTC24347.11.20122032
  | .tax24347z11 =>
    ["(a) Section 165(i) of the Internal Revenue Code shall be applicable to any losses sustained in the County of Santa Cruz as a result of the severe storms that occurred in March 2011.",
    "(b) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return, determined with regard to extension, for the taxable year in which the disaster occurred.",
    "(c) Unless specifically provided otherwise, any law that suspends, defers, reduces, or otherwise diminishes the deduction of a net operating loss shall not apply to a net operating loss attributable to the loss described in subdivision (a)."]
  -- CA:17207.12@RTC17207.12.20122841
  | .tax17207z12 =>
    ["(a) Section 165(i) of the Internal Revenue Code shall be applicable to any losses sustained in the Counties of Los Angeles and San Bernardino as a result of the severe winds that occurred in November 2011.",
    "(b) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return, determined with regard to extension, for the taxable year in which the disaster occurred.",
    "(c) Unless specifically provided otherwise, any law that suspends, defers, reduces, or otherwise diminishes the deduction of a net operating loss shall not apply to a net operating loss attributable to the loss described in subdivision (a)."]
  -- CA:24347.12@RTC24347.12.20122842
  | .tax24347z12 =>
    ["(a) Section 165(i) of the Internal Revenue Code shall be applicable to any losses sustained in the Counties of Los Angeles and San Bernardino as a result of the severe winds that occurred in November 2011.",
    "(b) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return, determined with regard to extension, for the taxable year in which the disaster occurred.",
    "(c) Unless specifically provided otherwise, any law that suspends, defers, reduces, or otherwise diminishes the deduction of a net operating loss shall not apply to a net operating loss attributable to the loss described in subdivision (a)."]
  -- CA:17207.13@RTC17207.13.20143521
  | .tax17207z13 =>
    ["(a) Section 165(i) of the Internal Revenue Code shall be applicable to any losses sustained in the County of San Diego as a result of the wildfires that occurred in May 2014.",
    "(b) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return, determined with regard to extension, for the taxable year in which the disaster occurred.",
    "(c) Unless specifically provided otherwise, any law that suspends, defers, reduces, or otherwise diminishes the deduction of a net operating loss shall not apply to a net operating loss attributable to the loss described in subdivision (a)."]
  -- CA:24347.13@RTC24347.13.20143522
  | .tax24347z13 =>
    ["(a) Section 165(i) of the Internal Revenue Code shall be applicable to any losses sustained in the County of San Diego as a result of the wildfires that occurred in May 2014.",
    "(b) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code may be made on a return or amended return filed on or before the due date of the return, determined with regard to extension, for the taxable year in which the disaster occurred.",
    "(c) Unless specifically provided otherwise, any law that suspends, defers, reduces, or otherwise diminishes the deduction of a net operating loss shall not apply to a net operating loss attributable to the loss described in subdivision (a)."]
  -- CA:17207.4@RTC17207.4.199876
  | .tax17207z4 =>
    ["(a) Section 165(i) of the Internal Revenue Code is modified to additionally provide that an appraisal for the purpose of obtaining a loan of federal funds or a loan guarantee from the federal government as a result of a presidentially declared disaster, as defined by Section 1033(h)(3) of the Internal Revenue Code, may be used to establish the amount of any loss described in Section 165(i)(1) or (2) of the Internal Revenue Code to the extent provided in regulations or other guidance of the Secretary of the Treasury under Section 165(i)(4) of the Internal Revenue Code, as added by Section 912 of Public Law 105-34.",
    "(b) This section shall apply on and after August 5, 1997."]
  -- CA:24347.4@RTC24347.4.1998732
  | .tax24347z4 =>
    ["(a) Section 165(i) of the Internal Revenue Code, relating to disaster losses, is modified to additionally provide that an appraisal for the purpose of obtaining a loan of federal funds or a loan guarantee from the federal government as a result of a presidentially declared disaster (as defined by Section 1033(h)(3) of the Internal Revenue Code) may be used to establish the amount of any loss described in Section 165(i)(1) or (2) of the Internal Revenue Code to the extent provided in regulations or other guidance of the Secretary of the Treasury under Section 165(i)(4) of the Internal Revenue Code (as added by Section 912 of Public Law 105-34).",
    "(b) This section shall apply on and after August 5, 1997."]
  -- CA:24347.14@RTC24347.14.20232852
  | .tax24347z14 =>
    ["(a) For taxable years beginning on or after January 1, 2014, and before January 1, 2029, Section 165(i) of the Internal Revenue Code, relating to disaster losses, shall be applicable to any loss sustained as a result of any disaster occurring in any city, county, or city and county in this state that is proclaimed by the Governor to be in a state of emergency.",
    "(b) (1) For losses described in subdivision (a), the election under Section 165(i) of the Internal Revenue Code, relating to disaster losses, may be made on a return or amended return filed on or before the due date of the return, determined with regard to any extension of time for filing the return, for the taxable year in which the disaster occurred.",
    "(2) Notwithstanding Section 18572, this subdivision shall apply to any loss described in subdivision (a).",
    "(c) Unless specifically provided otherwise, any law, other than Section 24416, that suspends, defers, reduces, or otherwise diminishes the deduction of a net operating loss shall not apply to a net operating loss attributable to the loss described in subdivision (a).",
    "(d) This section shall remain in effect only until December 1, 2029, and as of that date is repealed."]
  -- CA:17138.5@RTC17138.5.20227492
  | .tax17138z5 =>
    ["(a) Gross income does not include any qualified amount received by a qualified taxpayer.",
    "(b) For purposes of this section:",
    "(1) “Qualified amount” means any amount received in settlement by a qualified taxpayer from the Fire Victims Trust, established pursuant to the order of the United States Bankruptcy Court for the Northern District of California dated June 20, 2020, case number 19-30088, docket number 8053.",
    "(2) “Qualified taxpayer” means any of the following:",
    "(A) (i) Any taxpayer that owned real property located in the County of Amador or Calaveras during the 2015 Butte Fire who incurred and paid expenses and received amounts from a settlement arising out of or pursuant to the 2015 Butte Fire.",
    "(ii) Any taxpayer that resided within the County of Amador or Calaveras during the 2015 Butte Fire who incurred and paid expenses and received amounts from a settlement arising out of or pursuant to the 2015 Butte Fire.",
    "(B) (i) Any taxpayer that owned real property located in the County of Napa, Sonoma, Lake, Butte, Mendocino, or Solano during the 2017 North Bay Fires who incurred and paid expenses and received amounts from a settlement arising out of or pursuant to one or more of the 2017 North Bay Fires.",
    "(ii) Any taxpayer that resided within the County of Napa, Sonoma, Lake, Butte, Mendocino, or Solano during the 2017 North Bay Fires who incurred and paid expenses and received amounts from a settlement arising out of or pursuant to one or more of the 2017 North Bay Fires.",
    "(C) (i) Any taxpayer that owned real property located in the County of Butte during the 2018 Camp Fire who incurred and paid expenses and received amounts from a settlement arising out of or pursuant to the 2018 Camp Fire.",
    "(ii) Any taxpayer that resided within the County of Butte during the 2018 Camp Fire who incurred and paid expenses and received amounts from a settlement arising out of or pursuant to the 2018 Camp Fire.",
    "(c) The Fire Victims Trust, shall provide, upon request by the Franchise Tax Board, an annual list of names, addresses, payment dates, and qualified amounts paid to qualified taxpayers.",
    "(d) (1) This section shall apply to taxable years beginning before, on, or after the effective date of the act adding this section.",
    "(2) If the credit or refund of any overpayment of tax resulting from the application of this section to a period before the effective date of this section is prevented as of that date by the operation of any law or rule of law, including res judicata, that credit or refund may nevertheless be allowed or made if the claim therefor is filed before the close of the one-year period beginning on the effective date of the act adding this section.",
    "(e) This section shall remain in effect only until January 1, 2028, and as of that date is repealed."]
  -- CA:17138.6@RTC17138.6.20228412
  | .tax17138z6 =>
    ["(a) For taxable years beginning before January 1, 2027, gross income does not include any qualified amount received by a qualified taxpayer.",
    "(b) For purposes of this section:",
    "(1) “Qualified amount” means any amount received in settlement by a qualified taxpayer from Southern California Edison in settlement for claims relating to the 2017 Thomas Fire or the 2018 Woolsey Fire.",
    "(2) “Qualified taxpayer” means any of the following:",
    "(A) Any taxpayer that owned real property located in the County of Ventura or Santa Barbara during the 2017 Thomas Fire who paid and incurred expenses and received amounts from a settlement arising out of or pursuant to the 2017 Thomas Fire.",
    "(B) Any taxpayer that resided within the County of Ventura or Santa Barbara during the 2017 Thomas Fire who paid and incurred expenses and received amounts from a settlement arising out of or pursuant to the 2017 Thomas Fire.",
    "(C) Any taxpayer that had a place of business within the County of Ventura or Santa Barbara during the 2017 Thomas Fire who paid and incurred expenses and received amounts from a settlement arising out of or pursuant to the 2017 Thomas Fire.",
    "(D) Any taxpayer that owned real property located in the County of Ventura or Los Angeles during the 2018 Woolsey Fire who paid and incurred expenses and received amounts from a settlement arising out of or pursuant to the 2018 Woolsey Fire.",
    "(E) Any taxpayer that resided within the County of Ventura or Los Angeles during the 2018 Woolsey Fire who paid and incurred expenses and received amounts from a settlement arising out of or pursuant to the 2018 Woolsey Fire.",
    "(F) Any taxpayer that had a place of business within the County of Ventura or Los Angeles during the 2018 Woolsey Fire who paid and incurred expenses and received amounts from a settlement arising out of or pursuant to the 2018 Woolsey Fire.",
    "(3) “Settlement entity” means the entity making the settlement payment to a qualified taxpayer as described in paragraph (2).",
    "(c) The settlement entity shall provide, upon request by the Franchise Tax Board, documentation of the settlement payments in the form and manner requested by the Franchise Tax Board.",
    "(d) (1) This section shall apply to taxable years beginning before, on, or after the effective date of the act adding this section.",
    "(2) If the credit or refund of any overpayment of tax resulting from the application of this section to a period before the effective date of this section is prevented as of that date by the operation of any law or rule of law, including res judicata, that credit or refund may nevertheless be allowed or made if the claim therefor is filed before the close of the one-year period beginning on the effective date of the act adding this section.",
    "(e) This section shall remain in effect only until December 1, 2027, and as of that date is repealed."]
  -- CA:17138.7@RTC17138.7.20251121
  | .tax17138z7 =>
    ["(a) For taxable years beginning on or after January 1, 2021, and before January 1, 2030, gross income shall not include any qualified amount received by a qualified taxpayer in the taxable year.",
    "(b) For purposes of this section, the following definitions shall apply:",
    "(1) “Qualified amount” means any amount received from a settlement entity by a qualified taxpayer in connection with a qualified wildfire disaster in California.",
    "(2) “Qualified taxpayer” means any of the following:",
    "(A) Any taxpayer who owns real property located in an area damaged by a qualified wildfire disaster who paid or incurred expenses, and received qualified amounts from a settlement entity, arising out of or pursuant to the qualified wildfire disaster.",
    "(B) Any taxpayer who resides within an area damaged by a qualified wildfire disaster who paid or incurred expenses, and received qualified amounts from a settlement entity, arising out of or pursuant to the qualified wildfire disaster.",
    "(C) Any taxpayer who has a place of business within an area damaged by a qualified wildfire disaster who paid or incurred expenses, and received qualified amounts from a settlement entity, arising out of or pursuant to the qualified wildfire disaster.",
    "(3) “Qualified wildfire disaster” means any disaster arising from a wildfire for which either the Governor has declared a state of emergency or the President of the United States has declared an emergency or major disaster as defined under the Robert T. Stafford Disaster Relief and Emergency Assistance Act (42 U.S.C. Sec. 5121 et seq.).",
    "(4) “Settlement entity” means an entity making a settlement payment of a qualified amount to a qualified taxpayer.",
    "(c) The settlement entity shall provide, upon request by the Franchise Tax Board or qualified taxpayer, documentation of the settlement payments in the form and manner requested by the Franchise Tax Board or the qualified taxpayer.",
    "(d) The qualified taxpayer shall provide, upon request, all necessary information in the form and manner prescribed by the Franchise Tax Board.",
    "(e) This section shall remain in effect only until December 1, 2030, and as of that date is repealed."]
  -- CA:24309.1@RTC24309.1.20228413
  | .tax24309z1 =>
    ["(a) For taxable years beginning before January 1, 2027, gross income does not include any qualified amount received by a qualified taxpayer.",
    "(b) For purposes of this section:",
    "(1) “Qualified amount” means any amount received in settlement by a qualified taxpayer from Southern California Edison in settlement for claims relating to the 2017 Thomas Fire or the 2018 Woolsey Fire.",
    "(2) “Qualified taxpayer” means either of the following:",
    "(A) Any taxpayer that owned real property located in the County of Ventura or Santa Barbara during the 2017 Thomas Fire who paid and incurred expenses and received amounts from a settlement arising out of or pursuant to the 2017 Thomas Fire.",
    "(B) Any taxpayer that had a place of business within the County of Ventura or Santa Barbara during the 2017 Thomas Fire who paid and incurred expenses and received amounts from a settlement arising out of or pursuant to the 2017 Thomas Fire.",
    "(C) Any taxpayer that owned real property located in the County of Ventura or Los Angeles during the 2018 Woolsey Fire who paid and incurred expenses and received amounts from a settlement arising out of or pursuant to the 2018 Woolsey Fire.",
    "(D) Any taxpayer that had a place of business within the County of Ventura or Los Angeles during the 2018 Woolsey Fire who paid and incurred expenses and received amounts from a settlement arising out of or pursuant to the 2018 Woolsey Fire.",
    "(3) “Settlement entity” means the entity making the settlement payment to a qualified taxpayer as described in subparagraphs (A) and (B) of paragraph (2).",
    "(c) The settlement entity shall provide, upon request by the Franchise Tax Board, documentation of the settlement payments in the form and manner requested by the Franchise Tax Board.",
    "(d) (1) This section shall apply to taxable years beginning before, on, or after the effective date of the act adding this section.",
    "(2) If the credit or refund of any overpayment of tax resulting from the application of this section to a period before the effective date of this section is prevented as of that date by the operation of any law or rule of law, including res judicata, that credit or refund may nevertheless be allowed or made if the claim therefor is filed before the close of the one-year period beginning on the effective date of the act adding this section.",
    "(e) This section shall remain in effect only until December 1, 2027, and as of that date is repealed."]
  -- CA:24309.2@RTC24309.2.20251122
  | .tax24309z2 =>
    ["(a) For taxable years beginning on or after January 1, 2021, and before January 1, 2030, gross income shall not include any qualified amount received by a qualified taxpayer in the taxable year.",
    "(b) For purposes of this section the following definitions apply:",
    "(1) “Qualified amount” means any amount received from a settlement entity by a qualified taxpayer in connection with a qualified wildfire disaster in California.",
    "(2) “Qualified taxpayer” means any of the following:",
    "(A) Any taxpayer that owns real property located in an area damaged by a qualified wildfire disaster that paid or incurred expenses, and received qualified amounts from a settlement entity, arising out of or pursuant to the qualified wildfire disaster.",
    "(B) Any taxpayer that has a place of business within an area damaged by a qualified wildfire disaster that paid or incurred expenses, and received qualified amounts from a settlement entity, arising out of or pursuant to the qualified wildfire disaster.",
    "(3) “Qualified wildfire disaster” means any disaster arising from a wildfire for which either the Governor has declared a state of emergency or the President of the United States has declared an emergency or major disaster as defined under the Robert T. Stafford Disaster Relief and Emergency Assistance Act (42 U.S.C. Sec. 5121 et seq.).",
    "(4) “Settlement entity” means an entity making a settlement payment of a qualified amount to a qualified taxpayer.",
    "(c) The settlement entity shall provide, upon request by the Franchise Tax Board or qualified taxpayer, documentation of the settlement payments in the form and manner requested by the Franchise Tax Board or the qualified taxpayer.",
    "(d) The qualified taxpayer shall provide, upon request, all necessary information in the form and manner prescribed by the Franchise Tax Board.",
    "(e) This section shall remain in effect only until December 1, 2030, and as of that date is repealed."]
  -- CA:24309.3@RTC24309.3.20227493
  | .tax24309z3 =>
    ["(a) Gross income does not include any qualified amount received by a qualified taxpayer.",
    "(b) For purposes of this section:",
    "(1) “Qualified amount” means any amount received in settlement by a qualified taxpayer from the Fire Victims Trust, established pursuant to the order of the United States Bankruptcy Court for the Northern District of California dated June 20, 2020, case number 19-30088, docket number 8053.",
    "(2) “Qualified taxpayer” means any of the following:",
    "(A) Any taxpayer that owned real property located in the County of Amador or Calaveras during the 2015 Butte Fire who incurred and paid expenses and received amounts from a settlement arising out of or pursuant to the 2015 Butte Fire.",
    "(B) Any taxpayer that owned real property located in the County of Napa, Sonoma, Lake, Butte, Mendocino, or Solano during the 2017 North Bay Fires who incurred and paid expenses and received amounts from a settlement arising out of or pursuant to one or more of the 2017 North Bay Fires.",
    "(C) Any taxpayer that owned real property located in the County of Butte during the 2018 Camp Fire who incurred and paid expenses and received amounts from a settlement arising out of or pursuant to the 2018 Camp Fire.",
    "(c) The Fire Victims Trust, shall provide, upon request by the Franchise Tax Board, an annual list of names, addresses, payment dates, and qualified amounts paid to qualified taxpayers.",
    "(d) (1) This section shall apply to taxable years beginning before, on, or after the effective date of the act adding this section.",
    "(2) If the credit or refund of any overpayment of tax resulting from the application of this section to a period before the effective date of this section is prevented as of that date by the operation of any law or rule of law, including res judicata, that credit or refund may nevertheless be allowed or made if the claim therefor is filed before the close of the one-year period beginning on the effective date of the act adding this section.",
    "(e) This section shall remain in effect only until January 1, 2028, and as of that date is repealed."]
  -- CA:24309.6@RTC24309.6.20235513
  | .tax24309z6 =>
    ["(a) For taxable years beginning on or after January 1, 2020, and before January 1, 2028, gross income does not include any qualified amount received by a qualified taxpayer.",
    "(b) For purposes of this section:",
    "(1) “Qualified amount” means any amount received in settlement by a qualified taxpayer from a settlement entity in connection with the 2019 Kincade Fire.",
    "(2) “Qualified taxpayer” means either of the following:",
    "(A) Any taxpayer that owned real property located in the County of Sonoma during the 2019 Kincade Fire that paid or incurred expenses and received amounts from a settlement arising out of or pursuant to the 2019 Kincade Fire.",
    "(B) Any taxpayer that had a place of business within the County of Sonoma during the 2019 Kincade Fire that paid or incurred expenses and received amounts from a settlement arising out of or pursuant to the 2019 Kincade Fire.",
    "(3) “Settlement entity” means Pacific Gas and Electric Company or its subsidiary that is making the settlement payment to a qualified taxpayer.",
    "(c) The settlement entity shall provide, upon request by the Franchise Tax Board, documentation of the settlement payments in the form and manner requested by the Franchise Tax Board.",
    "(d) This section shall remain in effect only until December 1, 2028, and as of that date is repealed."]
  -- CA:24309.7@RTC24309.7.20235514
  | .tax24309z7 =>
    ["(a) For taxable years beginning on or after January 1, 2020, and before January 1, 2028, gross income does not include any qualified amount received by a qualified taxpayer.",
    "(b) For purposes of this section:",
    "(1) “Qualified amount” means any amount received in settlement by a qualified taxpayer from a settlement entity in connection with the 2020 Zogg Fire.",
    "(2) “Qualified taxpayer” means either of the following:",
    "(A) Any taxpayer that owned real property located in the County of Shasta or the County of Tehama during the 2020 Zogg Fire that paid or incurred expenses and received amounts from a settlement arising out of or pursuant to the 2020 Zogg Fire.",
    "(B) Any taxpayer that had a place of business within the County of Shasta or the County of Tehama during the 2020 Zogg Fire that paid or incurred expenses and received amounts from a settlement arising out of or pursuant to the 2020 Zogg Fire.",
    "(3) “Settlement entity” means Pacific Gas and Electric Company or its subsidiary that is making the settlement payment to a qualified taxpayer.",
    "(c) The settlement entity shall provide, upon request by the Franchise Tax Board, documentation of the settlement payments in the form and manner requested by the Franchise Tax Board.",
    "(d) This section shall remain in effect only until December 1, 2028, and as of that date is repealed."]
  -- CA:17138.4@RTC17138.4.20188872
  | .tax17138z4 =>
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
  | .tax24308z8 =>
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
  | .tax17157z5 =>
    ["(a) For taxable years beginning on or after January 1, 2024, and before January 1, 2029, gross income does not include any Chiquita Canyon elevated temperature landfill event payment amount received by a taxpayer.",
    "(b) For purposes of this section:",
    "(1) “Chiquita Canyon elevated temperature landfill event” means the elevated temperature landfill event, beginning on May 1, 2022, that occurred beneath the Chiquita Canyon Landfill in the County of Los Angeles, California.",
    "(2) “Chiquita Canyon elevated temperature landfill event payment” means any amount received by a taxpayer on or after March 1, 2024, as compensation for loss, damages, expenses, relocation, suffering, loss in real property value, closing costs with respect to real property, including realtor commissions, or inconvenience, including access to real property, resulting from the Chiquita Canyon elevated temperature landfill event, if the amount was provided by either of the following:",
    "(A) A federal, state, or local governmental agency.",
    "(B) Waste Connections, Inc., any subsidiary, insurer, or agent of Waste Connections, Inc., or any person related to Waste Connections, Inc.",
    "(c) The payor shall provide, upon request by the Franchise Tax Board, documentation of the Chiquita Canyon elevated temperature landfill event payment amount in the form and manner requested by the Franchise Tax Board.",
    "(d) This section shall remain operative only until December 1, 2029, and is repealed as of that date."]
  -- CA:24309.9@RTC24309.9.20251721
  | .tax24309z9 =>
    ["(a) For taxable years beginning on or after January 1, 2024, and before January 1, 2029, gross income does not include any Chiquita Canyon elevated temperature landfill event payment amount received by a taxpayer.",
    "(b) For purposes of this section:",
    "(1) “Chiquita Canyon elevated temperature landfill event” means the elevated temperature landfill event, beginning on May 1, 2022, that occurred beneath the Chiquita Canyon Landfill in the County of Los Angeles, California.",
    "(2) “Chiquita Canyon elevated temperature landfill event payment” means any amount received by a taxpayer on or after March 1, 2024, as compensation for loss, damages, expenses, relocation, suffering, loss in real property value, closing costs with respect to real property, including realtor commissions, or inconvenience, including access to real property, resulting from the Chiquita Canyon elevated temperature landfill event, if the amount was provided by either of the following:",
    "(A) A federal, state, or local governmental agency.",
    "(B) Waste Connections, Inc., any subsidiary, insurer, or agent of Waste Connections, Inc., or any person related to Waste Connections, Inc.",
    "(c) The payor shall provide, upon request by the Franchise Tax Board, documentation of the Chiquita Canyon elevated temperature landfill event payment amount in the form and manner requested by the Franchise Tax Board.",
    "(d) This section shall remain operative only until December 1, 2029, and is repealed as of that date."]
  -- CA:24308.10@RTC24308.10.20262612
  | .tax24308z10 =>
    ["(a) For taxable years beginning on or after January 1, 2024, and before January 1, 2031, gross income shall not include any amount received by a qualified taxpayer as a California qualified wildfire loss mitigation payment.",
    "(b) For purposes of this section, the following definitions apply:",
    "(1) “California qualified wildfire loss mitigation payment” means any grant, rebate, direct assistance, or other financial assistance for wildfire mitigation, home hardening, structure hardening, vegetation management, defensible space, fuel modification activities, or community wildfire resilience received through either of the following:",
    "(A) The California Wildfire Mitigation Financial Assistance Program under Article 16.5 (commencing with Section 8654.2) of Chapter 7 of Division 1 of Title 2 of the Government Code.",
    "(B) A wildfire mitigation grant program under Section 91510 of the Public Resources Code.",
    "(2) “Qualified taxpayer” means a taxpayer that owns the structure for which a California qualified wildfire loss mitigation payment was received.",
    "(3) “Wildfire loss mitigation” means an activity that reduces wildfire risks to a residential structure or its contents, or both.",
    "(c) This section shall remain in effect only until December 1, 2031, and as of that date is repealed."]
  -- CA:17158.2@RTC17158.2.2022311
  | .tax17158z2 =>
    ["(a) For taxable years beginning on or after January 1, 2020, gross income does not include any amount awarded as a restaurant revitalization grant pursuant to Section 9009c of Title 15 of the United States Code.",
    "(b) (1) Notwithstanding Section 17280, for taxable years beginning on or after January 1, 2020, paragraph (2) of Section 9673 of the American Rescue Plan Act of 2021 (Public Law 117-2) shall apply, except as provided.",
    "(2) Paragraph (2) of Section 9673 of the American Rescue Plan Act of 2021 (Public Law 117-2) is modified by substituting the phrase “provided by paragraph (1)” with “provided by this section.”",
    "(c) The Administrative Procedure Act (Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code) shall not apply to any standard, criterion, procedure, determination, rule, notice, guideline, or any other guidance established or issued by the Franchise Tax Board pursuant to this section.",
    "(d) This section shall be operative for taxable years beginning on or after January 1, 2020."]
  -- CA:24308.2@RTC24308.2.2022317
  | .tax24308z2 =>
    ["(a) For taxable years beginning on or after January 1, 2020, gross income does not include any amount awarded as a restaurant revitalization grant pursuant to Section 9009c of Title 15 of the United States Code.",
    "(b) (1) Notwithstanding Section 24425, for taxable years beginning on or after January 1, 2020, paragraph (2) of Section 9673 of the American Rescue Plan Act of 2021 (Public Law 117-2) shall apply, except as provided.",
    "(2) Paragraph (2) of Section 9673 of the American Rescue Plan Act of 2021 (Public Law 117-2) is modified by substituting the phrase “provided by paragraph (1)” with “provided by this section.”",
    "(c) The Administrative Procedure Act (Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code) shall not apply to any standard, criterion, procedure, determination, rule, notice, guideline, or any other guidance established or issued by the Franchise Tax Board pursuant to this section.",
    "(d) This section shall be operative for taxable years beginning on or after January 1, 2020."]
  -- CA:17158.3@RTC17158.3.2022312
  | .tax17158z3 =>
    ["(a) For taxable years beginning on or after January 1, 2019, gross income does not include any amount awarded as a shuttered venue operator grant pursuant to Section 9009a of Title 15 of the United States Code.",
    "(b) (1) Notwithstanding Section 17280, for taxable years beginning on or after January 1, 2019, subsection (d) of Section 278 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall apply, except as provided.",
    "(2) Subsection (d) of Section 278 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) is modified by substituting the phrase “For purposes of the Internal Revenue Code of 1986” with “For purposes of this part”.",
    "(3) Paragraphs (2) and (3) of subsection (d) of Section 278 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall not apply to an ineligible entity.",
    "(c) For purposes of this section:",
    "(1) “Ineligible entity” means a taxpayer that either:",
    "(A) Is a publicly-traded company.",
    "(B) Does not meet the reduction from the gross receipts requirements of Section 636(a)(37)(A)(iv)(bb) of Title 15 of the United States Code, as added by Section 311 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260).",
    "(2) “Publicly-traded company” means a publicly-traded entity as described in Section 342 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260).",
    "(d) This section shall be operative for taxable years beginning on or after January 1, 2019."]
  -- CA:24308.3@RTC24308.3.2022318
  | .tax24308z3 =>
    ["(a) For taxable years beginning on or after January 1, 2019, gross income does not include any amount awarded as a shuttered venue operator grant pursuant to Section 9009a of Title 15 of the United States Code.",
    "(b) (1) Notwithstanding Section 24425, for taxable years beginning on or after January 1, 2019, subsection (d) of Section 278 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall apply, except as provided.",
    "(2) Subsection (d) of Section 278 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) is modified by substituting the phrase “For purposes of the Internal Revenue Code of 1986” with “For purposes of this part”.",
    "(3) Paragraphs (2) and (3) of subsection (d) of Section 278 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall not apply to an ineligible entity.",
    "(c) For purposes of this section:",
    "(1) “Ineligible entity” means a taxpayer that either:",
    "(A) Is a publicly-traded company.",
    "(B) Does not meet the reduction from the gross receipts requirements of Section 636(a)(37)(A)(iv)(bb) of Title 15 of the United States Code, as added by Section 311 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260).",
    "(2) “Publicly-traded company” means a publicly-traded entity as described in Section 342 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260).",
    "(d) This section shall be operative for taxable years beginning on or after January 1, 2019."]
  -- CA:17131.8@RTC17131.8.202523117
  | .tax17131z8 =>
    ["(a) For taxable years beginning on or after January 1, 2019, gross income does not include any covered loan amount forgiven pursuant to Section 1106 of the Coronavirus Aid, Relief, and Economic Security Act (Public Law 116-136), pursuant to the Paycheck Protection Program and Health Care Enhancement Act (Public Law 116-139), pursuant to the Paycheck Protection Program Flexibility Act of 2020 (Public Law 116-142), pursuant to the Consolidated Appropriations Act, 2021 (Public Law 116-260), or pursuant to the PPP Extension Act of 2021 (Public Law 117-6).",
    "(b) For taxable years beginning on or after January 1, 2019, gross income does not include any advance grant amount issued pursuant to Section 1110(e) of the Coronavirus Aid, Relief, and Economic Security Act (Public Law 116-136), or pursuant to Section 331 of the Consolidated Appropriations Act, 2021 (Public Law 116-260).",
    "(c) (1) Notwithstanding Section 17280, for taxable years beginning on or after January 1, 2019, subsection (a) of Section 276 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall apply, except as provided.",
    "(2) Paragraph (1) of subsection (a) of Section 276 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) is modified by substituting the phrase “For purposes of the Internal Revenue Code of 1986” with “For purposes of this part.”",
    "(3) The provisions of paragraph (1) of subsection (a) of Section 276 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260), relating to paragraphs (2) and (3) of subsection (i) of Section 7A of the Small Business Act, shall not apply to an ineligible entity.",
    "(4) Paragraph (2) of subsection (a) of Section 276 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall not apply.",
    "(d) (1) Notwithstanding Section 17280, for taxable years beginning on or after January 1, 2019, subsection (b) of Section 276 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall apply, except as provided.",
    "(2) Subsection (b) of Section 276 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) is modified by substituting the phrase “For purposes of the Internal Revenue Code of 1986, in the case of any taxable year ending after the date of the enactment of this Act” with “For purposes of this part.”",
    "(3) Paragraphs (2) and (3) of subsection (b) of Section 276 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall not apply to an ineligible entity.",
    "(e) (1) Notwithstanding Section 17280, for taxable years beginning on or after January 1, 2019, subsection (a) of Section 278 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall apply, except as provided.",
    "(2) Subsection (a) of Section 278 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) is modified by substituting the phrase “For purposes of the Internal Revenue Code of 1986” with “For purposes of this part.”",
    "(3) Paragraphs (2) and (3) of subsection (a) of Section 278 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall not apply to an ineligible entity.",
    "(f) (1) Notwithstanding Section 17280, for taxable years beginning on or after January 1, 2019, subsection (b) of Section 278 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall apply, except as provided.",
    "(2) Subsection (b) of Section 278 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) is modified by substituting the phrase “For purposes of the Internal Revenue Code of 1986” with “For purposes of this part.”",
    "(g) Notwithstanding Section 17280, for taxable years beginning on or after January 1, 2019, Section 304(a) of Title III of Division N of the Consolidated Appropriations Act, 2021 (Public law 116-260) shall apply, except as provided.",
    "(h) For purposes of this section, all of the following definitions shall apply:",
    "(1) “Covered loan” has the same meaning as in Section 1106 of the Coronavirus Aid, Relief, and Economic Security Act (Public Law 116-136), or pursuant to the Consolidated Appropriations Act, 2021 (Public Law 116-260).",
    "(2) “Advance grant amount” means an emergency Economic Injury Disaster Loan grant pursuant to Section 1110(e) of the Coronavirus Aid, Relief, and Economic Security Act (Public Law 116-136), or a targeted Economic Injury Disaster Loan advance pursuant to Section 331 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260).",
    "(3) “Ineligible entity” means a taxpayer that either:",
    "(A) Is a publicly traded company.",
    "(B) Does not meet the reduction from the gross receipts requirements of Section 636(a)(37)(A)(iv)(bb) of Title 15 of the United States Code, as added by Section 311 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260).",
    "(4) “Publicly traded company” means a publicly traded entity as described in Section 342 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260).",
    "(i) The Administrative Procedure Act (Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code) shall not apply to any standard, criterion, procedure, determination, rule, notice, guideline, or any other guidance established or issued by the Franchise Tax Board pursuant to this section.",
    "(j) The amendments made by the act adding this subdivision shall be operative for taxable years beginning on or after January 1, 2019.",
    "(k) The amendments made to this section by Chapter 55 of the Statutes of 2022 shall be operative for taxable years beginning on or after January 1, 2019."]
  -- CA:24308.6@RTC24308.6.202523188
  | .tax24308z6 =>
    ["(a) For taxable years beginning on or after January 1, 2019, gross income does not include any covered loan amount forgiven pursuant to Section 1106 of the Coronavirus Aid, Relief, and Economic Security Act (Public Law 116-136), pursuant to the Paycheck Protection Program and Health Care Enhancement Act (Public Law 116-139), pursuant to the Paycheck Protection Program Flexibility Act of 2020 (Public Law 116-142), pursuant to the Consolidated Appropriations Act, 2021 (Public Law 116-260), or pursuant to the PPP Extension Act of 2021 (Public Law 117-6).",
    "(b) For taxable years beginning on or after January 1, 2019, gross income does not include any advance grant amount issued pursuant to Section 1110(e) of the Coronavirus Aid, Relief, and Economic Security Act (Public Law 116-136), or pursuant to Section 331 of the Consolidated Appropriations Act, 2021 (Public Law 116-260).",
    "(c) (1) Notwithstanding Section 24425, for taxable years beginning on or after January 1, 2019, subsection (a) of Section 276 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall apply, except as provided.",
    "(2) Paragraph (1) of subsection (a) of Section 276 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) is modified by substituting the phrase “For purposes of the Internal Revenue Code of 1986” with “For purposes of this part.”",
    "(3) The provisions of paragraph (1) of subsection (a) of Section 276 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260), relating to paragraphs (2) and (3) of subsection (i) of Section 7A of the Small Business Act, shall not apply to an ineligible entity.",
    "(4) Paragraph (2) of subsection (a) of Section 276 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall not apply.",
    "(d) (1) Notwithstanding Section 24425, for taxable years beginning on or after January 1, 2019, subsection (b) of Section 276 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall apply, except as provided.",
    "(2) Subsection (b) of Section 276 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) is modified by substituting the phrase “For purposes of the Internal Revenue Code of 1986, in the case of any taxable year ending after the date of the enactment of this Act” with “For purposes of this part.”",
    "(3) Paragraphs (2) and (3) of subsection (b) of Section 276 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall not apply to an ineligible entity.",
    "(e) (1) Notwithstanding Section 24425, for taxable years beginning on or after January 1, 2019, subsection (a) of Section 278 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall apply, except as provided.",
    "(2) Subsection (a) of Section 278 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) is modified by substituting the phrase “For purposes of the Internal Revenue Code of 1986” with “For purposes of this part.”",
    "(3) Paragraphs (2) and (3) of subsection (a) of Section 278 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall not apply to an ineligible entity.",
    "(f) (1) Notwithstanding Section 24425, for taxable years beginning on or after January 1, 2019, subsection (b) of Section 278 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall apply, except as provided.",
    "(2) Subsection (b) of Section 278 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) is modified by substituting the phrase “For purposes of the Internal Revenue Code of 1986” with “For purposes of this part.”",
    "(g) Notwithstanding Section 17280, for taxable years beginning on or after January 1, 2019, subsection (a) of Section 304 of Title III of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260) shall apply, except as provided.",
    "(h) For purposes of this section, all of the following definitions shall apply:",
    "(1) “Covered loan” has the same meaning as in Section 1106 of the Coronavirus Aid, Relief, and Economic Security Act (Public Law 116-136), or pursuant to the Consolidated Appropriations Act, 2021 (Public Law 116-260).",
    "(2) “Advance grant amount” means an emergency Economic Injury Disaster Loan grant pursuant to Section 1110(e) of the Coronavirus Aid, Relief, and Economic Security Act (Public Law 116-136), or a targeted Economic Injury Disaster Loan advance pursuant to Section 331 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260).",
    "(3) “Ineligible entity” means a taxpayer that either:",
    "(A) Is a publicly traded company.",
    "(B) Does not meet the reduction from the gross receipts requirements of Section 636(a)(37)(A)(iv)(bb) of Title 15 of the United States Code, as added by Section 311 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260).",
    "(4) “Publicly traded company” means a publicly traded entity as described in Section 342 of Division N of the Consolidated Appropriations Act, 2021 (Public Law 116-260).",
    "(i) The Administrative Procedure Act (Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code) shall not apply to any standard, criterion, procedure, determination, rule, notice, guideline, or any other guidance established or issued by the Franchise Tax Board pursuant to this section.",
    "(j) The amendments made by the act adding this subdivision shall be operative for taxable years beginning on or after January 1, 2019.",
    "(k) The amendments made to this section by Chapter 55 of the Statutes of 2022 shall be operative for taxable years beginning on or after January 1, 2019."]
  -- CA:17131.16@RTC17131.16.202239
  | .tax17131z16 =>
    ["(a) For taxable years beginning on or after January 1, 2021, and before January 1, 2026, gross income does not include a bill credit or credits received by a customer from a community water system or wastewater treatment provider pursuant to the Water and Wastewater System Payments Under the American Rescue Plan Act of 2021 (Chapter 4.7 (commencing with Section 116773) of Part 12 of Division 104 of the Health and Safety Code).",
    "(b) This section shall remain in effect only until December 1, 2026, and as of that date is repealed."]
  -- CA:24308.4@RTC24308.4.2022319
  | .tax24308z4 =>
    ["(a) For taxable years beginning on or after January 1, 2021, and before January 1, 2026, gross income does not include a bill credit or credits received by a customer from a community water system or wastewater treatment provider pursuant to the Water and Wastewater System Payments Under the American Rescue Plan Act of 2021 (Chapter 4.7 (commencing with Section 116773) of Part 12 of Division 104 of the Health and Safety Code).",
    "(b) This section shall remain in effect only until December 1, 2026, and as of that date is repealed."]
  -- CA:17131.17@RTC17131.17.2022310
  | .tax17131z17 =>
    ["(a) For taxable years beginning on or after January 1, 2021, and before January 1, 2026, gross income does not include a bill credit or credits received by a customer from a utility applicant under the California Arrearage Payment Program (CAPP), pursuant to the California Arrearage Payment Program Under the American Rescue Plan Act of 2021 (Article 12 (commencing with Section 16429.5) of Chapter 2 of Part 2 of Division 4 of Title 2 of the Government Code).",
    "(b) This section shall remain in effect only until December 1, 2026, and as of that date is repealed."]
  -- CA:24308.5@RTC24308.5.2022320
  | .tax24308z5y2022320 =>
    ["(a) For taxable years beginning on or after January 1, 2021, and before January 1, 2026, gross income does not include a bill credit or credits received by a customer from a utility applicant pursuant to the California Arrearage Payment Program Under the American Rescue Plan Act of 2021 (Article 12 (commencing with Section 16429.5) of Chapter 2 of Part 2 of Division 4 of Title 2 of the Government Code).",
    "(b) This section shall remain in effect only until December 1, 2026, and as of that date is repealed."]
  -- CA:17131.20@RTC17131.20.20226112
  | .tax17131z20 =>
    ["(a) For taxable years beginning on or after January 1, 2022, and before January 1, 2027, gross income does not include a bill credit or credits received by a customer from a utility applicant under the 2022 California Arrearage Payment Program, pursuant to Article 13 (commencing with Section 16429.8) of Chapter 2 of Part 2 of Division 4 of Title 2 of the Government Code.",
    "(b) This section shall remain in effect only until December 1, 2027, and as of that date is repealed."]
  -- CA:17138.2@RTC17138.2.20226741
  | .tax17138z2 =>
    ["(a) For taxable years beginning on or after January 1, 2022, and before January 1, 2027, gross income does not include any amount received as a rebate, voucher, or other financial incentive issued by a public water system, local government, or state agency for participation in a turf replacement water conservation program.",
    "(b) For the purposes of this section, “public water system” shall have the same meaning as in Section 116275 of the Health and Safety Code.",
    "(c) This section shall remain in effect only until December 1, 2027, and as of that date is repealed."]
  -- CA:24308.9@RTC24308.9.20226742
  | .tax24308z9 =>
    ["(a) For taxable years beginning on or after January 1, 2022, and before January 1, 2027, gross income does not include any amount received as a rebate, voucher, or other financial incentive issued by a public water system, local government, or state agency for participation in a turf replacement water conservation program.",
    "(b) For the purposes of this section, “public water system” shall have the same meaning as in Section 116275 of the Health and Safety Code.",
    "(c) This section shall remain in effect only until December 1, 2027, and as of that date is repealed."]
  -- CA:17158.1@RTC17158.1.202319622
  | .tax17158z1 =>
    ["(a) For taxable years beginning on or after January 1, 2020, and before January 1, 2025, gross income does not include grant allocations received by a taxpayer pursuant to the California Microbusiness COVID-19 Relief Program that is administered by the Office of Small Business Advocate pursuant to Article 9 (commencing with Section 12100.90) of Chapter 1.6 of Part 2 of Division 3 of Title 2 of the Government Code.",
    "(b) Section 41 shall not apply to the exclusion allowed by this section."]
  -- CA:24311@RTC24311.202319623
  | .tax24311 =>
    ["(a) For taxable years beginning on or after September 1, 2020, and before January 1, 2025, gross income does not include grant allocations received by a taxpayer pursuant to the California Microbusiness COVID-19 Relief Program that is administered by the Office of Small Business Advocate pursuant to Article 9 (commencing with Section 12100.90) of Chapter 1.6 of Part 2 of Division 3 of Title 2 of the Government Code.",
    "(b) Section 41 shall not apply to the exclusion allowed by this section."]
  -- CA:17158@RTC17158.20227364
  | .tax17158 =>
    ["(a) Gross income does not include any of the following grant allocations:",
    "(1) For taxable years beginning on or after January 1, 2020, and before January 1, 2030, grant allocations received by a taxpayer pursuant to the COVID-19 Relief Grant that is administered by the Office of Small Business Advocate, is funded by Executive Order No. E 20/21-182, and is described in a letter from the Department of Finance to the Joint Legislative Budget Committee, dated December 17, 2020, entitled, “Disaster Response-Emergency Operations Account Request—Increased Funding for the California Rebuilding Fund and Funding to Support a New COVID-19 Relief Grant for Small Businesses.”",
    "(2) For taxable years beginning on or after January 1, 2020, and before January 1, 2030, grant allocations received by a taxpayer pursuant to the California Small Business COVID-19 Relief Grant Program established by Section 12100.83 of the Government Code.",
    "(3) For taxable years beginning on or after September 1, 2020, and before January 1, 2030, grant allocations received by a taxpayer pursuant to the California Venues Grant Program established by Section 12100.83.5 of the Government Code.",
    "(4) For taxable years beginning on or after January 1, 2021, and before January 1, 2030, grant allocations received by a taxpayer pursuant to the California Small Business and Nonprofit COVID-19 Supplemental Paid Sick Leave Relief Grant Program established by Section 12100.975 of the Government Code.",
    "(b) Section 41 shall not apply to the exclusion allowed by this section.",
    "(c) Notwithstanding any other law, the Franchise Tax Board may include in audits the grants referenced in this section.",
    "(d) The Franchise Tax Board may adopt regulations that are necessary and appropriate to implement this section.",
    "(e) The Administrative Procedure Act (Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code) shall not apply to any regulation, standard, criterion, procedure, determination, rule, notice, guideline, or any other guidance established or issued by the Franchise Tax Board pursuant to this section.",
    "(f) This section shall remain in effect only until December 1, 2030, and as of that date is repealed."]
  -- CA:24312@RTC24312.20227366
  | .tax24312 =>
    ["(a) Gross income does not include any of the following grant allocations:",
    "(1) For taxable years beginning on or after January 1, 2020, and before January 1, 2030, grant allocations received by a taxpayer pursuant to the COVID-19 Relief Grant that is administered by the Office of Small Business Advocate, is funded by Executive Order No. E 20/21-182, and is described in a letter from the Department of Finance to the Joint Legislative Budget Committee, dated December 17, 2020, entitled, “Disaster Response-Emergency Operations Account Request—Increased Funding for the California Rebuilding Fund and Funding to Support a New COVID-19 Relief Grant for Small Businesses.”",
    "(2) For taxable years beginning on or after January 1, 2020, and before January 1, 2030, grant allocations received by a taxpayer pursuant to the California Small Business COVID-19 Relief Grant Program established by Section 12100.83 of the Government Code.",
    "(3) For taxable years beginning on or after September 1, 2020, and before January 1, 2030, grant allocations received by a taxpayer pursuant to the California Venues Grant Program established by Section 12100.83.5 of the Government Code.",
    "(4) For taxable years beginning on or after January 1, 2021, and before January 1, 2030, grant allocations received by a taxpayer pursuant to the California Small Business and Nonprofit COVID-19 Supplemental Paid Sick Leave Relief Grant Program established by Section 12100.975 of the Government Code.",
    "(b) Section 41 shall not apply to the exclusion allowed by this section.",
    "(c) Notwithstanding any other law, the Franchise Tax Board may include in audits the grants referenced in this section.",
    "(d) The Franchise Tax Board may adopt regulations that are necessary and appropriate to implement this section.",
    "(e) The Administrative Procedure Act (Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code) shall not apply to any regulation, standard, criterion, procedure, determination, rule, notice, guideline, or any other guidance established or issued by the Franchise Tax Board pursuant to this section.",
    "(f) This section shall remain in effect only until December 1, 2030, and as of that date is repealed."]
  -- CA:24310.5@RTC24310.5.20252153
  | .tax24310z5 =>
    ["(a) For taxable years beginning on or after January 1, 2026, and before January 1, 2031, gross income does not include any payment made pursuant to Section 6417 of the Internal Revenue Code, as added by Public Law 117-169, relating to elective payment of applicable credits. Sections 6417(c)(1)(C) and 6417(c)(1)(D) of the Internal Revenue Code, as added by Public Law 117-169, shall apply.",
    "(b) For taxable years beginning on or after January 1, 2026, and before January 1, 2031, gross income does not include any payment made pursuant to Section 6418 of the Internal Revenue Code, as added by Public Law 117-169, relating to transfer of certain credits.",
    "(1) Sections 6418(c)(1)(A) and 6418(c)(1)(B) of the Internal Revenue Code, as added by Public Law 117-169, shall apply.",
    "(2) No deduction shall be allowed for any amount paid in consideration of a transfer made as described in Section 6418 of the Internal Revenue Code, as added by Public Law 117-169.",
    "(c) For purposes of this section, “payment made pursuant to Section 6418 of the Internal Revenue Code” includes the value of a credit received by a transferee pursuant to Section 6418 of the Internal Revenue Code, as added by Public Law 117-169.",
    "(d) This section shall remain in effect only until December 1, 2031, and as of that date is repealed."]
  -- CA:17138.1@RTC17138.1.20028431
  | .tax17138z1 =>
    ["Gross income does not include any amount received as a rebate, voucher, or other financial incentive issued by the California Energy Commission, the Public Utility Commission, or a local publicly owned electric utility, as defined in subdivision (d) of Section 9604 of the Public Utilities Code, for any expenses paid or incurred by a taxpayer for the purchase or installation of any of the following devices:",
    "(a) A thermal system as defined in Section 25600 of the Public Resources Code.",
    "(b) A solar system as defined in Section 25600 of the Public Resources Code.",
    "(c) A wind energy system device that produces electricity.",
    "(d) A fuel cell generating system, as described in the California Energy Commission’s Emerging Renewable Resources Account Guidebook, that produces electricity."]
  -- CA:24308.1@RTC24308.1.20028432
  | .tax24308z1 =>
    ["Gross income does not include any amount received as a rebate, voucher, or other financial incentive issued by the California Energy Commission, the Public Utility Commission, or a local publicly owned electric utility, as defined in subdivision (d) of Section 9604 of the Public Utilities Code, for any expenses paid or incurred by a taxpayer for the purchase or installation of any of the following devices:",
    "(a) A thermal system as defined in Section 25600 of the Public Resources Code.",
    "(b) A solar system as defined in Section 25600 of the Public Resources Code.",
    "(c) A wind energy system device that produces electricity.",
    "(d) A fuel cell generating system, as described in the California Energy Commission’s Emerging Renewable Resources Account Guidebook, that produces electricity."]
  -- CA:17138.3@RTC17138.3.201532310
  | .tax17138z3 =>
    ["(a) For each taxable year beginning on or after July 1, 2015, gross income does not include an amount received as a loan forgiveness, grant, credit, rebate, voucher, or other financial incentive issued by the California Residential Mitigation Program or the California Earthquake Authority to assist a residential property owner or occupant with expenses paid, or obligations incurred, for earthquake loss mitigation.",
    "(b) For the purposes of this section, “earthquake loss mitigation” means an activity that reduces seismic risks to a residential structure or its contents, or both. For purposes of structural seismic risk mitigation, a residential structure is either of the following:",
    "(1) A structure described in subdivision (a) of Section 10087 of the Insurance Code.",
    "(2) A residential building of not fewer than 2, but not more than 10, dwelling units."]
  -- CA:24308.7@RTC24308.7.201532311
  | .tax24308z7 =>
    ["(a) For each taxable year beginning on or after July 1, 2015, gross income does not include an amount received as a loan forgiveness, grant, credit, rebate, voucher, or other financial incentive issued by the California Residential Mitigation Program or the California Earthquake Authority to assist a residential property owner or occupant with expenses paid, or obligations incurred, for earthquake loss mitigation.",
    "(b) For the purposes of this section, “earthquake loss mitigation” means an activity that reduces seismic risks to a residential structure or its contents, or both. For purposes of structural seismic risk mitigation, a residential structure is either of the following:",
    "(1) A structure described in subdivision (a) of Section 10087 of the Insurance Code.",
    "(2) A residential building of not fewer than 2, but not more than 10, dwelling units."]
  -- CA:17135.5@RTC17135.5.1994221
  | .tax17135z5 =>
    ["(a) Gross income does not include cost-share payments received by forest landowners from the Department of Forestry and Fire Protection pursuant to the California Forest Improvement Act of 1978 (Part 2.5 (commencing with Section 4790) of Division 1 of the Public Resources Code) or from the United States Department of Agriculture, Forest Service, under the Forest Stewardship Program and the Stewardship Incentives Program, pursuant to the Cooperative Forestry Assistance Act, as amended (Public Law 101-624).",
    "(b) The amount of any cost-share payment excluded pursuant to subdivision (a) shall not be considered with regard to either of the following:",
    "(1) Determining the basis of property acquired or improved.",
    "(2) Computing any allowable deduction to which the taxpayer may otherwise be entitled."]
  -- CA:24308.5@RTC24308.5.1994223
  | .tax24308z5y1994223 =>
    ["(a) Gross income does not include cost-share payments received by forest landowners from the Department of Forestry and Fire Protection pursuant to the California Forest Improvement Act of 1978 (Part 2.5 (commencing with Section 4790) of Division 1 of the Public Resources Code) or from the United States Department of Agriculture, Forest Service, under the Forest Stewardship Program and the Stewardship Incentives Program, pursuant to the Cooperative Forestry Assistance Act, as amended (Public Law 101-624).",
    "(b) The amount of any cost-share payment excluded pursuant to subdivision (a) shall not be considered with regard to either of the following:",
    "(1) Determining the basis of property acquired or improved.",
    "(2) Computing any allowable deduction to which the taxpayer may otherwise be entitled."]
  -- CA:17136@RTC17136.1985146114
  | .tax17136 =>
    ["Section 1078 of Public Law 98-369 (Tax Reform Act of 1984), relating to exclusions from gross income of payments from the United States Forest Service as a result of restricting motorized traffic in the Boundary Waters Canoe Area, shall apply, with the following exceptions:",
    "(a) Section 1078(f)(2) of that act shall not be applicable.",
    "(b) This section shall be effective only for payments made in taxable years beginning on or after January 1, 1985."]
  -- CA:24308@RTC24308.2000862119
  | .tax24308 =>
    ["Section 1078 of Public Law 98-369 (Tax Reform Act of 1984), relating to exclusions from gross income of payments from the United States Forest Service as a result of restricting motorized traffic in the Boundary Waters Canoe Area, shall apply, with the following exceptions:",
    "(a) Section 1078(f)(2) of that act shall not be applicable.",
    "(b) This section shall be effective only for payments made in taxable years beginning on or after January 1, 1985."]
  -- CA:24326@RTC24326.199761179
  | .tax24326 =>
    ["(a) Section 136 of the Internal Revenue Code, relating to energy conservation subsidies provided by public utilities, shall apply, except as otherwise provided.",
    "(b) Section 136 of the Internal Revenue Code, relating to energy conservation subsidies provided by public utilities, shall apply to amounts received on or after January 1, 1997."]
  -- CA:17133.5@RTC17133.5.19863171
  | .tax17133z5 =>
    ["The following phrase (or its substantial equivalent) in other codes or statutes does not exempt the gain or loss from the sale or transfer of bonds from the provisions of this part:",
    "“The issuance, transfer and interest income earned on any bonds issued by an agency (state or local) under this article (chapter, section, etc.) is exempt from taxation of every kind by any state or local entity.”"]
  -- CA:24314@RTC24314.19863172
  | .tax24314 =>
    ["The following phrase (or its substantial equivalent) in other codes or statutes does not exempt the gain or loss from the sale or transfer of bonds from the provisions of this part:",
    "“The issuance, transfer and interest income earned on any bonds issued by an agency (state or local) under this article (chapter, section, etc.) is exempt from taxation of every kind by any state or local entity.”"]
  -- CA:24310@RTC24310.199111758
  | .tax24310 =>
    ["(a) Section 111 of the Internal Revenue Code, relating to recovery of tax benefit items, shall apply, except as otherwise provided.",
    "(b) Sections 111(b) and 111(c) of the Internal Revenue Code, relating to credits and treatment of credit carryovers, shall be applicable with respect to credits allowable under this part."]
  -- CA:24251@RTC24251.1955938
  | .tax24251 =>
    ["The tax on any taxpayer for a period beginning in one calendar year (called “first calendar year”) and ending in the following calendar year (called “second calendar year”) where the law applicable to the computation of taxes for calendar year taxpayers for the second calendar year is different from the law applicable to computation of taxes for calendar year taxpayers for the first calendar year, shall, except as otherwise provided, be the sum of:",
    "(a) The same proportion of a tax for the entire period, determined under the law and rates applicable to the first calendar year which the portion of the period falling within the first year is of the entire period; and",
    "(b) The same proportion of a tax for the entire period, determined under the law and rates applicable to the second calendar year which the portion of the period falling within the second calendar year is of the entire period.",
    "Any tax that has been paid under the law applicable to the first calendar year if in excess of the tax imposed by this section shall be refunded or credited to the taxpayer as provided in Chapter 22. Any tax in addition to that paid under the law applicable to the first calendar year made necessary by this article shall be immediately due and payable upon notice and demand from the Franchise Tax Board."]
  -- CA:24271@RTC24271.199387741
  | .tax24271 =>
    ["(a) Section 61 of the Internal Revenue Code, relating to gross income defined, shall apply, except as otherwise provided.",
    "(b) A distributive share of partnership gross income shall be determined in accordance with Part 10 (commencing with Section 17001).",
    "(c) Income from an interest in an estate or trust shall be determined in accordance with Part 10 (commencing with Section 17001)."]
  -- CA:24272.5@RTC24272.5.199761177
  | .tax24272z5 =>
    ["(a) Section 7518 of the Internal Revenue Code, relating to tax incentives relating to merchant marine capital construction funds, shall apply, except as otherwise provided.",
    "(b) Section 7518(d)(2)(C) of the Internal Revenue Code is modified as follows:",
    "(1) By substituting “70 percent” in lieu of the reference to “the percentage applicable under Section 243(a)(1).”",
    "(2) To refer to Section 24402 in lieu of Section 243 of the Internal Revenue Code.",
    "(c) Section 7518(d)(2)(D) of the Internal Revenue Code is modified to refer to “interest income exempt from taxation” under this part in lieu of “interest income exempt from taxation under Section 103.”",
    "(d) Section 7518(g)(3) of the Internal Revenue Code is modified as follows:",
    "(1) To refer to Article 6 (commencing with Section 19101) of Chapter 4 of Part 10.2 in lieu of Section 6601 of the Internal Revenue Code.",
    "(2) To refer to Article 7 (commencing with Section 19131) of Chapter 4 of Part 10.2 in lieu of Section 6651 of the Internal Revenue Code.",
    "(e) Section 7518(g)(6) of the Internal Revenue Code is modified as follows:",
    "(1) By substituting a reference to “this part” in lieu of “Chapter 1” in each place in which it appears.",
    "(2) To refer to Section 23151 in lieu of Section 11 of the Internal Revenue Code.",
    "(3) The last sentence in Section 7518(g)(6)(A) of the Internal Revenue Code shall not apply."]
  -- CA:17088.3@RTC17088.3.199761112
  | .tax17088z3 =>
    ["(a) Section 7518 of the Internal Revenue Code, relating to tax incentives relating to merchant marine capital construction funds, shall apply, except as otherwise provided.",
    "(b) Section 7518(d)(2)(C) of the Internal Revenue Code is modified as follows:",
    "(1) By substituting “70 percent” in lieu of the reference to “the percentage applicable under Section 243(a)(1).”",
    "(2) To refer to Section 24402 in lieu of Section 243 of the Internal Revenue Code.",
    "(c) Section 7518(d)(2)(D) of the Internal Revenue Code is modified to refer to “interest income exempt from taxation under this part” in lieu of “interest income exempt from taxation under Section 103.”",
    "(d) Section 7518(g)(3) of the Internal Revenue Code is modified as follows:",
    "(1) To refer to Article 6 (commencing with Section 19101) of Chapter 4 of Part 10.2 in lieu of Section 6601 of the Internal Revenue Code.",
    "(2) To refer to Article 7 (commencing with Section 19131) of Chapter 4 of Part 10.2 in lieu of Section 6651 of the Internal Revenue Code.",
    "(e) Section 7518(g)(6) of the Internal Revenue Code is modified as follows:",
    "(1) By substituting a reference to “this part” in lieu of “Chapter 1” in each place in which it appears.",
    "(2) To refer to Section 17041 in lieu of Section 1 of the Internal Revenue Code.",
    "(3) The last sentence in Section 7518(g)(6)(A) of the Internal Revenue Code shall not apply."]
  -- CA:24273@RTC24273.2000862113
  | .tax24273 =>
    ["(a) Amounts received as loans from the Commodity Credit Corporation shall, at the election of the taxpayer, be considered as income and shall be included in gross income for the taxable year in which received.",
    "(b) If a taxpayer exercises the election provided for in subsection (a) for any taxable year, then the method of computing income so adopted shall be adhered to with respect to all subsequent taxable years unless with the approval of the Franchise Tax Board a change to a different method is authorized."]
  -- CA:24273.5@RTC24273.5.2000862114
  | .tax24273z5 =>
    ["(a) Noncash patronage allocations from farmers’ cooperative and mutual associations (whether paid in capital stock, revolving fund certificates, retain certificates, certificates of indebtedness, letters of advice or in some other manner that discloses the dollar amount of such noncash patronage allocations) may, at the election of the taxpayer, be considered as income and included in gross income for the taxable year in which received.",
    "(b) If a taxpayer exercises the election provided for in subdivision (a), the amount included in gross income shall be the face amount of such allocations.",
    "(c) If a taxpayer elects to exclude noncash patronage allocations from gross income for the taxable year in which received, such allocations shall be included in gross income in the year that they are redeemed or realized upon.",
    "(d) If a taxpayer exercises the election provided for in subdivision (c), the face amount of such noncash patronage allocations shall be disclosed in the return made for the taxable year in which such noncash patronage allocations were received.",
    "(e) If a taxpayer exercises the election provided for in subdivision (a) or (c) for any taxable year, then the method of computing income so adopted shall be adhered to with respect to all subsequent taxable years unless with the approval of the Franchise Tax Board a change to a different method is authorized.",
    "(f) If a taxpayer has made the election provided for in subdivision (c), then (1) the statutory period for the assessment of a deficiency for any taxable year in which the amount of any noncash patronage allocations are realized shall not expire prior to the expiration of four years from the date the Franchise Tax Board is notified by the taxpayer (in any manner as the Franchise Tax Board may by regulation prescribe) of the realization of gain on such allocations; and (2) that deficiency may be assessed prior to the expiration of the four-year period, notwithstanding the provisions of Section 19057 or the provisions of any other law or rule of law which would otherwise prevent such assessment."]
  -- CA:17086@RTC17086.1993316
  | .tax17086 =>
    ["(a) Noncash patronage allocations from farmers’ cooperative and mutual associations (whether paid in capital stock, revolving fund certificates, retain certificates, certificates of indebtedness, letters of advice or in some other manner that discloses the dollar amount of those noncash patronage allocations) may, at the election of the taxpayer, be considered as income and included in gross income for the taxable year in which received.",
    "(b) If a taxpayer exercises the election provided for in subdivision (a), the amount included in gross income shall be the face amount of those allocations.",
    "(c) If a taxpayer elects to exclude noncash patronage allocations from gross income for the taxable year in which received, those allocations shall be included in gross income in the year that they are redeemed or realized upon.",
    "(d) If a taxpayer exercises the election provided for in subdivision (c), the face amount of those noncash patronage allocations shall be disclosed in the return made for the taxable year in which those noncash patronage allocations were received.",
    "(e) If a taxpayer exercises the election provided for in subdivision (a) or (c) for any taxable year, then the method of computing income so adopted shall be adhered to with respect to all subsequent taxable years unless with the approval of the Franchise Tax Board a change to a different method is authorized.",
    "(f) If a taxpayer has made the election provided for in subdivision (c), then (1) the statutory period for the assessment of a deficiency for any taxable year in which the amount of any noncash patronage allocations are realized shall not expire prior to the expiration of four years from the date the Franchise Tax Board is notified by the taxpayer (in the manner as the Franchise Tax Board may by regulation prescribe) of the realization of gain on those allocations; and (2) that deficiency may be assessed prior to the expiration of that four-year period, notwithstanding the provisions of Section 19057 or the provisions of any other law or rule of law which would otherwise prevent that assessment."]
  -- CA:24305@RTC24305.20101465
  | .tax24305 =>
    ["(a) Except as provided in subdivisions (b) and (c), amounts received under life insurance policies and contracts paid by reason of the death of the insured but if such amounts are held by the insurer under an agreement to pay interest thereon, the interest payments shall be included in gross income.",
    "(b) Proceeds of flexible premium contracts payable by reason of death shall be excluded from gross income only in accordance with the provisions of Section 101(f) of the Internal Revenue Code.",
    "(c) (1) In the case of an employer-owned life insurance contract, any amount received by reason of death of an insured shall be excluded from gross income only in accordance with the provisions of Section 101(j) of the Internal Revenue Code.",
    "(2) Section 101(j) of the Internal Revenue Code, relating to treatment of certain employer-owned life insurance contracts, shall apply in accordance with the provisions of Section 863(d) of the Pension Protection Act of 2006 (Public Law 109-280), relating to effective dates, except that the phrase “January 1, 2010,” shall be substituted for “the date of the enactment of this Act” contained therein."]
  -- CA:24307@RTC24307.201535930
  | .tax24307 =>
    ["(a) Section 108 of the Internal Revenue Code, relating to income from discharge of indebtedness, shall apply, except as otherwise provided.",
    "(b) Section 108(b)(2)(B) of the Internal Revenue Code, relating to general business credit, is modified by substituting “this part” in lieu of “Section 38 (relating to general business credit).”",
    "(c) Section 108(b)(2)(G) of the Internal Revenue Code, relating to foreign tax credit carryovers, shall not apply.",
    "(d) Section 108(b)(3)(B) of the Internal Revenue Code, relating to credit carryover reduction, is modified by substituting “11.1 cents” in lieu of “331/3 cents” in each place in which it appears. In the case where more than one credit is allowable under this part, the credits shall be reduced on a pro rata basis.",
    "(e) Section 108(g)(3)(B) of the Internal Revenue Code, relating to adjusted tax attributes, is modified by substituting “$9” in lieu of “$3.”",
    "(f) (1) The amendments to Section 108 of the Internal Revenue Code made by Section 13150 of the Revenue Reconciliation Act of 1993 (Public Law 103-66), relating to exclusion from gross income for income from discharge of qualified real property business indebtedness, shall apply to discharges occurring on or after January 1, 1996, in taxable years beginning on or after January 1, 1996.",
    "(2) If a taxpayer makes an election for federal income tax purposes under Section 108(c) of the Internal Revenue Code, relating to treatment of discharge of qualified real property business indebtedness, a separate election shall not be allowed under paragraph (3) of subdivision (e) of Section 23051.5 and the federal election shall be binding for purposes of this part.",
    "(3) If a taxpayer has not made an election for federal income tax purposes under Section 108(c) of the Internal Revenue Code, relating to treatment of discharge of qualified real property business indebtedness, then the taxpayer shall not be allowed to make that election for purposes of this part.",
    "(g) The amendments to Section 108 of the Internal Revenue Code made by Section 13226 of the Revenue Reconciliation Act of 1993 (Public Law 103-66), relating to modifications of discharge of indebtedness provisions, shall apply to discharges occurring on or after January 1, 1996, in taxable years beginning on or after January 1, 1996.",
    "(h) The amendments made to Section 108(d)(7)(A) of the Internal Revenue Code, relating to certain provisions to be applied at the corporate level by Section 402 of the Job Creation and Worker Assistance Act of 2002 (Public Law 107-147), shall apply to discharges of indebtedness after December 31, 2001, in taxable years ending after that date. This subdivision shall not apply to any discharge of indebtedness made before March 1, 2002, pursuant to a plan of reorganization filed with a bankruptcy court on or before October 11, 2001.",
    "(i) Section 108(i) of the Internal Revenue Code, relating to deferral and ratable inclusion of income arising from business indebtedness discharged by the reacquisition of a debt instrument, shall not apply."]
  -- CA:24309.5@RTC24309.5.199832278
  | .tax24309z5 =>
    ["Section 110 of the Internal Revenue Code, relating to qualified lessee construction allowances for short-term leases, shall apply, except as otherwise provided.",
    "(a) Section 110(b) of the Internal Revenue Code is modified by substituting the phrase “(including for purposes of paragraph (2) of subdivision (e) of Section 24349)” for the phrase “(including for purposes of Section 168(i)(8)(B).”",
    "(b) Section 110(c)(2) of the Internal Revenue Code is modified by substituting the phrase “(as determined under the rules of paragraph (3) of subdivision (e) of Section 24349)” for the phrase “(as determined under the rules of Section 168(i)(3)).”"]
  -- CA:24320@RTC24320.19691191
  | .tax24320 =>
    ["Income derived from the operation of aircraft or a ship or ships by a corporation organized under the laws of a foreign country shall not be included in gross income, and shall be exempt from the taxes imposed by this part if:",
    "(a) The aircraft are registered or the ships are documented under the laws of the foreign country;",
    "(b) The income of the corporation is exempt from national income taxes by reason of a treaty or agreement between such foreign country and the United States which provides for an equivalent exemption to corporations organized in the United States; and",
    "(c) Units of government (other than at the national level) within such foreign country do not impose a tax upon corporations organized in the United States with respect to income derived from the operation of aircraft registered or ships documented under the laws of the United States."]
  -- CA:24321@RTC24321.19691191
  | .tax24321 =>
    ["Notwithstanding any statute, ordinance, regulation, rule or decision to the contrary, no city, county, city and county, governmental subdivision, district, public and quasi-public corporation, municipal corporation, whether incorporated or not or whether chartered or not, shall levy or collect or cause to be levied or collected any tax upon income which is excludable from gross income and exempt from state taxes pursuant to Section 24320.",
    "This section shall not be construed to authorize any such entity to levy a tax on, according to, or measured by, income or profits paid or accrued."]
  -- CA:24324@RTC24324.2000862121
  | .tax24324 =>
    ["(a) Gross income does not include any contribution to the capital of the taxpayer.",
    "(b) (1) For purposes of this section, “contribution to the capital of the taxpayer” includes any amount of money or other property received from any person (whether or not a shareholder) by a regulated public utility that provides electric energy, gas (through a local distribution system or transportation by pipeline), water, or sewerage disposal services if all of the following apply:",
    "(A) The amount is contribution in aid of construction.",
    "(B) Where the contribution is in property that is other than electric energy, gas steam, water, or sewerage disposal facilities, the amount meets the requirements of the expenditure rule of paragraph (2).",
    "(C) The amounts (or any property acquired or constructed with those amounts) are not included in the taxpayer’s rate base for ratemaking purposes.",
    "(2) An amount meets the requirements of this paragraph if all of the following apply:",
    "(A) An amount equal to that amount is expended for the acquisition or construction of tangible property described in Section 1231(b) of the Internal Revenue Code and both of the following apply:",
    "(i) The expenditure was the purpose motivating the contribution.",
    "(ii) The property is used predominantly in the trade or business of furnishing electric energy, gas, steam, water, or sewerage disposal services.",
    "(B) The expenditure referred to in subparagraph (A) occurs before the end of the second taxable year after the taxable year in which that amount was received.",
    "(C) Accurate records are kept of the amount contributed and expenditures made on the basis of the project for which the contribution was made and on the basis of the year of contribution or expenditure.",
    "(3) For purposes of this section:",
    "(A) “Contribution in aid of construction” does not include amounts paid as customer connection fees (including amounts paid to connect the customer’s line to an electric line, a gas main, a steam line, or a main water or sewer line) and amounts paid as service charges for starting or stopping services.",
    "(B) “Contribution in aid of construction” includes amounts received by a regulated public utility from a contributor to recover the federal tax imposed upon contributions in aid of construction, provided that the method used to recover the tax is authorized by Public Utilities Commission Decision 87-09-026.",
    "(C) “Predominantly” means 80 percent or more.",
    "(D) “Regulated public utility” means a regulated public utility as defined by Section 7701(a)(33) of the Internal Revenue Code, except that it does not include any utility which is not required to provide electric energy, gas, water, or sewerage disposal services to members of the general public (including, in the case of a gas transmission utility, the provision of gas services by sale for resale to the general public) in its service area.",
    "(4) Notwithstanding any other provision of this part, no deduction or credit shall be allowed for, or by reason of, the expenditure which constitutes a contribution in aid of construction to which this section applies. The adjusted basis of any property acquired with contributions in aid of construction to which this section applies shall be zero.",
    "(c) This section shall apply to contributions in aid of construction made on or after January 1, 1977, and before January 1, 1992."]
  -- CA:17140@RTC17140.202523119
  | .tax17140 =>
    ["(a) For purposes of this section, the following terms have the following meanings as provided in the Golden State Scholarshare Trust Act (Article 19 (commencing with Section 69980) of Chapter 2 of Part 42 of the Education Code):",
    "(1) “Beneficiary” has the meaning set forth in subdivision (c) of Section 69980 of the Education Code.",
    "(2) “Benefit” has the meaning set forth in subdivision (d) of Section 69980 of the Education Code.",
    "(3) “Participant” has the meaning set forth in subdivision (h) of Section 69980 of the Education Code.",
    "(4) “Participation agreement” has the meaning set forth in subdivision (i) of Section 69980 of the Education Code.",
    "(5) “Scholarshare trust” has the meaning set forth in subdivision (f) of Section 69980 of the Education Code.",
    "(b) For taxable years beginning on or after January 1, 1998, and before January 1, 2002, except as otherwise provided in subdivision (c), gross income of a beneficiary or a participant does not include any of the following:",
    "(1) Any distribution or earnings under a Scholarshare trust participation agreement, as provided in Article 19 (commencing with Section 69980) of Chapter 2 of Part 42 of the Education Code.",
    "(2) Any contribution to the Scholarshare trust on behalf of a beneficiary shall not be includable as gross income of that beneficiary.",
    "(c) For taxable years beginning on or after January 1, 1998, and before January 1, 2002:",
    "(1) Any distribution under a Scholarshare trust participation agreement shall be includable in the gross income of the distributee in the manner as provided under Section 72 of the Internal Revenue Code, as modified by Section 17085, to the extent not excluded from gross income under this part. For purposes of applying Section 72 of the Internal Revenue Code, the following apply:",
    "(A) All Scholarshare trust accounts of which an individual is a beneficiary shall be treated as one account, except as otherwise provided.",
    "(B) All distributions during a taxable year shall be treated as one distribution.",
    "(C) The value of the participation agreement, income on the participation agreement, and investment in the participation agreement shall be computed as of the close of the calendar year in which the taxable year begins.",
    "(2) A contribution by a for-profit or nonprofit entity, or by a state or local government agency, for the benefit of an owner or employee of that entity or a beneficiary whom the owner or employee has the power to designate, including the owner or employee’s minor children, shall be included in the gross income of that owner or employee in the year the contribution is made.",
    "(3) For purposes of this subdivision, “distribution” includes any benefit furnished to a beneficiary under a participation agreement, as provided in Article 19 (commencing with Section 69980) of Chapter 2 of Part 42 of the Education Code.",
    "(4) (A) Paragraph (1) shall not apply to that portion of any distribution that, within 60 days of distribution, is transferred to the credit of another beneficiary under the Scholarshare trust who is a “member of the family,” as that term is used in Section 529(e)(2) of the Internal Revenue Code, as amended by Section 211 of the Taxpayer Relief Act of 1997 (Public Law 105-34), of the former beneficiary of that Scholarshare trust.",
    "(B) Any change in the beneficiary of an interest in the Scholarshare trust shall not be treated as a distribution for purposes of paragraph (1) if the new beneficiary is a “member of the family,” as that term is used in Section 529(e)(2) of the Internal Revenue Code, as amended by Section 211 of the Taxpayer Relief Act of 1997 (Public Law 105-34), of the former beneficiary of that Scholarshare trust.",
    "(d) For taxable years beginning on or after January 1, 2002, Sections 529(c) and 529(e) of the Internal Revenue Code, relating to tax treatment of designated beneficiaries and contributors and to other definitions and special rules, respectively, shall apply, except as otherwise provided in Part 11 (commencing with Section 23001) and this part.",
    "(e) (1) The amendments made by Section 302(a)(1) of Division Q of the Consolidated Appropriations Act, 2016 (Public Law 114-113) to Section 529(e) of the Internal Revenue Code, relating to other definitions and special rules, shall apply except as otherwise provided.",
    "(2) The amendments made by Section 302(b)(1) of Division Q of the Consolidated Appropriations Act, 2016 (Public Law 114-113) to Section 529(c)(3) of the Internal Revenue Code, relating to distributions, shall apply, except as otherwise provided.",
    "(3) The amendments made by Section 302(c)(1) of Division Q of the Consolidated Appropriations Act, 2016 (Public Law 114-113) to Section 529(c)(3)(D) of the Internal Revenue Code, relating to special rule for contributions of refunded amounts, shall apply, except as otherwise provided.",
    "(f) (1) The amendments made by Section 11025(a) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) to Section 529(c)(3)(C) of the Internal Revenue Code, relating to change in beneficiaries or programs, shall apply, except as otherwise provided.",
    "(2) (A) The amendments made by Section 11032(a)(1) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) to Section 529(c) of the Internal Revenue Code, relating to tax treatment of designated beneficiaries and contributors, shall not apply, except as otherwise provided.",
    "(B) The amendments made by Section 11032(a)(2) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) to Section 529(e)(3)(A) of the Internal Revenue Code, relating to qualified higher education expenses, shall not apply, except as otherwise provided.",
    "(C) In the case of any distribution made under Section 529(e)(3)(A) of the Internal Revenue Code, as amended by Section 11032(a)(2) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97), that would be treated for federal income tax purposes as a “qualified higher education expense” under Section 529(c)(7) of the Internal Revenue Code, as added by Section 11032(a)(1) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97), the amount of that distribution shall, notwithstanding anything in Section 529 of the Internal Revenue Code to the contrary, be includable in the gross income of the distributee in the manner as provided under Section 72 of the Internal Revenue Code.",
    "(D) Any distribution includable in the gross income of a distributee under subparagraph (C) shall not affect the exempt status of the qualified tuition program under Section 529 of the Internal Revenue Code for purposes of this part.",
    "(g) (1) For taxable years beginning on or after January 1, 2021, the amendments made by Section 302(a) of Division O of the Further Consolidated Appropriations Act, 2020 (Public Law 116-94) to Section 529(c)(8) of the Internal Revenue Code, relating to distributions for certain expenses associated with registered apprenticeship programs, shall apply.",
    "(2) For taxable years beginning on or after January 1, 2021, the amendments made by Section 302(b)(1) of Division O of the Further Consolidated Appropriations Act, 2020 (Public Law 116-94) to Section 529(c)(9) of the Internal Revenue Code, relating to distributions for qualified education loan repayments, shall apply.",
    "(h) (1) Section 529(c)(3)(E) of the Internal Revenue Code, relating to special rollovers to Roth IRAs from long-term qualified tuition programs, shall not apply.",
    "(2) In the case of any distribution made under Section 529(c)(3)(E) of the Internal Revenue Code, relating to the special rollover to Roth IRAs from long-term qualified tuition programs, treated for federal income tax purposes as a “qualified rollover contribution” under Section 408A(e)(1)(C) of the Internal Revenue Code, the amount of that distribution shall, notwithstanding Section 529 or Section 408A of the Internal Revenue Code to the contrary, be includable in the gross income of the distributee in the manner as provided under Section 72 of the Internal Revenue Code.",
    "(3) Any distribution includable in the gross income of a distributee under paragraph (2) shall not affect the exempt status of the qualified tuition program under Section 529 of the Internal Revenue Code for purposes of this part."]
  -- CA:24306@RTC24306.200569159
  | .tax24306 =>
    ["(a) For purposes of this section, the following terms have the following meanings, as provided in the Golden State Scholarshare Trust Act (Article 19 (commencing with Section 69980) of Chapter 2 of Part 42 of the Education Code):",
    "(1) “Beneficiary” has the meaning set forth in subdivision (c) of Section 69980 of the Education Code.",
    "(2) “Benefit” has the meaning set forth in subdivision (d) of Section 69980 of the Education Code.",
    "(3) “Participant” has the meaning set forth in subdivision (h) of Section 69980 of the Education Code.",
    "(4) “Participation agreement” has the meaning set forth in subdivision (i) of Section 69980 of the Education Code.",
    "(5) “Scholarshare trust” has the meaning set forth in subdivision (f) of Section 69980 of the Education Code.",
    "(b) For taxable years beginning on or after January 1, 1998, and before January 1, 2002, except as otherwise provided in subdivision (c), gross income of a participant shall not include any of the following:",
    "(1) Any earnings under a Scholarshare trust, or a participation agreement, as provided in Article 19 (commencing with Section 69980) of Chapter 2 of Part 42 of the Education Code.",
    "(2) Contributions to the Scholarshare trust on behalf of a beneficiary shall not be includable as gross income of that beneficiary.",
    "(c) For taxable years beginning on or after January 1, 1998, and before January 1, 2002:",
    "(1) Any distribution under a Scholarshare trust participation agreement shall be includable in the gross income of the distributee in the manner as provided under Section 72 of the Internal Revenue Code, as modified by Section 24272.2, to the extent not excluded from gross income under any other provision of this part. For purposes of applying Section 72 of the Internal Revenue Code, the following apply:",
    "(A) All Scholarshare trust accounts of which an individual is a beneficiary shall be treated as one account, except as otherwise provided.",
    "(B) All distributions during a taxable year shall be treated as one distribution.",
    "(C) The value of the participation agreement, income on the participation agreement, and investment in the participation agreement shall be computed as of the close of the calendar year in which the taxable year begins.",
    "(2) A contribution by a for-profit or nonprofit entity, or by a state or local government agency, for the benefit of an owner or employee of that entity or a beneficiary whom the owner or employee has the power to designate, including the owner or employee’s minor children, shall be included in the gross income of that owner or employee in the year the contribution is made.",
    "(3) For purposes of this subdivision, “distribution” includes any benefit furnished to a beneficiary under a participation agreement, as provided in Article 19 (commencing with Section 69980) of Chapter 2 of Part 42 of the Education Code.",
    "(4) (A) Paragraph (1) shall not apply to that portion of any distribution that, within 60 days of distribution, is transferred to the credit of another beneficiary under the Scholarshare trust who is a “member of the family,” as that term is used in Section 529(e)(2) of the Internal Revenue Code, as amended by Section 211 of the Taxpayer Relief Act of 1997 (Public Law 105-34), of the former beneficiary of that Scholarshare trust.",
    "(B) Any change in the beneficiary of an interest in the Scholarshare trust shall not be treated as a distribution for purposes of paragraph (1) if the new beneficiary is a “member of the family,” as that term is used in Section 2032A(e)(2) of the Internal Revenue Code, of the former beneficiary of that Scholarshare trust.",
    "(d) For taxable years beginning on or after January 1, 2002, Sections 529(c) and 529(e) of the Internal Revenue Code shall apply except as otherwise provided in Part 10 (commencing with Section 17001) and this part."]
  -- CA:17140.3@RTC17140.3.202523120
  | .tax17140z3 =>
    ["Section 529 of the Internal Revenue Code, relating to qualified state tuition programs, shall apply, except as otherwise provided.",
    "(a) Section 529(a) of the Internal Revenue Code is modified as follows:",
    "(1) By substituting the phrase “under this part and Part 11 (commencing with Section 23001)” in lieu of the phrase “under this subtitle.”",
    "(2) By substituting “Article 2 (commencing with Section 23731)” in lieu of “Section 511.”",
    "(b) A copy of the report required to be filed with the Secretary of the Treasury under Section 529(d) of the Internal Revenue Code shall be filed with the Franchise Tax Board at the same time and in the same manner as specified in that section.",
    "(c) (1) The amendments made by Section 302(a)(1) of Division Q of the Consolidated Appropriations Act, 2016 (Public Law 114-113) to Section 529(e) of the Internal Revenue Code, relating to other definitions and special rules, shall apply except as otherwise provided.",
    "(2) The amendments made by Section 302(b)(1) of Division Q of the Consolidated Appropriations Act, 2016 (Public Law 114-113) to Section 529(c)(3) of the Internal Revenue Code, relating to distributions, shall apply, except as otherwise provided.",
    "(3) The amendments made by Section 302(c)(1) of Division Q of the Consolidated Appropriations Act, 2016 (Public Law 114-113) to Section 529(c)(3)(D) of the Internal Revenue Code, relating to special rule for contributions of refunded amounts, shall apply, except as otherwise provided.",
    "(d) (1) The amendments made by Section 11025(a) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) to Section 529(c)(3)(C) of the Internal Revenue Code, relating to change in beneficiaries or programs, shall apply, except as otherwise provided.",
    "(2) (A) The amendments made by Section 11032(a)(1) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) to Section 529(c) of the Internal Revenue Code, relating to tax treatment of designated beneficiaries and contributors, shall not apply, except as otherwise provided.",
    "(B) The amendments made by Section 11032(a)(2) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) to Section 529(e)(3)(A) of the Internal Revenue Code, relating to qualified higher education expenses, shall not apply, except as otherwise provided.",
    "(C) In the case of any distribution made under Section 529(e)(3)(A) of the Internal Revenue Code, as amended by Section 11032(a)(2) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97), that would be treated for federal income tax purposes as a “qualified higher education expense” under Section 529(c)(7) of the Internal Revenue Code, as added by Section 11032(a)(1) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97), the amount of that distribution shall, notwithstanding anything in Section 529 of the Internal Revenue Code to the contrary, be includable in the gross income of the distributee in the manner as provided under Section 72 of the Internal Revenue Code.",
    "(D) Any distribution includable in the gross income of a distributee under subparagraph (C) shall not affect the exempt status of the qualified tuition program under Section 529 of the Internal Revenue Code for purposes of this part.",
    "(e) (1) For taxable years beginning on or after January 1, 2021, the amendments made by Section 302(a) of Division O of the Further Consolidated Appropriations Act, 2020 (Public Law 116-94) to Section 529(c)(8) of the Internal Revenue Code, relating to distributions for certain expenses associated with registered apprenticeship programs, shall apply.",
    "(2) For taxable years beginning on or after January 1, 2021, the amendments made by Section 302(b)(1) of Division O of the Further Consolidated Appropriations Act, 2020 (Public Law 116-94) to Section 529(c)(9) of the Internal Revenue Code, relating to distributions for qualified education loan repayments, shall apply.",
    "(f) (1) Section 529(c)(3)(E) of the Internal Revenue Code, relating to special rollovers to Roth IRAs from long-term qualified tuition programs, shall not apply.",
    "(2) In the case of any distribution made under Section 529(c)(3)(E) of the Internal Revenue Code, relating to the special rollover to Roth IRAs from long-term qualified tuition programs, treated for federal income tax purposes as a “qualified rollover contribution” under Section 408A(e)(1)(C) of the Internal Revenue Code, the amount of that distribution shall, notwithstanding Section 529 or Section 408A of the Internal Revenue Code to the contrary, be includable in the gross income of the distributee in the manner as provided under Section 72 of the Internal Revenue Code.",
    "(3) Any distribution includable in the gross income of a distributee under paragraph (2) shall not affect the exempt status of the qualified tuition program under Section 529 of the Internal Revenue Code for purposes of this part."]
  -- CA:23711@RTC23711.202523185
  | .tax23711 =>
    ["Section 529 of the Internal Revenue Code, relating to qualified state tuition programs, shall apply, except as otherwise provided.",
    "(a) Section 529(a) of the Internal Revenue Code is modified as follows:",
    "(1) By substituting the phrase “under Part 10 (commencing with Section 17001) and this part” in lieu of the phrase “under this subtitle.”",
    "(2) By substituting “Article 2 (commencing with Section 23731)” in lieu of “section 511.”",
    "(b) A copy of the report required to be filed with the Secretary of the Treasury under Section 529(d) of the Internal Revenue Code shall be filed with the Franchise Tax Board at the same time and in the same manner as specified in that section.",
    "(c) (1) The amendments made by Section 302(a)(1) of Division Q of the Consolidated Appropriations Act, 2016 (Public Law 114-113) to Section 529(e) of the Internal Revenue Code, relating to other definitions and special rules, shall apply except as otherwise provided.",
    "(2) The amendments made by Section 302(b)(1) of Division Q of the Consolidated Appropriations Act, 2016 (Public Law 114-113) to Section 529(c)(3) of the Internal Revenue Code, relating to distributions, shall apply, except as otherwise provided.",
    "(3) The amendments made by Section 302(c)(1) of Division Q of the Consolidated Appropriations Act, 2016 (Public Law 114-113) to Section 529(c)(3)(D) of the Internal Revenue Code, relating to special rule for contributions of refunded amounts, shall apply, except as otherwise provided.",
    "(d) (1) The amendments made by Section 11025(a) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) to Section 529(c)(3)(C) of the Internal Revenue Code, relating to change in beneficiaries or programs, shall apply, except as otherwise provided.",
    "(2) (A) The amendments made by Section 11032(a)(1) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) to Section 529(c) of the Internal Revenue Code, relating to tax treatment of designated beneficiaries and contributors, shall not apply, except as otherwise provided.",
    "(B) The amendments made by Section 11032(a)(2) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) to Section 529(e)(3)(A) of the Internal Revenue Code, relating to qualified higher education expenses, shall not apply, except as otherwise provided.",
    "(C) In the case of any distribution made under Section 529(e)(3)(A) of the Internal Revenue Code, as amended by Section 11032(a)(2) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97), that would be treated for federal income tax purposes as a “qualified higher education expense” under Section 529(c)(7) of the Internal Revenue Code, as added by Section 11032(a)(1) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97), the amount of that distribution shall, notwithstanding anything in Section 529 of the Internal Revenue Code to the contrary, be includable in the gross income of the distributee in the manner as provided under Section 72 of the Internal Revenue Code.",
    "(D) Any distribution includable in the gross income of a distributee under subparagraph (C) shall not affect the exempt status of the qualified tuition program under Section 529 of the Internal Revenue Code for purposes of this part.",
    "(e) (1) Section 529(c)(3)(E) of the Internal Revenue Code, relating to special rollovers to Roth IRAs from long-term qualified tuition programs, shall not apply.",
    "(2) In the case of any distribution made under Section 529(c)(3)(E) of the Internal Revenue Code, relating to the special rollover to Roth IRAs from long-term qualified tuition programs, treated for federal income tax purposes as a “qualified rollover contribution” under Section 408A(e)(1)(C) of the Internal Revenue Code, the amount of that distribution shall, notwithstanding Section 529 or Section 408A of the Internal Revenue Code to the contrary, be includable in the gross income of the distributee in the manner as provided under Section 72 of the Internal Revenue Code.",
    "(3) Any distribution includable in the gross income of a distributee under paragraph (2) shall not affect the exempt status of the qualified tuition program under Section 529 of the Internal Revenue Code for purposes of this part."]
  -- CA:17140.4@RTC17140.4.2026853
  | .tax17140z4 =>
    ["For taxable years beginning on or after January 1, 2016, Section 529A of the Internal Revenue Code, relating to qualified ABLE programs, added by Section 102 of Division B of Public Law 113-295, shall apply, except as otherwise provided.",
    "(a) Section 529A(a) of the Internal Revenue Code is modified as follows:",
    "(1) By substituting the phrase “under this part and Part 11 (commencing with Section 23001)” in lieu of the phrase “under this subtitle.”",
    "(2) By substituting “Article 2 (commencing with Section 23731)” in lieu of “Section 511.”",
    "(b) Section 529A(c)(3)(A) of the Internal Revenue Code is modified by substituting “2.5 percent” in lieu of “10 percent.”",
    "(c) A copy of the report required to be filed with the Secretary of the Treasury under Section 529A(d) of the Internal Revenue Code, relating to reports, shall be filed with the Franchise Tax Board at the same time and in the same manner as specified in that section.",
    "(d) (1) The amendments made by Section 303(a) of Division Q of the Consolidated Appropriations Act, 2016 (Public Law 114-113) to Section 529A(b)(1) of the Internal Revenue Code, relating to qualified ABLE programs, shall apply, except as otherwise provided.",
    "(2) The amendments made by Section 303(b) of Division Q of the Consolidated Appropriations Act, 2016 (Public Law 114-113) to Sections 529A(d)(3) and 529A(e) of the Internal Revenue Code, relating to qualified ABLE programs shall apply, except as otherwise provided.",
    "(3) The amendments made by Section 303(c) of Division Q of the Consolidated Appropriations Act, 2016 (Public Law 114-113) to Sections 529A(d)(4) and 529A(c)(1)(C)(i) of the Internal Revenue Code, relating to qualified ABLE program, shall apply, except as otherwise provided.",
    "(e) The amendments made by Section 11024(a) of the Tax Cuts and Jobs Act (Public Law 115-97) to Section 529A(b)(2)(B) of the Internal Revenue Code, relating to qualified ABLE programs, shall apply, except as otherwise provided.",
    "(f) (1) For taxable years beginning on or after January 1, 2026, the amendments made by Section 124 of the Consolidated Appropriations Act, 2023 (Public Law 117-328) to Section 529A(e) of the Internal Revenue Code, relating to qualified ABLE programs, shall apply, except as otherwise provided.",
    "(2) (A) For the purpose of complying with Section 41, as it relates to the tax expenditures established by this subdivision and subdivision (f) of Section 23711.4 (hereafter the “tax expenditures,”) the Legislature finds and declares as follows:",
    "(i) The goal, purpose, and objective of the tax expenditures are to encourage and assist individuals and families to save private funds for purposes of supporting persons with disabilities to maintain their health, independent, and quality of life.",
    "(ii) The performance indicators for the Legislature to use in determining whether the tax expenditures are achieving their stated goal shall be the number of ABLE accounts that are created for individuals who are made newly eligible by the raised age limit.",
    "(B) No later than January 1, 2030, the Treasurer’s office shall submit a report to the Legislature, in compliance with Section 9795 of the Government Code, detailing the number of ABLE accounts that are created for individuals who are made newly eligible by the raised age limit.",
    "(g) For taxable years beginning on or after January 1, 2026, the amendments made by Section 70204(a)(2) of Public Law 119-21 to Sections 529A(b)(2)(B), relating to cash contributions, and 529A(b)(6), relating to prohibition on excess contributions, of the Internal Revenue Code shall apply."]
  -- CA:23711.4@RTC23711.4.2026859
  | .tax23711z4 =>
    ["For taxable years beginning on or after January 1, 2016, Section 529A of the Internal Revenue Code, relating to qualified ABLE programs, added by Section 102 of Division B of Public Law 113-295, shall apply, except as otherwise provided.",
    "(a) Section 529A(a) of the Internal Revenue Code is modified as follows:",
    "(1) By substituting the phrase “under Part 10 (commencing with Section 17001) and this part” in lieu of the phrase “under this subtitle.”",
    "(2) By substituting “Article 2 (commencing with Section 23731)” in lieu of “Section 511.”",
    "(b) Section 529A(c)(3)(A) of the Internal Revenue Code is modified by substituting “2.5 percent” in lieu of “10 percent.”",
    "(c) A copy of the report required to be filed with the Secretary of the Treasury under Section 529A(d) of the Internal Revenue Code, relating to reports shall be filed with the Franchise Tax Board at the same time and in the same manner as specified in that section.",
    "(d) (1) The amendments made by Section 303(a) of Division Q of the Consolidated Appropriations Act, 2016 (Public Law 114-113) to Section 529A(b)(1) of the Internal Revenue Code, relating to qualified ABLE programs, shall apply, except as otherwise provided.",
    "(2) The amendments made by Section 303(b) of Division Q of the Consolidated Appropriations Act, 2016 (Public Law 114-113) to Sections 529A(d)(3) and 529A(e) of the Internal Revenue Code, relating to qualified ABLE programs, shall apply, except as otherwise provided.",
    "(3) The amendments made by Section 303(c) of Division Q of the Consolidated Appropriations Act, 2016 (Public Law 114-113) to Sections 529A(d)(4) and 529A(c)(1)(C)(i) of the Internal Revenue Code, relating to qualified ABLE programs, shall apply, except as otherwise provided.",
    "(e) The amendments made by Section 11024(a) of the Tax Cuts and Jobs Act (Public Law 115-97) to Section 529A(b)(2)(B) of the Internal Revenue Code, relating to qualified ABLE programs, shall apply, except as otherwise provided.",
    "(f) (1) For taxable years beginning on or after January 1, 2026, the amendments made by Section 124 of the Consolidated Appropriations Act, 2023 (Public Law 117-328) to Section 529A(e) of the Internal Revenue Code, relating to qualified ABLE programs, shall apply, except as otherwise provided.",
    "(2) For purposes of complying with Section 41, the goal, purpose, objective, performance indicators, and data collection requirements for the tax expenditure allowed by this subdivision shall be as specified in subdivision (f) of Section 17140.4.",
    "(g) For taxable years beginning on or after January 1, 2026, the amendments made by Section 70204(a)(2) of Public Law 119-21 to Sections 529A(b)(2)(B), relating to cash contributions, and 529A(b)(6), relating to prohibition on excess contributions, of the Internal Revenue Code shall apply."]
  -- CA:23036@RTC23036.202511965
  | .tax23036 =>
    ["(a) (1) The term “tax” includes any of the following:",
    "(A) The tax imposed under Chapter 2 (commencing with Section 23101).",
    "(B) The tax imposed under Chapter 3 (commencing with Section 23501).",
    "(C) The tax on unrelated business taxable income, imposed under Section 23731.",
    "(D) The tax on “S” corporations imposed under Section 23802.",
    "(2) The term “tax” does not include any amount imposed under paragraph (1) of subdivision (e) of Section 24667 or paragraph (2) of subdivision (f) of Section 24667.",
    "(b) For purposes of Article 5 (commencing with Section 18661) of Chapter 2, Article 3 (commencing with Section 19031) of Chapter 4, Article 6 (commencing with Section 19101) of Chapter 4, and Chapter 7 (commencing with Section 19501) of Part 10.2, and, for purposes of Sections 18601, 19001, and 19005, the term “tax” also includes all of the following:",
    "(1) The tax on limited partnerships, imposed under Section 17935, the tax on limited liability companies, imposed under Section 17941, and the tax on registered limited liability partnerships and foreign limited liability partnerships imposed under Section 17948.",
    "(2) The alternative minimum tax imposed under Chapter 2.5 (commencing with Section 23400).",
    "(3) The tax on built-in gains of “S” corporations, imposed under Section 23809.",
    "(4) The tax on excess passive investment income of “S” corporations, imposed under Section 23811.",
    "(c) Notwithstanding any other provision of this part, credits are allowed against the “tax” in the following order:",
    "(1) Credits that do not contain carryover provisions.",
    "(2) Credits that, when the credit exceeds the “tax,” allow the excess to be carried over to offset the “tax” in succeeding taxable years, except for those credits that are allowed to reduce the “tax” below the tentative minimum tax, as defined by Section 23455. The order of credits within this paragraph shall be determined by the Franchise Tax Board.",
    "(3) The minimum tax credit allowed by Section 23453.",
    "(4) Credits that are allowed to reduce the “tax” below the tentative minimum tax, as defined by Section 23455, except the credit described in paragraph (5).",
    "(5) For taxable years beginning on or after January 1, 2025, the credit allowed by Section 23698.1.",
    "(6) For taxable years beginning on or after January 1, 2027, the credit allowed by Section 23036.5.",
    "(7) Credits for taxes withheld under Section 18662.",
    "(d) Notwithstanding any other provision of this part, each of the following applies:",
    "(1) A credit may not reduce the “tax” below the tentative minimum tax (as defined by paragraph (1) of subdivision (a) of Section 23455), except the following credits:",
    "(A) The credit allowed by former Section 23601 (relating to solar energy).",
    "(B) The credit allowed by former Section 23601.4 (relating to solar energy).",
    "(C) The credit allowed by former Section 23601.5 (relating to solar energy).",
    "(D) The credit allowed by Section 23609 (relating to research expenditures).",
    "(E) The credit allowed by former Section 23609.5 (relating to clinical testing expenses).",
    "(F) The credit allowed by Section 23610.5 (relating to low-income housing).",
    "(G) The credit allowed by former Section 23612 (relating to sales and use tax credit).",
    "(H) The credit allowed by Section 23612.2 (relating to enterprise zone sales or use tax credit).",
    "(I) The credit allowed by former Section 23612.6 (relating to Los Angeles Revitalization Zone sales tax credit).",
    "(J) The credit allowed by former Section 23622 (relating to enterprise zone hiring credit).",
    "(K) The credit allowed by Section 23622.7 (relating to enterprise zone hiring credit).",
    "(L) The credit allowed by former Section 23623 (relating to program area hiring credit).",
    "(M) The credit allowed by former Section 23623.5 (relating to Los Angeles Revitalization Zone hiring credit).",
    "(N) The credit allowed by former Section 23625 (relating to Los Angeles Revitalization Zone hiring credit).",
    "(O) The credit allowed by Section 23633 (relating to targeted tax area sales or use tax credit).",
    "(P) The credit allowed by Section 23634 (relating to targeted tax area hiring credit).",
    "(Q) The credit allowed by former Section 23649 (relating to qualified property).",
    "(R) For taxable years beginning on or after January 1, 2011, the credit allowed by Section 23685 (relating to qualified motion pictures).",
    "(S) For taxable years beginning on or after January 1, 2014, the credit allowed by Section 23689 (relating to GO-Biz California Competes Credit).",
    "(T) For taxable years beginning on or after January 1, 2016, the credit allowed by Section 23695 (relating to qualified motion pictures).",
    "(U) For taxable years beginning on or after January 1, 2014, the credit allowed by Section 23686 (relating to the College Access Tax Credit Fund).",
    "(V) For taxable years beginning on or after January 1, 2017, the credit allowed by Section 23687 (relating to the College Access Tax Credit Fund).",
    "(W) For taxable years beginning on or after January 1, 2020, and before January 1, 2031, the credit allowed by Section 23636 (relating to the new advanced strategic aircraft credit).",
    "(X) For taxable years beginning on or after January 1, 2020, the credit allowed by Section 23698 (relating to the California Motion Picture and Television Production Credit).",
    "(Y) For taxable years beginning on or after January 1, 2025, the credit allowed by Section 23698.1 (relating to the California Motion Picture and Television Production Credit).",
    "(Z) For taxable years beginning on or after January 1, 2027, the credit allowed by Section 23036.5.",
    "(AA) For taxable years beginning on or after January 1, 2026, and before January 1, 2036, the credit allowed by Section 23640 (relating to eligible transmission projects).",
    "(2) A credit against the tax may not reduce the minimum franchise tax imposed under Chapter 2 (commencing with Section 23101).",
    "(e) Any credit which is partially or totally denied under subdivision (d) is allowed to be carried over to reduce the “tax” in the following year, and succeeding years if necessary, if the provisions relating to that credit include a provision to allow a carryover of the unused portion of that credit.",
    "(f) Unless otherwise provided, any remaining carryover from a credit that has been repealed or made inoperative is allowed to be carried over under the provisions of that section as it read immediately prior to being repealed or becoming inoperative.",
    "(g) Unless otherwise provided, if two or more taxpayers share in costs that would be eligible for a tax credit allowed under this part, each taxpayer is eligible to receive the tax credit in proportion to their respective share of the costs paid or incurred.",
    "(h) Unless otherwise provided, in the case of an “S” corporation, any credit allowed by this part is computed at the “S” corporation level, and any limitation on the expenses qualifying for the credit or limitation upon the amount of the credit applies to the “S” corporation and to each shareholder.",
    "(i) (1) With respect to any taxpayer that directly or indirectly owns an interest in a business entity that is disregarded for tax purposes pursuant to Section 23038 and any regulations thereunder, the amount of any credit or credit carryforward allowable for any taxable year attributable to the disregarded business entity is limited in accordance with paragraphs (2) and (3).",
    "(2) The amount of any credit otherwise allowed under this part, including any credit carryover from prior years, that may be applied to reduce the taxpayer’s “tax,” as defined in subdivision (a), for the taxable year is limited to an amount equal to the excess of the taxpayer’s regular tax (as defined in Section 23455), determined by including income attributable to the disregarded business entity that generated the credit or credit carryover, over the taxpayer’s regular tax (as defined in Section 23455), determined by excluding the income attributable to that disregarded business entity. A credit is not allowed if the taxpayer’s regular tax (as defined in Section 23455), determined by including the income attributable to the disregarded business entity is less than the taxpayer’s regular tax (as defined in Section 23455), determined by excluding the income attributable to the disregarded business entity.",
    "(3) If the amount of a credit allowed pursuant to the section establishing the credit exceeds the amount allowable under this subdivision in any taxable year, the excess amount may be carried over to subsequent taxable years pursuant to subdivisions (d), (e), and (f).",
    "(j) (1) Unless otherwise specifically provided, in the case of a taxpayer that is a partner or shareholder of an eligible pass-thru entity described in paragraph (2), any credit passed through to the taxpayer in the taxpayer’s first taxable year beginning on or after the date the credit is no longer operative may be claimed by the taxpayer in that taxable year, notwithstanding the repeal of the statute authorizing the credit prior to the close of that taxable year.",
    "(2) For purposes of this subdivision, “eligible pass-thru entity” means any partnership or “S” corporation that files its return on a fiscal year basis pursuant to Section 18566, and that is entitled to a credit pursuant to this part for the taxable year that begins during the last year a credit is operative.",
    "(3) This subdivision applies to credits that become inoperative on or after the operative date of the act adding this subdivision.",
    "(k) The amendments made to this section by Chapter 56 of the Statutes of 2023 shall apply as follows:",
    "(1) The amendments to subdivision (c) shall be operative for taxable years beginning on or after January 1, 2025.",
    "(2) The amendments to subparagraph (X) of paragraph (1) of subdivision (d) shall be operative for taxable years beginning on or after January 1, 2020.",
    "(3) The amendments to subparagraph (Y) of paragraph (1) of subdivision (d) shall be operative for taxable years beginning on or after January 1, 2025."]
  -- CA:23036.2@RTC23036.2.2009176
  | .tax23036z2 =>
    ["(a) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, for each taxable year beginning on or after January 1, 2008, and before January 1, 2010, the total of all credits otherwise allowable under any provision of Chapter 3.5 (commencing with Section 23604) including the carryover of any credit under a former provision of that chapter, for the taxable year shall not reduce the “tax” (as defined in Section 23036) below the applicable amount.",
    "(b) This section shall not apply to the credit allowed by Section 23623 (relating to full time employment hiring credit).",
    "(c) For purposes of this section, the “applicable amount” shall be equal to 50 percent of the “tax” (as defined in Section 23036) before application of any credits.",
    "(d) The amount of any credit otherwise allowable for the taxable year under Section 23036 that is not allowed due to the application of this section shall remain a credit carryover amount under this part.",
    "(e) The carryover period for any credit that is not allowed due to the application of this section shall be increased by the number of taxable years the credit (or any portion thereof) was not allowed.",
    "(f) The provisions of this section shall not apply to a taxpayer with income subject to tax under this part of less than $500,000 for the taxable year."]
  -- CA:17039.3@RTC17039.3.202237
  | .tax17039z3 =>
    ["(a) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, for taxpayers not required to be included in a combined report under Section 25101 or 25110, or taxpayers not authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2020, and before January 1, 2022, the total of all business credits otherwise allowable under any provision of Chapter 2 (commencing with Section 17041), including the carryover of any business credit under a former provision of that chapter, for the taxable year shall not reduce the “net tax,” as defined in Section 17039, by more than five million dollars ($5,000,000).",
    "(b) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, for taxpayers required to be included in a combined report under Section 25101 or 25110, or taxpayers authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2020, and before January 1, 2022, the total of all business credits otherwise allowable under any provision of Chapter 2 (commencing with Section 17041), including the carryover of any business credit under a former provision of that chapter, by all members of the combined report shall not reduce the aggregate amount of “tax,” as defined in Section 23036, of all members of the combined report by more than five million dollars ($5,000,000).",
    "(c) For purposes of this section, “business credit” means a credit allowable under any provision of Chapter 2 (commencing with Section 17041) other than the following credits:",
    "(1) The credit allowed by Section 17052 (relating to credit for earned income).",
    "(2) The credit allowed by Section 17052.1 (relating to credit for young child).",
    "(3) The credit allowed by Section 17052.6 (relating to credit for household and dependent care).",
    "(4) The credit allowed by Section 17052.25 (relating to credit for adoption costs).",
    "(5) The credit allowed by Section 17053.5 (relating to renter’s tax credit).",
    "(6) The credit allowed by Section 17054 (relating to credit for personal exemption).",
    "(7) The credit allowed by Section 17054.5 (relating to credit for qualified joint custody head of household and a qualified taxpayer with a dependent parent).",
    "(8) The credit allowed by Section 17054.7 (relating to credit for qualified senior head of household).",
    "(9) The credit allowed by Section 17058 (relating to credit for low-income housing).",
    "(10) The credit allowed by Section 17061 (relating to refunds pursuant to the Unemployment Insurance Code).",
    "(d) Any amounts included in an election pursuant to Section 6902.5, relating to an irrevocable election to apply credit amounts under Section 17053.85, 17053.95, 17053.98, 23685, 23695, or 23698 against qualified sales and use tax, as defined in Section 6902.5, are not included in the five-million-dollar ($5,000,000) limitation set forth in subdivision (a) or (b).",
    "(e) The amount of any credit otherwise allowable for the taxable year under Section 17039 that is not allowed due to application of this section shall remain a credit carryover amount under this part.",
    "(f) The carryover period for any credit that is not allowed due to the application of this section shall be increased by the number of taxable years the credit or any portion thereof was not allowed.",
    "(g) Notwithstanding anything to the contrary in this part or Part 10.2 (commencing with Section 18401), the credits listed in subdivision (c) shall be applied after any business credits, as limited by subdivision (a) or (b), are applied.",
    "(h) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code does not apply to any standard, criterion, procedure, determination, rule, notice, or guideline established or issued by the Franchise Tax Board pursuant to this section.",
    "(i) The amendments made to this section by the act adding this subdivision shall be operative for taxable years beginning on or after January 1, 2022."]
  -- CA:23036.3@RTC23036.3.2022316
  | .tax23036z3 =>
    ["(a) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, except as provided in subdivision (d), for taxpayers not required to be included in a combined report under Section 25101 or 25110, or taxpayers not authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2020, and before January 1, 2022, the total of all credits otherwise allowable under any provision of Chapter 3.5 (commencing with Section 23604) including the carryover of any credit under a former provision of that chapter, for the taxable year shall not reduce the “tax,” as defined in Section 23036, by more than five million dollars ($5,000,000).",
    "(b) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, except as provided in subdivision (d), for taxpayers required to be included in a combined report under Section 25101 or 25110, or taxpayers authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2020, and before January 1, 2022, the total of all credits otherwise allowable under any provision of Chapter 3.5 (commencing with Section 23604), including the carryover of any credit under a former provision of that chapter, by all members of the combined report shall not reduce the aggregate amount of “tax,” as defined in Section 23036, of all members of the combined report by more than five-million-dollars ($5,000,000).",
    "(c) Any amounts included in an election pursuant to Section 6902.5, relating to an irrevocable election to apply credit amounts under Section 17053.85, 17053.95, 17053.98, 23685, 23695, or 23698 against qualified sales and use tax, as defined in Section 6902.5, are not included in the five million dollar ($5,000,000) limitation set forth in subdivision (a) or (b).",
    "(d) The limitation under subdivision (a) or (b) shall not apply to the credit allowed by Section 23610.5 (relating to credit for low-income housing).",
    "(e) The amount of any credit otherwise allowable for the taxable year under Section 23036 that is not allowed due to the application of this section shall remain a credit carryover amount under this part.",
    "(f) The carryover period for any credit that is not allowed due to the application of this section shall be increased by the number of taxable years the credit or any portion thereof was not allowed.",
    "(g) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code does not apply to any standard, criterion, procedure, determination, rule, notice, or guideline established or issued by the Franchise Tax Board pursuant to this section.",
    "(h) The amendments made to this section by the act adding this subdivision shall be operative for taxable years beginning on or after January 1, 2022."]
  -- CA:17039.4@RTC17039.4.20263441
  | .tax17039z4 =>
    ["(a) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, for taxpayers not required to be included in a combined report under Section 25101 or 25110, or taxpayers not authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2024, and before January 1, 2030, the total of all business credits otherwise allowable under any provision of Chapter 2 (commencing with Section 17041), including the carryover of any business credit under a former provision of that chapter, for the taxable year shall not reduce the “net tax,” as defined in Section 17039, by more than five million dollars ($5,000,000).",
    "(b) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, for taxpayers required to be included in a combined report under Section 25101 or 25110, or taxpayers authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2024, and before January 1, 2030, the total of all business credits otherwise allowable under any provision of Chapter 2 (commencing with Section 17041), including the carryover of any business credit under a former provision of that chapter, by all members of the combined report shall not reduce the aggregate amount of “tax,” as defined in Section 23036, of all members of the combined report by more than five million dollars ($5,000,000).",
    "(c) For purposes of this section, “business credit” means a credit allowable under any provision of Chapter 2 (commencing with Section 17041) other than the following credits:",
    "(1) The credit allowed by Section 17052 (relating to credit for earned income).",
    "(2) The credit allowed by Section 17052.1 (relating to credit for young child).",
    "(3) The credit allowed by Section 17052.2 (relating to credit for foster youth).",
    "(4) The credit allowed by Section 17052.6 (relating to credit for household and dependent care).",
    "(5) The credit allowed by Section 17052.10 or 17052.11 (relating to the elective tax under the Small Business Relief Act).",
    "(6) The credit allowed by Section 17052.25 (relating to credit for adoption costs).",
    "(7) The credit allowed by Section 17053.5 (relating to renter’s tax credit).",
    "(8) The credit allowed by Section 17054 (relating to credit for personal exemption).",
    "(9) The credit allowed by Section 17054.5 (relating to credit for qualified joint custody head of household and a qualified taxpayer with a dependent parent).",
    "(10) The credit allowed by Section 17054.7 (relating to credit for qualified senior head of household).",
    "(11) The credit allowed by Section 17058 (relating to credit for low-income housing).",
    "(12) The credit allowed by Section 17061 (relating to refunds pursuant to the Unemployment Insurance Code).",
    "(d) Any annual refundable credit amount included in an election pursuant to Section 17039.5 is not included in the limitation set forth in subdivision (a) or (b).",
    "(e) Notwithstanding the operative date in subdivision (a), for taxable years beginning on or after January 1, 2027, if an election is made pursuant to subdivision (k) of Section 17053.98.1, both the credit allowed against the “net tax” under clause (i) of subparagraph (A) of paragraph (3) of subdivision (k) of Section 17053.98.1 and the annual refundable amount calculated under subdivision (k) of Section 17053.98.1 shall not be included in the limitation set forth in subdivisions (a) and (b).",
    "(f) Any amounts included in an election pursuant to Section 6902.5, relating to an irrevocable election to apply credit amounts under Section 17053.85, 17053.95, 17053.98, 17053.98.1, 23685, 23695, 23698, or 23698.1 against qualified sales and use tax, as defined in Section 6902.5, are not included in the five-million-dollar ($5,000,000) limitation set forth in subdivision (a) or (b).",
    "(g) For taxable years beginning on or after January 1, 2027, any credit, or portion thereof, sold pursuant to paragraph (1) of subdivision (c) of Section 17053.95, 17053.98, or 17053.98.1, paragraph (3) of subdivision (c) of Section 23695 or 23698, or paragraph (2) of subdivision (c) of Section 23698.1, is not included in the limitation set forth in subdivision (a) or (b).",
    "(h) The amount of any credit otherwise allowable for the taxable year under Section 17039 that is not allowed due to application of this section shall remain a credit carryover amount under this part.",
    "(i) The carryover period for any credit that is not allowed due to the application of this section shall be increased by the number of taxable years the credit or any portion thereof was not allowed.",
    "(j) Notwithstanding anything to the contrary in this part or Part 10.2 (commencing with Section 18401), the credits listed in subdivision (c) shall be applied after any business credits, as limited by subdivision (a) or (b), are applied.",
    "(k) For taxpayers that make the election under subdivision (k) of Section 17053.98.1, any amount of refundable credits pursuant to that subdivision over the five-million-dollar ($5,000,000) limitation under this section shall be allowed in the first taxable year beginning on or after January 1, 2027.",
    "(l) If a taxpayer makes the election under both Section 17039.5 and subdivision (k) of Section 17053.98.1 with respect to the credit amount under Section 17053.98.1, the total amount of credit allowed pursuant to both elections shall not exceed the credit amount allowed under subdivision (a) of Section 17053.98.1.",
    "(m) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code does not apply to any standard, criterion, procedure, determination, rule, notice, or guideline established or issued by the Franchise Tax Board pursuant to this section.",
    "(n) The amendments made to this section by Section 6 of Chapter 17 of the Statutes of 2025 shall be operative for taxable years beginning on or after January 1, 2026.",
    "(o) The amendments made to this section by the act adding this subdivision shall be operative for taxable years beginning on or after January 1, 2027."]
  -- CA:23036.4@RTC23036.4.20263446
  | .tax23036z4 =>
    ["(a) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, except as provided in subdivision (d), for taxpayers not required to be included in a combined report under Section 25101 or 25110, or taxpayers not authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2024, and before January 1, 2030, the total of all credits otherwise allowable under any provision of Chapter 3.5 (commencing with Section 23604), including the carryover of any credit under a former provision of that chapter, for the taxable year shall not reduce the “tax,” as defined in Section 23036, by more than five million dollars ($5,000,000).",
    "(b) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, except as provided in subdivision (d), for taxpayers required to be included in a combined report under Section 25101 or 25110, or taxpayers authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2024, and before January 1, 2030, the total of all credits otherwise allowable under any provision of Chapter 3.5 (commencing with Section 23604), including the carryover of any credit under a former provision of that chapter, by all members of the combined report shall not reduce the aggregate amount of “tax,” as defined in Section 23036, of all members of the combined report by more than five million dollars ($5,000,000).",
    "(c) Any amounts included in an election pursuant to Section 6902.5, relating to an irrevocable election to apply credit amounts under Section 17053.85, 17053.95, 17053.98, 17053.98.1, 23685, 23695, 23698, or 23698.1 against qualified sales and use tax, as defined in Section 6902.5, are not included in the five million dollar ($5,000,000) limitation set forth in subdivision (a) or (b).",
    "(d) The limitation under subdivision (a) or (b) shall not apply to the credit allowed by Section 23610.5 (relating to credit for low-income housing).",
    "(e) Any annual refundable credit amount included in an election pursuant to Section 23036.5 is not included in the limitation set forth in subdivision (a) or (b).",
    "(f) Notwithstanding the operative date in subdivision (a), for taxable years beginning on or after January 1, 2027, if an election is made pursuant to subdivision (k) of Section 23698.1, both the credit allowed against the “tax” under clause (i) of subparagraph (A) of paragraph (3) of subdivision (k) of Section 23698.1 and the annual refundable amount calculated under subdivision (k) of Section 23698.1 shall not be included in the limitation set forth in subdivisions (a) and (b).",
    "(g) For taxable years beginning on or after January 1, 2027, any credit, or portion thereof, sold pursuant to paragraph (1) of subdivision (c) of Section 17053.95, 17053.98, or 17053.98.1, paragraph (3) of subdivision (c) of Section 23695 or 23698, or paragraph (2) of subdivision (c) of Section 23698.1, is not included in the limitation set forth in subdivision (a) or (b).",
    "(h) The amount of any credit otherwise allowable for the taxable year under Section 23036 that is not allowed due to the application of this section shall remain a credit carryover amount under this part.",
    "(i) The carryover period for any credit that is not allowed due to the application of this section shall be increased by the number of taxable years the credit or any portion thereof was not allowed.",
    "(j) For taxpayers that make the election under subdivision (k) of Section 23698.1, any amount of refundable credits pursuant to that subdivision over the five-million-dollar ($5,000,000) limitation under this section shall be allowed in the first taxable year beginning on or after January 1, 2027.",
    "(k) If a taxpayer makes the election under both Section 23036.5 and subdivision (k) of Section 23698.1 with respect to the credit amount under Section 23698.1, the total amount of credit allowed pursuant to both elections shall not exceed the credit amount allowed under subdivision (a) of Section 23698.1.",
    "(l) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code does not apply to any standard, criterion, procedure, determination, rule, notice, or guideline established or issued by the Franchise Tax Board pursuant to this section.",
    "(m) The amendments made to this section by the act adding this subdivision shall be operative for taxable years beginning on or after January 1, 2027."]
  -- CA:17039.5@RTC17039.5.20262323
  | .tax17039z5 =>
    ["(a) (1) For taxable years beginning on or after January 1, 2024, and before January 1, 2030, a taxpayer may make an election to receive an annual refundable credit amount of qualified credits for each taxable year to be allowed pursuant to paragraph (2).",
    "(2) In each taxable year of the refundable period, the annual refundable credit amount shall be allowed as a credit against the “net tax” computed under this part for the taxable year, and the excess, if any, shall be credited against other amounts due, if any, and the balance, if any, shall be paid from the Tax Relief and Refund Account to the taxpayer.",
    "(b) For purposes of this section, the following definitions shall apply:",
    "(1) “Annual refundable credit amount” means 20 percent of the credit amount for the taxable year.",
    "(2) (A) “Credit amount” means the amount of the qualified credits that would have otherwise been available to reduce net tax in the taxable year of the election but for the limitation under Section 17039.4.",
    "(B) In the case of a pass-thru entity, the “credit amount” refers to the pro rata share or distributive share of the credit passed through to the partner or shareholder of the qualified taxpayer. For purposes of this subparagraph, the term “pass-thru entity” means any partnership, “S” corporation, or limited liability company treated as a partnership.",
    "(C) In the case of an assigned credit, the “credit amount” refers to the credit amount that was assigned to the taxpayer.",
    "(D) In the case of taxpayers required to be included in a combined report under Section 25101 or 25110, or taxpayers authorized to be included in a combined report under Section 25101.15, the “credit amount” refers to the credit amount of all members of the combined report.",
    "(3) “Qualified credits” means the credits subject to the limitation under Section 17039.4.",
    "(4) “Refundable period” means the first five consecutive taxable years beginning the third taxable year after the taxable year that the taxpayer makes an election under this section.",
    "(c) No portion of the annual refundable credit amount can be assigned to another taxpayer.",
    "(d) The following shall apply for purposes of the election pursuant to this section:",
    "(1) The taxpayer may make an election for each taxable year beginning on or after January 1, 2024, and before January 1, 2030.",
    "(2) Each election shall be irrevocable and shall be made on an original, timely filed return required under Part 10.2 (commencing with Section 18401) for the taxable year that the election is made in the form and manner as prescribed by the Franchise Tax Board.",
    "(e) (1) Any adjustment of an annual refundable credit amount shall be treated as a mathematical error appearing on the return. This includes, but is not limited to, all of the following:",
    "(A) A valid election as required under this section was not made.",
    "(B) The Franchise Tax Board determines that credit amount overstatements in any taxable year resulted in an overstatement in any carryover amount or an overstatement of any refundable credit amount.",
    "(C) The Franchise Tax Board determines that the credit amount was overstated as a result of any subsequent adjustment in the amount of net tax, including, but not limited to, an audit adjustment or claim for refund.",
    "(2) Any amount of tax due resulting from such disallowance may be assessed by the Franchise Tax Board in the same manner as provided by Section 19051.",
    "(f) (1) The Franchise Tax Board may prescribe regulations necessary or appropriate to carry out the purposes of this section.",
    "(2) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any rule, guideline, or procedure prescribed by the Franchise Tax Board pursuant to this section.",
    "(g) This section shall remain in effect only until December 1, 2037, and as of that date is repealed."]
  -- CA:23036.5@RTC23036.5.20262331
  | .tax23036z5 =>
    ["(a) (1) For taxable years beginning on or after January 1, 2024, and before January 1, 2030, a taxpayer may make an election to receive an annual refundable credit amount of qualified credits for each taxable year to be allowed pursuant to paragraph (2).",
    "(2) In each taxable year of the refundable period, the annual refundable credit amount shall be allowed as a credit against the “tax” computed under this part for the taxable year, and the excess, if any, shall be credited against other amounts due, if any, and the balance, if any, shall be paid from the Tax Relief and Refund Account to the taxpayer.",
    "(b) For purposes of this section, the following definitions shall apply:",
    "(1) “Annual refundable credit amount” means 20 percent of the credit amount for the taxable year.",
    "(2) (A) “Credit amount” means the amount of the qualified credits that would have otherwise been available to reduce net tax in the taxable year of the election but for the limitation under Section 23036.4.",
    "(B) In the case of a pass-thru entity, the “credit amount” refers to the pro rata share or distributive share of the credit passed through to the partner or shareholder of the qualified taxpayer. For purposes of this subparagraph, the term “pass-thru entity” means any partnership, “S” corporation, or limited liability company treated as a partnership.",
    "(C) In the case of an assigned credit, the “credit amount” refers to the credit amount that was assigned to the taxpayer.",
    "(D) In the case of taxpayers required to be included in a combined report under Section 25101 or 25110, or taxpayers authorized to be included in a combined report under Section 25101.15, the “credit amount” refers to the credit amount of all members of the combined report.",
    "(3) “Qualified credits” means the credits subject to the limitation under Section 23036.4.",
    "(4) “Refundable period” means the first five consecutive taxable years beginning the third taxable year after the taxable year that the taxpayer makes an election under this section.",
    "(c) No portion of the annual refundable credit amount can be assigned to another taxpayer.",
    "(d) The following shall apply for purposes of the election pursuant to this section:",
    "(1) The taxpayer may make an election for each taxable year beginning on or after January 1, 2024, and before January 1, 2030.",
    "(2) Each election shall be irrevocable and shall be made on an original, timely filed return required under Part 10.2 (commencing with Section 18401) for the taxable year that the election is made in the form and manner as prescribed by the Franchise Tax Board.",
    "(e) (1) Any adjustment of an annual refundable credit amount shall be treated as a mathematical error appearing on the return. This includes, but is not limited to, all of the following:",
    "(A) A valid election as required under this section was not made.",
    "(B) The Franchise Tax Board determines that credit amount overstatements in any taxable year resulted in an overstatement in any carryover amount or an overstatement of any refundable credit amount.",
    "(C) The Franchise Tax Board determines that the credit amount was overstated as a result of any subsequent adjustment in the amount of net tax, including, but not limited to, an audit adjustment or claim for refund.",
    "(2) Any amount of tax due resulting from such disallowance may be assessed by the Franchise Tax Board in the same manner as provided by Section 19051.",
    "(f) (1) The Franchise Tax Board may prescribe regulations necessary or appropriate to carry out the purposes of this section.",
    "(2) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any rule, guideline, or procedure prescribed by the Franchise Tax Board pursuant to this section.",
    "(g) This section shall remain in effect only until December 1, 2037, and as of that date is repealed."]
  -- CA:17039.6@RTC17039.6.20263442
  | .tax17039z6 =>
    ["(a) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, for taxpayers not required to be included in a combined report under Section 25101 or 25110, or taxpayers not authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2030, the total of all business credits otherwise allowable under any provision of Chapter 2 (commencing with Section 17041), including the carryover of any business credit under a former provision of that chapter, for the taxable year shall not reduce the “net tax,” as defined in Section 17039, by more than 70 percent or five million dollars ($5,000,000), whichever is greater.",
    "(b) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, for taxpayers required to be included in a combined report under Section 25101 or 25110, or taxpayers authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2030, the total of all business credits otherwise allowable under any provision of Chapter 2 (commencing with Section 17041), including the carryover of any business credit under a former provision of that chapter, by all members of the combined report shall not reduce the aggregate amount of “tax,” as defined in Section 23036, of all members of the combined report by more than 70 percent or five million dollars ($5,000,000), whichever is greater.",
    "(c) For purposes of this section, “business credit” means a credit allowable under any provision of Chapter 2 (commencing with Section 17041) other than the following credits:",
    "(1) The credit allowed by Section 17052 (relating to credit for earned income).",
    "(2) The credit allowed by Section 17052.1 (relating to credit for young child).",
    "(3) The credit allowed by Section 17052.2 (relating to credit for foster youth).",
    "(4) The credit allowed by Section 17052.6 (relating to credit for household and dependent care).",
    "(5) The credit allowed by Section 17052.10 or 17052.11 (relating to the elective tax under the Small Business Relief Act).",
    "(6) The credit allowed by Section 17052.25 (relating to credit for adoption costs).",
    "(7) The credit allowed by Section 17053.5 (relating to renter’s tax credit).",
    "(8) The credit allowed by Section 17054 (relating to credit for personal exemption).",
    "(9) The credit allowed by Section 17054.5 (relating to credit for qualified joint custody head of household and a qualified taxpayer with a dependent parent).",
    "(10) The credit allowed by Section 17054.7 (relating to credit for qualified senior head of household).",
    "(11) The credit allowed by Section 17058 (relating to credit for low-income housing).",
    "(12) The credit allowed by Section 17061 (relating to refunds pursuant to the Unemployment Insurance Code).",
    "(d) Any amounts included in an election pursuant to Section 6902.5, relating to an irrevocable election to apply credit amounts under Section 17053.85, 17053.95, 17053.98, 17053.98.1, 23685, 23695, 23698, or 23698.1 against qualified sales and use tax, as defined in Section 6902.5, are not included in the limitation set forth in subdivision (a) or (b).",
    "(e) Any annual refundable credit amount included in an election pursuant to Section 17039.5 is not included in the limitation set forth in subdivision (a) or (b).",
    "(f) If an election is made pursuant to subdivision (k) of Section 17053.98.1, both the credit allowed against the “net tax” under clause (i) of subparagraph (A) of paragraph (3) of subdivision (k) of Section 17053.98.1 and the annual refundable amount calculated under subdivision (k) of Section 17053.98.1 shall not be included in the limitation set forth in subdivisions (a) and (b) of this section.",
    "(g) Any credit, or portion thereof, sold pursuant to paragraph (1) of subdivision (c) of Section 17053.95, 17053.98, or 17053.98.1, paragraph (3) of subdivision (c) of Section 23695 or 23698, or paragraph (2) of subdivision (c) of Section 23698.1, is not included in the limitation set forth in subdivision (a) or (b).",
    "(h) The amount of any credit otherwise allowable for the taxable year under Section 17039 that is not allowed due to application of this section shall remain a credit carryover amount under this part.",
    "(i) Notwithstanding anything to the contrary in this part or Part 10.2 (commencing with Section 18401), the credits listed in subdivision (c) shall be applied after any business credits, as limited by subdivision (a) or (b), are applied.",
    "(j) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code does not apply to any standard, criterion, procedure, determination, rule, notice, or guideline established or issued by the Franchise Tax Board pursuant to this section."]
  -- CA:23036.6@RTC23036.6.20263447
  | .tax23036z6 =>
    ["(a) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, except as provided in subdivision (d), for taxpayers not required to be included in a combined report under Section 25101 or 25110, or taxpayers not authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2030, the total of all credits otherwise allowable under any provision of Chapter 3.5 (commencing with Section 23608), including the carryover of any credit under a former provision of that chapter, for the taxable year shall not reduce the “tax,” as defined in Section 23036, by more than 70 percent or five million dollars ($5,000,000), whichever is greater.",
    "(b) Notwithstanding any provision of this part or Part 10.2 (commencing with Section 18401) to the contrary, except as provided in subdivision (d), for taxpayers required to be included in a combined report under Section 25101 or 25110, or taxpayers authorized to be included in a combined report under Section 25101.15, for each taxable year beginning on or after January 1, 2030, the total of all credits otherwise allowable under any provision of Chapter 3.5 (commencing with Section 23608), including the carryover of any credit under a former provision of that chapter, by all members of the combined report shall not reduce the aggregate amount of “tax,” as defined in Section 23036, of all members of the combined report by more than 70 percent or five million dollars ($5,000,000), whichever is greater.",
    "(c) Any amounts included in an election pursuant to Section 6902.5, relating to an irrevocable election to apply credit amounts under Section 17053.85, 17053.95, 17053.98, 17053.98.1, 23685, 23695, 23698, or 23698.1 against qualified sales and use tax, as defined in Section 6902.5, are not included in the limitation set forth in subdivision (a) or (b).",
    "(d) The limitation under subdivision (a) or (b) shall not apply to the credit allowed by Section 23610.5 (relating to credit for low-income housing).",
    "(e) Any annual refundable credit amount included in an election pursuant to Section 23036.5 is not included in the limitation set forth in subdivision (a) or (b).",
    "(f) If an election is made pursuant to subdivision (k) of Section 23698.1, both the credit allowed against the “tax” under clause (i) of subparagraph (A) of paragraph (3) of subdivision (k) of Section 23698.1 and the annual refundable amount calculated under subdivision (k) of Section 23698.1 shall not be included in the limitation set forth in subdivisions (a) and (b) of this section.",
    "(g) Any credit, or portion thereof, sold pursuant to paragraph (1) of subdivision (c) of Section 17053.95, 17053.98, or 17053.98.1, paragraph (3) of subdivision (c) of Section 23695 or 23698, or paragraph (2) of subdivision (c) of Section 23698.1, is not included in the limitation set forth in subdivision (a) or (b).",
    "(h) The amount of any credit otherwise allowable for the taxable year under Section 23036 that is not allowed due to the application of this section shall remain a credit carryover amount under this part.",
    "(i) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code does not apply to any standard, criterion, procedure, determination, rule, notice, or guideline established or issued by the Franchise Tax Board pursuant to this section."]
end TaxLaw.CorporateEarningsRpiiCoverageLaw
