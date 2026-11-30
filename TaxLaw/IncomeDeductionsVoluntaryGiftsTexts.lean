import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.IncomeDeductionsVoluntaryGiftsLaw
open Lean

inductive Code where
  | stateElection449
  | stateElection448
  | stateElection438
  | stateElection403
  | stateElection424
  | stateElection439
  | stateElection401
  | stateElection400
  | stateElection405
  | stateElection406
  | stateElection408
  | stateElection407
  | stateElection445
  | stateElection413
  | stateElection447
  | stateElection422
  | stateElection423
  | stateElection431
  | stateAccount449
  | stateAccount448
  | stateAccount438
  | stateAccount403
  | stateAccount424
  | stateAccount439
  | stateAccount401
  | stateAccount400
  | stateAccount405
  | stateAccount406
  | stateAccount408
  | stateAccount407
  | stateAccount445
  | stateAccount413
  | stateAccount447
  | stateAccount422
  | stateAccount423
  | stateAccount431
  | stateProgram449
  | stateProgram448
  | stateProgram438
  | stateProgram424
  | stateProgram439
  | stateProgram401
  | stateProgram405
  | stateProgram406
  | stateProgram408
  | stateProgram407
  | stateProgram445
  | stateProgram413
  | stateProgram447
  | stateProgram422
  | stateProgram423
  | stateProgram431
  | stateExpires449
  | stateExpires448
  | stateExpires438
  | stateExpires403
  | stateExpires424
  | stateExpires439
  | stateExpires401
  | stateExpires405
  | stateExpires406
  | stateExpires408
  | stateExpires407
  | stateExpires445
  | stateExpires413
  | stateExpires447
  | stateExpires422
  | stateExpires423
  | stateExpires431
  | fund18743
  | fund18761
  | fund18762
  | fund18773
  | fund18791
  | fund18792
  | fund18854
  | fund18871
  | fund18872
  | fund18873
  | fund18874
  | fund18881
  | ballot6096
  | homeUse280A
  | subsidiary176
  | leaseTerm178
  | damage186
  | mineClaims192
  | withdraw194A
  | political276
  | terminal281
  | sulfur179B
  | refinery179C
  | building179D
  | safety179E
  | production181
  | california17201_4
  | california17257
  | california17257_2
  | california17257_4
  | california17201_5
  | rent467
  | tenant470
  | method471
  | stock472
  | restore473
  | index474
  | state24688
  | state24694
  | state24701
  | state24708
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .stateElection449 => "18700"
  | .stateElection448 => "18720"
  | .stateElection438 => "18730"
  | .stateElection403 => "18741"
  | .stateElection424 => "18745"
  | .stateElection439 => "18749"
  | .stateElection401 => "18763"
  | .stateElection400 => "18771"
  | .stateElection405 => "18793"
  | .stateElection406 => "18801"
  | .stateElection408 => "18805"
  | .stateElection407 => "18851"
  | .stateElection445 => "18857"
  | .stateElection413 => "18861"
  | .stateElection447 => "18882"
  | .stateElection422 => "18895"
  | .stateElection423 => "18900.1"
  | .stateElection431 => "18901.9"
  | .stateAccount449 => "18701"
  | .stateAccount448 => "18721"
  | .stateAccount438 => "18731"
  | .stateAccount403 => "18742"
  | .stateAccount424 => "18746"
  | .stateAccount439 => "18749.1"
  | .stateAccount401 => "18764"
  | .stateAccount400 => "18772"
  | .stateAccount405 => "18794"
  | .stateAccount406 => "18802"
  | .stateAccount408 => "18806"
  | .stateAccount407 => "18852"
  | .stateAccount445 => "18857.1"
  | .stateAccount413 => "18862"
  | .stateAccount447 => "18883"
  | .stateAccount422 => "18896"
  | .stateAccount423 => "18900.2"
  | .stateAccount431 => "18901.9.1"
  | .stateProgram449 => "18702"
  | .stateProgram448 => "18722"
  | .stateProgram438 => "18732"
  | .stateProgram424 => "18747"
  | .stateProgram439 => "18749.2"
  | .stateProgram401 => "18765"
  | .stateProgram405 => "18795"
  | .stateProgram406 => "18803"
  | .stateProgram408 => "18807"
  | .stateProgram407 => "18853"
  | .stateProgram445 => "18857.2"
  | .stateProgram413 => "18863"
  | .stateProgram447 => "18884"
  | .stateProgram422 => "18897"
  | .stateProgram423 => "18900.3"
  | .stateProgram431 => "18901.9.2"
  | .stateExpires449 => "18703"
  | .stateExpires448 => "18723"
  | .stateExpires438 => "18733"
  | .stateExpires403 => "18744"
  | .stateExpires424 => "18748"
  | .stateExpires439 => "18749.3"
  | .stateExpires401 => "18766"
  | .stateExpires405 => "18796"
  | .stateExpires406 => "18804"
  | .stateExpires408 => "18808"
  | .stateExpires407 => "18855"
  | .stateExpires445 => "18857.3"
  | .stateExpires413 => "18864"
  | .stateExpires447 => "18885"
  | .stateExpires422 => "18898"
  | .stateExpires423 => "18900.4"
  | .stateExpires431 => "18901.9.3"
  | .fund18743 => "18743"
  | .fund18761 => "18761"
  | .fund18762 => "18762"
  | .fund18773 => "18773"
  | .fund18791 => "18791"
  | .fund18792 => "18792"
  | .fund18854 => "18854"
  | .fund18871 => "18871"
  | .fund18872 => "18872"
  | .fund18873 => "18873"
  | .fund18874 => "18874"
  | .fund18881 => "18881"
  | .ballot6096 => "US:6096"
  | .homeUse280A => "US:280A"
  | .subsidiary176 => "US:176"
  | .leaseTerm178 => "US:178"
  | .damage186 => "US:186"
  | .mineClaims192 => "US:192"
  | .withdraw194A => "US:194A"
  | .political276 => "US:276"
  | .terminal281 => "US:281"
  | .sulfur179B => "US:179B"
  | .refinery179C => "US:179C"
  | .building179D => "US:179D"
  | .safety179E => "US:179E"
  | .production181 => "US:181"
  | .california17201_4 => "17201.4"
  | .california17257 => "17257"
  | .california17257_2 => "17257.2"
  | .california17257_4 => "17257.4"
  | .california17201_5 => "17201.5"
  | .rent467 => "US:467"
  | .tenant470 => "US:470"
  | .method471 => "US:471"
  | .stock472 => "US:472"
  | .restore473 => "US:473"
  | .index474 => "US:474"
  | .state24688 => "24688"
  | .state24694 => "24694"
  | .state24701 => "24701"
  | .state24708 => "24708"

def Code.words : Code → List String
  -- CA:18700@RTC18700.2025992
  | .stateElection449 =>
    ["(a) An individual may designate on the tax return that a contribution in excess of the tax liability, if any, be made to the Parkinson’s Disease Research Voluntary Tax Contribution Fund, established by Section 18701. That designation is to be used as a voluntary checkoff on the tax return.",
    "(b) The contributions shall be in full dollar amounts and may be made individually by each signatory on a joint return.",
    "(c) A designation shall be made for any taxable year on the original return for that taxable year, and once made is irrevocable. If payments and credits reported on the return, together with any other credits associated with the taxpayer’s account, do not exceed the taxpayer’s liability, the return shall be treated as though no designation has been made. If no designee is specified, the contribution shall be transferred to the General Fund, after reimbursement of the direct actual costs of the Franchise Tax Board for the collection and administration of funds under this article.",
    "(d) If an individual designates a contribution to more than one account or fund listed on the tax return, and the amount available for designation is insufficient to satisfy the total amount designated, the contribution shall be allocated among the designees on a pro rata basis.",
    "(e) When another voluntary contribution designation is removed from the tax return, or as soon as space is available, whichever occurs first, the Franchise Tax Board shall revise the form of the tax return to include a space labeled the “Parkinson’s Disease Research Voluntary Tax Contribution Fund” to allow for the designation provided. The form shall include in the instruction information that the contribution may be in the amount of one dollar ($1) or more and that the contribution shall be used to support the Richard Paul Hemann Parkinson’s Disease Program established pursuant to Chapter 1.6 (commencing with Section 103870) of Part 2 of Division 102 of the Health and Safety Code.",
    "(f) A deduction shall be allowed under Article 6 (commencing with Section 17201) of Chapter 3 of Part 10 for any contribution made pursuant to subdivision (a)."]
  -- CA:18720@RTC18720.2025632
  | .stateElection448 =>
    ["(a) Any individual may designate on the tax return that a contribution in excess of the tax liability, if any, be made to the California Pediatric Cancer Research Voluntary Tax Contribution Fund, established pursuant to Section 18721. That designation is to be used as a voluntary checkoff on the tax return.",
    "(b) The contributions shall be in full dollar amounts and may be made individually by each signatory on a joint return.",
    "(c) A designation under subdivision (a) shall be made for any taxable year on the original return for that taxable year, and once made shall be irrevocable. In the event that payments and credits reported on the return, together with any other credits associated with the taxpayer’s account, do not exceed the taxpayer’s liability, the return shall be treated as though no designation has been made.",
    "(d) In the event a taxpayer designates a contribution to more than one account or fund listed on the tax return, and the amount available for designation is insufficient to satisfy the total amount designated, the contribution shall be allocated among the designees on a pro rata basis.",
    "(e) When another voluntary contribution designation is removed from the tax return, or as soon as space is available, whichever occurs first, the Franchise Tax Board shall revise the forms of the return to include a space labeled the “California Pediatric Cancer Research Voluntary Tax Contribution Fund” to allow for the designation permitted under subdivision (a). The forms shall also include in the instructions information that the contribution may be in the amount of one dollar ($1) or more and that the contribution shall be used to support research relating to the cure, screening, and treatment of pediatric cancers.",
    "(f) A deduction shall be allowed under Article 6 (commencing with Section 17201) of Chapter 3 of Part 10 for any contribution made pursuant to subdivision (a)."]
  -- CA:18730@RTC18730.2023891
  | .stateElection438 =>
    ["(a) Any individual may designate on the tax return that a contribution in excess of the tax liability, if any, be made to the California Senior Citizen Advocacy Voluntary Tax Contribution Fund established by Section 18731 to be used to conduct the sessions of the California Senior Legislature and to support its ongoing activities on behalf of older persons.",
    "(b) The contribution shall be in full dollar amounts and may be made individually by each signatory on the joint return.",
    "(c) A designation under subdivision (a) shall be made for any taxable year on the original return for that taxable year, and once made shall be irrevocable. If payments and credits reported on the return, together with any other credits associated with the individual’s account, do not exceed the individual’s tax liability, the return shall be treated as though no designation has been made.",
    "(d) The Franchise Tax Board shall revise the form of the return for taxable years 2017 to 2030, inclusive, to include a space labeled “California Senior Citizen Advocacy Voluntary Tax Contribution Fund” to allow for the designation permitted under subdivision (a). The form shall also include in the instructions information that the contribution may be in the amount of one dollar ($1) or more and that the contribution shall be used to conduct the sessions of the California Senior Legislature and to support its ongoing activities on behalf of older persons.",
    "(e) A deduction shall be allowed under Article 6 (commencing with Section 17201) of Chapter 3 of Part 10 for any contribution made pursuant to subdivision (a)."]
  -- CA:18741@RTC18741.20175042
  | .stateElection403 =>
    ["(a) Any individual may designate on the tax return, under the space labeled “Rare and Endangered Species Preservation Voluntary Tax Contribution Program,” that a contribution in excess of the tax liability, if any, be made to the Endangered and Rare Fish, Wildlife, and Plant Species Conservation and Enhancement Account established in the Fish and Game Preservation Fund pursuant to Section 1770 of the Fish and Game Code.",
    "(b) The contribution shall be in full dollar amounts and may be made individually by each signatory on a joint return.",
    "(c) A designation under subdivision (a) shall be made for any taxable year on the original return for that taxable year, and once made shall be irrevocable.",
    "(d) The Franchise Tax Board shall revise the form of the return to include a space labeled “Rare and Endangered Species Preservation Voluntary Tax Contribution Program” to allow for the designation permitted under subdivision (a).",
    "(e) A deduction shall be allowed under Article 6 (commencing with Section 17201) of Chapter 3 of Part 10 for any contribution made pursuant to subdivision (a)."]
  -- CA:18745@RTC18745.20175191
  | .stateElection424 =>
    ["(a) An individual may designate on the tax return, under the space titled “Protect Our Coast and Oceans Voluntary Tax Contribution Fund,” that a contribution in excess of tax liability, if any, be made to the California Beach and Coastal Enhancement Account established by paragraph (1) of subdivision (c) of Section 5067 of the Vehicle Code. That designation is to be used as a voluntary contribution on the tax return.",
    "(b) A contribution shall be in full dollar amounts and may be made individually by each signatory on a joint return.",
    "(c) A designation made under subdivision (a) shall be made for any taxable year on the original return for that taxable year, and once made shall be irrevocable. In the event that payments and credits reported on the return, together with any other credits associated with the individual’s account, do not exceed the individual’s tax liability, if any, the return shall be treated as though no designation had been made.",
    "(d) The Franchise Tax Board shall revise the form of the return to include a space labeled the “Protect Our Coast and Oceans Voluntary Tax Contribution Fund” to allow for the designation permitted under subdivision (a). The form shall also include in the instructions information that the contribution may be in the amount of one dollar ($1) or more and that the contribution shall be used for grants and programs that preserve, protect, or enhance coastal resources and promote coastal and marine educational activities for underserved communities.",
    "(e) A deduction shall be allowed under Article 6 (commencing with Section 17201) of Chapter 3 of Part 10 for any contribution made pursuant to subdivision (a)."]
  -- CA:18749@RTC18749.20243605
  | .stateElection439 =>
    ["(a) An individual may designate on the tax return that a contribution in excess of the tax liability, if any, be made to the Native California Wildlife Rehabilitation Voluntary Tax Contribution Fund, established by Section 18749.1. That designation is to be used as a voluntary checkoff on the tax return.",
    "(b) The contributions shall be in full dollar amounts and may be made individually by each signatory on a joint return.",
    "(c) A designation shall be made for any taxable year on the original return for that taxable year, and once made is irrevocable. If payments and credits reported on the return, together with any other credits associated with the taxpayer’s account, do not exceed the taxpayer’s liability, the return shall be treated as though no designation has been made. If no designee is specified, the contribution shall be transferred to the General Fund, after reimbursement of the direct actual costs of the Franchise Tax Board for the collection and administration of funds under this article.",
    "(d) If an individual designates a contribution to more than one account or fund listed on the tax return, and the amount available for designation is insufficient to satisfy the total amount designated, the contribution shall be allocated among the designees on a pro rata basis.",
    "(e) When another voluntary contribution designation is removed from the tax return, or as soon as space is available, whichever occurs first, the Franchise Tax Board shall revise the form of the tax return to include a space labeled the “Native California Wildlife Rehabilitation Voluntary Tax Contribution Fund” to allow for the designation provided. The form shall include in the instruction information that the contribution may be in the amount of one dollar ($1) or more and that the contribution shall be used to support the rehabilitation of injured, sick, or orphaned native wildlife and for wildlife conservation education.",
    "(f) A deduction shall be allowed under Article 6 (commencing with Section 17201) of Chapter 3 of Part 10 for any contribution made pursuant to subdivision (a)."]
  -- CA:18763@RTC18763.20182992
  | .stateElection401 =>
    ["(a) An individual may designate on the tax return that a contribution in excess of the tax liability, if any, be made to the California Alzheimer’s Disease and Related Dementia Research Voluntary Tax Contribution Fund, that is established by Section 18764.",
    "(b) The contributions shall be in full dollar amounts and may be made individually by each signatory on the joint return.",
    "(c) A designation under subdivision (a) shall be made for any taxable year on the individual return for that taxable year, and once made shall be irrevocable. In the event that payments and credits reported on the return, together with any other credits associated with the individual’s account, do not exceed the individual’s tax liability, the return shall be treated as though no designation has been made.",
    "(d) The Franchise Tax Board shall revise the forms of the return to include a space labeled the “Alzheimer’s Disease and Related Dementia Voluntary Tax Contribution Fund” to allow for the designation permitted under subdivision (a). The forms shall also include in the instructions information that the contribution may be in the amount of one dollar ($1) or more and that the contribution shall be used to conduct research relating to the cure and treatment of Alzheimer’s disease.",
    "(e) A deduction shall be allowed under Article 6 (commencing with Section 17201) of Chapter 3 of Part 10 for any contribution made pursuant to subdivision (a)."]
  -- CA:18771@RTC18771.19933126
  | .stateElection400 =>
    ["(a) Any individual who is allowed the credit under subdivision (c) of Section 17054 may designate on the tax return that a contribution is being made in an amount not to exceed the amount of the credit, without regard to Section 17054.1, which is to be paid to the California Seniors Special Fund.",
    "(b) The contribution may be made individually by each eligible signatory on the joint return who is allowed the credit under subdivision (c) of Section 17054.",
    "(c) The individual’s return shall be treated as if no designation is made under this article if either of the following apply:",
    "(1) The credit allowed by subdivision (c) of Section 17054 reported on the return is insufficient to cover the amount of the contribution.",
    "(2) Payments and credits reported on the return, together with any other credits associated with the taxpayer’s return are insufficient to cover the amount of tax owed plus the contribution.",
    "(d) A designation under subdivision (a) shall be made for any taxable year on the initial return for that taxable year, and once made shall be irrevocable.",
    "(e) The Franchise Tax Board shall revise the forms of the return to allow for the designation permitted under subdivision (a).",
    "(f) A deduction shall be allowed under Article 6 (commencing with Section 17201) of Chapter 3 of Part 10 for any contribution made pursuant to subdivision (a)."]
  -- CA:18793@RTC18793.20174271
  | .stateElection405 =>
    ["(a) Any individual may designate on the tax return that a contribution in excess of the tax liability, if any, be made to the California Breast Cancer Research Voluntary Tax Contribution Fund, which is established by Section 18794. This designation is to be used as a voluntary contribution on the tax return.",
    "(b) The contributions shall be in full dollar amounts and may be made individually by each signatory on the joint return.",
    "(c) A designation shall be made for any taxable year on the original return for that taxable year, and once made shall be irrevocable. In the event that payments and credits reported on the return, together with any other credits associated with the individual’s account, do not exceed the individual’s liability, the return shall be treated as though no designation has been made.",
    "(d) The Franchise Tax Board shall revise the forms of the return to include a space labeled the “California Breast Cancer Research Voluntary Tax Contribution Fund” to allow for the designation permitted. The forms shall also include in the instructions information that the contribution may be in the amount of one dollar ($1) or more and that the contribution shall be used to conduct research relating to the cure, screening, and treatment of breast cancer.",
    "(e) A deduction shall be allowed under Article 6 (commencing with Section 17201) of Chapter 3 of Part 10 for any contribution made pursuant to subdivision (a)."]
  -- CA:18801@RTC18801.20201733
  | .stateElection406 =>
    ["(a) Any individual may designate on the tax return that a contribution in excess of the tax liability, if any, be made to the California Firefighters’ Memorial Voluntary Tax Contribution Fund, which is established by Section 18802. That designation is to be used as a voluntary checkoff on the tax return.",
    "(b) The contributions shall be in full dollar amounts and may be made individually by each signatory on the joint return.",
    "(c) A designation shall be made for any taxable year on the initial return for that taxable year, and once made shall be irrevocable. In the event that payments and credits reported on the return, together with any other credits associated with the taxpayer’s account, do not exceed the taxpayer’s liability, the return shall be treated as though no designation has been made. In the event that no designee is specified, the contribution shall be transferred to the General Fund, after reimbursement of the direct actual costs of the Franchise Tax Board for the collection and the administration of funds under this article.",
    "(d) In the event a taxpayer designates a contribution to more than one account or fund listed on the tax return, and the amount available for designation is insufficient to satisfy the total amount designated, the contribution shall be allocated among the designees on a pro rata basis.",
    "(e) The Franchise Tax Board shall revise the forms of the return to include a space labeled the “California Firefighters’ Memorial Voluntary Tax Contribution Fund” to allow for the designation permitted. The forms shall also include in the instructions information that the contribution may be in the amount of one dollar ($1) or more and that the contribution shall be used to construct and maintain a memorial to California firefighters on the grounds of the State Capitol.",
    "(f) A deduction shall be allowed under Article 6 (commencing with Section 17201) of Chapter 3 of Part 10 for any contribution made pursuant to subdivision (a)."]
  -- CA:18805@RTC18805.20201738
  | .stateElection408 =>
    ["(a) A taxpayer may designate on the tax return that a contribution in excess of the tax liability, if any, be made to the California Peace Officer Memorial Foundation Voluntary Tax Contribution Fund, which is established by Section 18806. That designation is to be used as a voluntary checkoff on the tax return.",
    "(b) The contributions shall be in full dollar amounts and may be made individually by each signatory on the joint return.",
    "(c) A designation shall be made for any taxable year on the initial return for that taxable year, and once made shall be irrevocable. In the event that payments and credits reported on the return, together with any other credits associated with the taxpayer’s account, do not exceed the taxpayer’s liability, the return shall be treated as though no designation has been made. In the event that no designee is specified, the contribution shall be transferred to the General Fund, after reimbursement of the direct actual costs of the Franchise Tax Board for the collection and the administration of funds under this article.",
    "(d) In the event a taxpayer designates a contribution to more than one account or fund listed on the tax return, and the amount available for designation is insufficient to satisfy the total amount designated, the contribution shall be allocated among the designees on a pro rata basis.",
    "(e) The Franchise Tax Board shall revise the forms of the return to include a space labeled the “California Peace Officer Memorial Foundation Voluntary Tax Contribution Fund” to allow for the designation permitted. The forms shall also include in the instructions information that the contribution may be in the amount of one dollar ($1) or more and that the contribution shall be used to build and maintain the California Peace Officers’ Memorial in Sacramento, California, and for activities performed by the California Peace Officers Memorial Foundation, Inc. in support of families of slain peace officers.",
    "(f) A deduction shall be allowed under Article 6 (commencing with Section 17201) of Chapter 3 for any contribution made pursuant to subdivision (a)."]
  -- CA:18851@RTC18851.20177232
  | .stateElection407 =>
    ["(a) An individual may designate on the tax return that a contribution in excess of the tax liability, if any, be made to the Emergency Food for Families Voluntary Tax Contribution Fund, which is established by Section 18852. That designation is to be used as a voluntary checkoff on the tax return.",
    "(b) The contributions shall be in full dollar amounts and may be made individually by each signatory on a joint return.",
    "(c) A designation shall be made for any taxable year on the original return for that taxable year and once made is irrevocable. If payments and credits reported on the return, together with any other credits associated with the taxpayer’s account do not exceed the taxpayer’s liability, the return shall be treated as though no designation has been made.",
    "(d) The Franchise Tax Board shall revise the form of the return to include a space labeled the “Emergency Food for Families Voluntary Tax Contribution Fund” to allow for the designation permitted. The form shall also include in the instructions information that the contribution may be in the amount of one dollar ($1) or more and that the contribution shall be used for the Emergency Food Assistance Program.",
    "(e) A deduction shall be allowed under Article 6 (commencing with Section 17201) of Chapter 3 of Part 10 for any contribution made pursuant to subdivision (a)."]
  -- CA:18857@RTC18857.2021611
  | .stateElection445 =>
    ["(a) An individual may designate on the tax return that a contribution in excess of the personal income tax liability, if any, be made to the Mental Health Crisis Prevention Voluntary Tax Contribution Fund, which is established by Section 18857.1. That designation is to be used as a voluntary contribution on the tax return.",
    "(b) The contributions shall be in full dollar amounts and may be made individually by each signatory on a joint return.",
    "(c) A designation shall be made for any taxable year on the original return for that taxable year and once made is irrevocable. If payments and credits reported on the return, together with any other credits associated with the taxpayer’s account, do not exceed the taxpayer’s liability, the return shall be treated as though no designation has been made.",
    "(d) The Franchise Tax Board shall revise the form of the return to include a space labeled the “Mental Health Crisis Prevention Voluntary Tax Contribution Fund” to allow for the designation permitted. The form shall also include in the instructions information that the contribution may be in the amount of one dollar ($1) or more and that the contribution shall be used to fund the Crisis Intervention Team program that trains peace officers to assist, and engage safely with, persons living with mental illness.",
    "(e) A deduction shall be allowed under Article 6 (commencing with Section 17201) of Chapter 3 of Part 10 for any contribution made pursuant to subdivision (a).",
    "(f) Notwithstanding any other law, a voluntary contribution designation for the Mental Health Crisis Prevention Voluntary Tax Contribution Fund shall not be added on the return until another voluntary contribution designation is removed or space is available, whichever occurs first."]
  -- CA:18861@RTC18861.20174275
  | .stateElection413 =>
    ["(a) Any individual may designate on the tax return that a contribution in excess of the tax liability, if any, be made to the California Cancer Research Voluntary Tax Contribution Fund, pursuant to Section 18862. This designation is to be used as a voluntary contribution on the tax return.",
    "(b) The contributions shall be in full dollar amounts and may be made individually by each signatory on a joint return.",
    "(c) A designation under subdivision (a) shall be made for any taxable year on the original return for that taxable year, and once made shall be irrevocable. In the event that payments and credits reported on the return, together with any other credits associated with the individual’s account, do not exceed the individual’s liability, the return shall be treated as though no designation has been made.",
    "(d) If an individual designates a contribution to more than one account or fund listed on the tax return, and the amount available is insufficient to satisfy the total amount designated, the contribution shall be allocated among the designees on a pro rata basis.",
    "(e) The Franchise Tax Board shall revise the forms of the return to include a space labeled the “California Cancer Research Voluntary Tax Contribution Fund” to allow for the designation permitted under subdivision (a). The forms shall also include in the instructions information that the contribution may be in the amount of one dollar ($1) or more and that the contribution shall be used to conduct research relating to the causes, detection, and prevention of cancer, to expand community-based education on cancer, and to provide prevention and awareness activities for communities that are disproportionately at risk or afflicted by cancer.",
    "(f) A deduction shall be allowed under Article 6 (commencing with Section 17201) of Chapter 3 of Part 10 for any contribution made pursuant to subdivision (a)."]
  -- CA:18882@RTC18882.20232651
  | .stateElection447 =>
    ["(a) For taxable years beginning on or after January 1, 2024, and before January 1, 2031, an individual may designate on the tax return that a contribution in excess of the personal income tax liability, if any, be made to the California ALS Research Network Voluntary Tax Contribution Fund established in Section 18883. That designation is to be used as a voluntary contribution on the tax return.",
    "(b) The contributions shall be in full dollar amounts and may be made individually by each signatory on a joint return.",
    "(c) A designation shall be made for any taxable year on the original return for that taxable year and once made is irrevocable. If payments and credits reported on the return, together with any other credits associated with the taxpayer’s account, do not exceed the taxpayer’s liability, the return shall be treated as though no designation has been made.",
    "(d) The Franchise Tax Board shall revise the form of the return to include a space labeled the “California ALS Research Network Voluntary Tax Contribution Fund” to allow for the designation permitted. The form shall also include in the instructions information that the contribution may be in the amount of one dollar ($1) or more and that the contribution shall be used to support the collaboration of clinicians, scientists, and academic and industry research organizations relating to the cure, screening, and treatment of ALS.",
    "(e) A deduction shall be allowed under Article 6 (commencing with Section 17201) of Chapter 3 of Part 10 for any contribution made pursuant to subdivision (a)."]
  -- CA:18895@RTC18895.2021962
  | .stateElection422 =>
    ["(a) An individual may designate on the tax return that a contribution in excess of the tax liability, if any, be made to the School Supplies for Homeless Children Voluntary Tax Contribution Fund established by Section 18896.",
    "(b) The contributions shall be in full dollar amounts and may be made individually by each signatory on a joint return.",
    "(c) A designation under subdivision (a) shall be made for a taxable year on the original return for that taxable year, and once made shall be irrevocable. If payments and credits reported on the return, together with any other credits associated with the individual’s account, do not exceed the individual’s tax liability, the return shall be treated as though no designation has been made.",
    "(d) If an individual designates a contribution to more than one account or fund listed on the tax return, and the amount available is insufficient to satisfy the total amount designated, the contribution shall be allocated among the designees on a pro rata basis.",
    "(e) The Franchise Tax Board shall revise the form of the return to include a space labeled “School Supplies for Homeless Children Voluntary Tax Contribution Fund” to allow for the designation permitted under subdivision (a). The form shall also include in the instructions information that the contribution may be in the amount of one dollar ($1) or more and that the contribution shall be used to provide school supplies for homeless children.",
    "(f) Notwithstanding any other law, a voluntary contribution designation for the School Supplies for Homeless Children Voluntary Tax Contribution Fund shall not be added on the tax return until another voluntary contribution designation is removed.",
    "(g) A deduction shall be allowed under Article 6 (commencing with Section 17201) of Chapter 3 of Part 10 for a contribution made pursuant to subdivision (a)."]
  -- CA:18900.1@RTC18900.1.20125334
  | .stateElection423 =>
    ["(a) For taxable years beginning on or after January 1, 2012, the Franchise Tax Board shall revise the individual taxpayer return form to allow an individual to designate a contribution in excess of tax liability, if any, be made to the State Parks Protection Fund established by Section 18900.2.",
    "(b) A contribution shall be in a full dollar amount and may be made individually by each signatory on a joint return.",
    "(c) A designation made under subdivision (a) shall be made for any taxable year on the original return for that taxable year, and once made shall be irrevocable. In the event that payments and credits reported on the return, together with any other credits associated with the taxpayer’s account, do not exceed the taxpayer’s tax liability, if any, the return shall be treated as though no designation had been made. In the event that no designee is specified, the contribution shall, after reimbursement of the direct actual costs of the Franchise Tax Board for the collection and administration of funds under the article, be transferred to the General Fund.",
    "(d) If an individual designates a contribution to more than one account or fund listed on the tax return, and the amount available is insufficient to satisfy the total amount designated, the contribution shall be allocated among the designated accounts on a pro rata basis.",
    "(e) A taxpayer making a designation under subdivision (a) shall be entitled to receive a single state parks day use annual pass from the Department of Parks and Recreation if the price of a single state parks day use annual pass, as determined by the Department of Parks and Recreation, is less than or equal to the amount of the taxpayer’s contribution.",
    "(f) The state parks day use annual pass that an individual is entitled to receive pursuant to this section shall provide the passholder with unlimited day use access to the California state parks that are accessible with a vehicle day use annual pass, as those parks are listed on the Department of Parks and Recreation’s Internet Web site, and shall be valid for one year beginning on the date of issuance.",
    "(g) The Franchise Tax Board shall revise the form of the return to include a space labeled the “State Parks Protection Fund/Parks Pass Purchase” to allow for the designation permitted under subdivision (a). The form shall also include in the instructions information that the contribution may be in the amount of one dollar ($1) or more and that if the contribution amount is equal to or exceeds the price of a single state parks day use annual pass, as determined by the Department of Parks and Recreation, the taxpayer will be entitled to a single state parks day use annual pass from the Department of Parks and Recreation. The instructions shall also include information indicating that the contribution shall be used by the Department of Parks and Recreation to cover the costs of the issuance of state parks day use annual passes to individual taxpayers who made a designation for that purpose pursuant to this section, and for purposes related to the protection and preservation of state parks.",
    "(h) Notwithstanding the provisions of Article 2 (commencing with Section 19542) of Chapter 7, the Franchise Tax Board shall provide necessary information, including the names and addresses of individual taxpayers who contributed to the State Parks Protection Fund, to the Department of Parks and Recreation so that the department may contact the individuals entitled to a state parks day use annual pass under this section and implement a procedure for the distribution of a state parks day use annual pass to those individuals.",
    "(i) A deduction shall be allowed under Article 6 (commencing with Section 17201) of Chapter 3 of Part 10 for any contribution made pursuant to subdivision (a), but only with respect to the amount contributed in excess of the price of the state parks day use annual pass received, if any, pursuant to this section."]
  -- CA:18901.9@RTC18901.9.20242341
  | .stateElection431 =>
    ["(a) An individual may designate on the tax return that a contribution in excess of the tax liability, if any, be made to the Prevention of Animal Homelessness and Cruelty Voluntary Tax Contribution Fund established by Section 18901.9.1. That designation is to be used as a voluntary contribution on the tax return.",
    "(b) The contributions shall be in full dollar amounts and may be made individually by each signatory on a joint return.",
    "(c) A designation under subdivision (a) shall be made for a taxable year on the original return for that taxable year and once made is irrevocable. If payments and credits reported on the return, together with any other credits associated with the taxpayer’s account, do not exceed the taxpayer’s liability, the return shall be treated as though no designation has been made.",
    "(d) When another voluntary contribution designation is removed from the tax return, or as soon as space is available, whichever occurs first, the Franchise Tax Board shall revise the form of the return to include a space labeled the “Prevention of Animal Homelessness and Cruelty Voluntary Tax Contribution Fund” to allow for the designation permitted. The form shall also include in the instructions information that the contribution may be in the amount of one dollar ($1) or more and that the contribution shall be used to fund programs designed to prevent and eliminate cat and dog homelessness, including spay and neuter programs.",
    "(e) A deduction shall be allowed under Article 6 (commencing with Section 17201) of Chapter 3 of Part 10 for any contribution made pursuant to subdivision (a)."]
  -- CA:18701@RTC18701.2025992
  | .stateAccount449 =>
    ["There is hereby established in the State Treasury the Parkinson’s Disease Research Voluntary Tax Contribution Fund to receive contributions made pursuant to Section 18700. The Franchise Tax Board shall notify the Controller of both the amount of money paid by taxpayers in excess of their tax liability and the amount of refund money that taxpayers have designated pursuant to Section 18700 to be transferred to the Parkinson’s Disease Research Voluntary Tax Contribution Fund. The Controller shall transfer from the Personal Income Tax Fund to the Parkinson’s Disease Research Voluntary Tax Contribution Fund an amount not in excess of the sum of the amounts designated by individuals pursuant to Section 18700 for payment into that fund."]
  -- CA:18721@RTC18721.2025632
  | .stateAccount448 =>
    ["There is hereby established in the State Treasury the California Pediatric Cancer Research Voluntary Tax Contribution Fund to receive contributions made pursuant to Section 18720. The Franchise Tax Board shall notify the Controller of both the amount of money paid by taxpayers in excess of their tax liability and the amount of refund money that taxpayers have designated pursuant to Section 18720 to be transferred to the California Pediatric Cancer Research Voluntary Tax Contribution Fund. The Controller shall transfer from the Personal Income Tax Fund to the California Pediatric Cancer Research Voluntary Tax Contribution Fund an amount not in excess of the sum of the amounts designated by individuals pursuant to Section 18720 for payment into that fund."]
  -- CA:18731@RTC18731.20174431
  | .stateAccount438 =>
    ["(a) There is hereby established in the State Treasury the California Senior Citizen Advocacy Voluntary Tax Contribution Fund to receive contributions made pursuant to Section 18730. The Franchise Tax Board shall notify the Controller of both the amount of money paid by taxpayers in excess of their tax liability and the amount of refund money that taxpayers have designated pursuant to Section 18730 to be transferred to the California Senior Citizen Advocacy Voluntary Tax Contribution Fund. The Controller shall transfer from the Personal Income Tax Fund to the California Senior Citizen Advocacy Voluntary Tax Contribution Fund an amount not in excess of the sum of the amounts designated by individuals pursuant to Section 18730 for payment into that fund.",
    "(b) Notwithstanding any other law, the California Senior Citizen Advocacy Voluntary Tax Contribution Fund is the successor fund of the California Senior Legislature Fund. All assets, liabilities, revenues, and expenditures of the California Senior Legislature Fund shall be transferred to, and become a part of, the California Senior Citizen Advocacy Voluntary Tax Contribution Fund, as provided in Section 16346 of the Government Code. Any references in state law to the California Senior Legislature Fund shall be construed to refer to the California Senior Citizen Advocacy Voluntary Tax Contribution Fund."]
  -- CA:18742@RTC18742.20175043
  | .stateAccount403 =>
    ["(a) The Franchise Tax Board shall notify the Controller of both the amount of moneys paid by taxpayers in excess of their tax liability and the amount of refund moneys that taxpayers have designated pursuant to Section 18741 to be transferred to the Endangered and Rare Fish, Wildlife, and Plant Species Conservation and Enhancement Account. The Controller shall transfer from the Personal Income Tax Fund to that account, an amount not in excess of the sum of the amounts reported to the Controller by the Franchise Tax Board that have been designated by individuals pursuant to Section 18741 for payment into that account.",
    "(b) Notwithstanding Section 13340 of the Government Code, all moneys transferred to the account shall be continuously appropriated and allocated as follows:",
    "(1) To the Franchise Tax Board and the Controller for the reimbursement of all actual and direct costs incurred by the Franchise Tax Board and the Controller in connection with the collection and administration of funds under this article.",
    "(2) To the Department of Fish and Wildlife for the purposes specified in Section 1771 of the Fish and Game Code.",
    "(c) The Department of Fish and Wildlife shall comply with the Internet Web site reporting requirements described in Section 18873."]
  -- CA:18746@RTC18746.20175192
  | .stateAccount424 =>
    ["The Franchise Tax Board shall notify the Controller of both the amount of money paid by individuals in excess of their tax liability and the amount of refund money that individuals have designated pursuant to Section 18745 to be transferred to the California Beach and Coastal Enhancement Account. The Controller shall transfer from the Personal Income Tax Fund to the California Beach and Coastal Enhancement Account an amount not in excess of the sum of the amounts designated by individuals pursuant to Section 18745 for payment into that account."]
  -- CA:18749.1@RTC18749.1.20175045
  | .stateAccount439 =>
    ["There is in the State Treasury the Native California Wildlife Rehabilitation Voluntary Tax Contribution Fund to receive contributions made pursuant to Section 18749. The Franchise Tax Board shall notify the Controller of both the amount of money paid by taxpayers in excess of their tax liability and the amount of refund money that taxpayers have designated pursuant to Section 18749 to be transferred to the Native California Wildlife Rehabilitation Voluntary Tax Contribution Fund. The Controller shall transfer from the Personal Income Tax Fund to the Native California Wildlife Rehabilitation Voluntary Tax Contribution Fund an amount not in excess of the sum of the amounts designated by individuals pursuant to Section 18749 for payment into that fund."]
  -- CA:18764@RTC18764.20182993
  | .stateAccount401 =>
    ["There is in the State Treasury the California Alzheimer’s Disease and Related Dementia Research Voluntary Tax Contribution Fund to receive contributions made pursuant to Section 18763. The Franchise Tax Board shall notify the Controller of both the amount of money paid by individuals in excess of their tax liability and the amount of refund money that individuals have designated pursuant to Section 18763 to be transferred to the California Alzheimer’s Disease and Related Dementia Research Voluntary Tax Contribution Fund. The Controller shall transfer from the Personal Income Tax Fund to the California Alzheimer’s Disease and Related Dementia Research Voluntary Tax Contribution Fund an amount not in excess of the sum of the amounts designated by individuals pursuant to Section 18763 for payment into that fund."]
  -- CA:18772@RTC18772.19933126
  | .stateAccount400 =>
    ["There is hereby established in the State Treasury the California Seniors Special Fund to receive contributions made pursuant to Section 18771.",
    "The Franchise Tax Board shall notify the Controller of the amount of the credits designated pursuant to Section 18771 to be transferred into the California Seniors Special Fund. The Controller shall transfer from the Personal Income Tax Fund to the California Seniors Special Fund an amount not in excess of the sum of the credits designated by individuals pursuant to Section 18771 for payment into that fund."]
  -- CA:18794@RTC18794.20174272
  | .stateAccount405 =>
    ["There is in the State Treasury the California Breast Cancer Research Voluntary Tax Contribution Fund to receive contributions made pursuant to Section 18793. The Franchise Tax Board shall notify the Controller of both the amount of money paid by taxpayers in excess of their tax liability and the amount of refund money which taxpayers have designated pursuant to Section 18793 to be transferred to the California Breast Cancer Research Voluntary Tax Contribution Fund. The Controller shall transfer from the Personal Income Tax Fund to the California Breast Cancer Research Voluntary Tax Contribution Fund an amount not in excess of the sum of the amounts designated by individuals pursuant to Section 18793 for payment into that fund."]
  -- CA:18802@RTC18802.20201734
  | .stateAccount406 =>
    ["There is in the State Treasury the California Firefighters’ Memorial Voluntary Tax Contribution Fund to receive contributions made pursuant to Section 18801. The Franchise Tax Board shall notify the Controller of both the amount of money paid by taxpayers in excess of their tax liability and the amount of refund money which taxpayers have designated pursuant to Section 18801 to be transferred to the California Firefighters’ Memorial Voluntary Tax Contribution Fund. The Controller shall transfer from the Personal Income Tax Fund to the California Firefighters’ Memorial Voluntary Tax Contribution Fund an amount not in excess of the sum of the amounts designated by individuals pursuant to Section 18801 for payment into that fund. It is the intent of the Legislature that the 1993 tax return include a space for the California Firefighters’ Memorial Voluntary Tax Contribution Fund."]
  -- CA:18806@RTC18806.20201739
  | .stateAccount408 =>
    ["There is in the State Treasury the California Peace Officer Memorial Foundation Voluntary Tax Contribution Fund to receive contributions made pursuant to Section 18805. The Franchise Tax Board shall notify the Controller of both the amount of money paid by taxpayers in excess of their tax liability and the amount of refund money which taxpayers have designated pursuant to Section 18805 to be transferred to the California Peace Officer Memorial Foundation Voluntary Tax Contribution Fund. The Controller shall transfer from the Personal Income Tax Fund to the California Peace Officer Memorial Foundation Voluntary Tax Contribution Fund an amount not in excess of the sum of the amounts designated by individuals pursuant to Section 18805 for payment into that fund. It is the intent of the Legislature that the tax return for the 1999 taxable year include a space for the California Peace Officer Memorial Foundation Voluntary Tax Contribution Fund."]
  -- CA:18852@RTC18852.20177233
  | .stateAccount407 =>
    ["There is in the State Treasury the Emergency Food for Families Voluntary Tax Contribution Fund to receive contributions made pursuant to Section 18851. The Franchise Tax Board shall notify the Controller of both the amount of money paid by taxpayers in excess of their tax liability and the amount of refund money that taxpayers have designated pursuant to Section 18851 to be transferred to the Emergency Food for Families Voluntary Tax Contribution Fund. The Controller shall transfer from the Personal Income Tax Fund to the Emergency Food for Families Voluntary Tax Contribution Fund an amount not in excess of the sum of the amounts designated by individuals pursuant to Section 18851 for payment into that fund."]
  -- CA:18857.1@RTC18857.1.2021611
  | .stateAccount445 =>
    ["There is hereby established in the State Treasury the Mental Health Crisis Prevention Voluntary Tax Contribution Fund to receive contributions made pursuant to Section 18857. The Franchise Tax Board shall notify the Controller of both the amount of money paid by taxpayers in excess of their tax liability and the amount of refund money that taxpayers have designated pursuant to Section 18857 to be transferred to the Mental Health Crisis Prevention Voluntary Tax Contribution Fund. The Controller shall transfer from the Personal Income Tax Fund to the Mental Health Crisis Prevention Voluntary Tax Contribution Fund an amount not in excess of the sum of the amounts designated by individuals pursuant to Section 18857 for payment into that fund."]
  -- CA:18862@RTC18862.20174276
  | .stateAccount413 =>
    ["There is hereby created in the State Treasury the California Cancer Research Voluntary Tax Contribution Fund to receive contributions made pursuant to Section 18861. The Franchise Tax Board shall notify the Controller of both the amount of money paid by taxpayers in excess of their tax liability and the amount of refund money that taxpayers have designated pursuant to Section 18861 to be transferred to the California Cancer Research Voluntary Tax Contribution Fund. The Controller shall transfer from the Personal Income Tax Fund to the California Cancer Research Voluntary Tax Contribution Fund an amount not in excess of the sum of the amounts designated by individuals pursuant to Section 18861 for payment into that fund."]
  -- CA:18883@RTC18883.20232651
  | .stateAccount447 =>
    ["There is hereby established in the State Treasury the California ALS Research Network Voluntary Tax Contribution Fund to receive contributions made pursuant to Section 18882. The Franchise Tax Board shall notify the Controller of both the amount of money paid by taxpayers in excess of their tax liability and the amount of refund money that taxpayers have designated pursuant to Section 18882 to be transferred to the California ALS Research Network Voluntary Tax Contribution Fund. The Controller shall transfer from the Personal Income Tax Fund to the California ALS Research Network Voluntary Tax Contribution Fund an amount not in excess of the sum of the amounts designated by individuals pursuant to Section 18882 for payment into that fund."]
  -- CA:18896@RTC18896.2021963
  | .stateAccount422 =>
    ["There is hereby established in the State Treasury the School Supplies for Homeless Children Voluntary Tax Contribution Fund to receive contributions made pursuant to Section 18895. The Franchise Tax Board shall notify the Controller of both the amount of money paid by taxpayers in excess of their tax liability and the amount of refund money that taxpayers have designated pursuant to Section 18895 to be transferred to the School Supplies for Homeless Children Voluntary Tax Contribution Fund. The Controller shall transfer from the Personal Income Tax Fund to the School Supplies for Homeless Children Voluntary Tax Contribution Fund an amount not in excess of the sum of the amounts designated by individuals pursuant to Section 18895 for payment into that fund."]
  -- CA:18900.2@RTC18900.2.20125334
  | .stateAccount423 =>
    ["There is hereby established in the State Treasury the State Parks Protection Fund to receive contributions made pursuant to Section 18900.1. The Franchise Tax Board shall notify the Controller of both the amount of money paid by taxpayers in excess of their tax liability and the amount of refund money that taxpayers have designated pursuant to Section 18900.1 to be transferred to the State Parks Protection Fund. The Controller shall transfer from the Personal Income Tax Fund to the State Parks Protection Fund an amount not in excess of the sum of the amounts designated by individuals pursuant to Section 18900.1 for payment into that fund."]
  -- CA:18901.9.1@RTC18901.9.1.20242341
  | .stateAccount431 =>
    ["(a) There is hereby established in the State Treasury the Prevention of Animal Homelessness and Cruelty Voluntary Tax Contribution Fund to receive contributions made pursuant to Section 18901.9.",
    "(b) The Franchise Tax Board shall notify the Controller of both the amount of money paid by taxpayers in excess of their tax liability and the amount of refund money that taxpayers have designated pursuant to Section 18901.9 to be transferred to the Prevention of Animal Homelessness and Cruelty Voluntary Tax Contribution Fund.",
    "(c) The Controller shall transfer from the Personal Income Tax Fund to the Prevention of Animal Homelessness and Cruelty Voluntary Tax Contribution Fund an amount not in excess of the sum of amounts designated by individuals pursuant to Section 18901.9 for payment into that fund.",
    "(d) Notwithstanding any law and the repeal of this article, all moneys in the prior Prevention of Animal Homelessness and Cruelty Voluntary Contribution Fund, as established by Chapter 557 of the Statutes of 2015, shall continue to be transferred and disbursed in accordance with prior Article 23 (commencing with Section 18901), as that article read immediately prior to its repeal."]
  -- CA:18702@RTC18702.2025992
  | .stateProgram449 =>
    ["(a) Notwithstanding Section 13340 of the Government Code, all moneys in the Parkinson’s Disease Research Voluntary Tax Contribution Fund shall be continuously appropriated, without regard to fiscal year, as follows:",
    "(1) To the Franchise Tax Board and the Controller for reimbursement of all costs incurred by the Franchise Tax Board and the Controller in connection with their duties under this article.",
    "(2) The revenues remaining, after allocation pursuant to paragraph (1), to the State Department of Public Health for the purposes of administering the Richard Paul Hemann Parkinson’s Disease Program pursuant to Chapter 1.6 (commencing with Section 103870) of Part 2 of Division 102 of the Health and Safety Code.",
    "(b) The State Department of Public Health shall comply with the internet website reporting requirements described in Section 18873."]
  -- CA:18722@RTC18722.2025632
  | .stateProgram448 =>
    ["(a) Notwithstanding Section 13340 of the Government Code, all money transferred to the California Pediatric Cancer Research Voluntary Tax Contribution Fund shall be continuously appropriated and allocated as follows:",
    "(1) To the Franchise Tax Board and the Controller for reimbursement of all costs incurred by the Franchise Tax Board and the Controller in connection with their duties under this article.",
    "(2) To the Regents of the University of California for distribution of grants for the purposes of conducting research on the causes and treatments for pediatric cancer and expanding community-based education on pediatric cancer. The Regents of the University of California may use up to 5 percent of the money allocated to them for administering and promoting the program.",
    "(b) The Legislature requests the Regents of the University of California to report on its internet website the process for awarding money, the amount of money spent on administration, and an itemization of how program funds were awarded, including, but not limited to, information regarding recipients of funds."]
  -- CA:18732@RTC18732.20174431
  | .stateProgram438 =>
    ["(a) Notwithstanding Section 13340 of the Government Code, all moneys transferred to the California Senior Citizen Advocacy Voluntary Tax Contribution Fund pursuant to Section 18731 shall be continuously appropriated and allocated as follows:",
    "(1) To the Controller and the Franchise Tax Board for reimbursement of all costs incurred by the Controller and the Franchise Tax Board in connection with their duties under this article.",
    "(2) The balance to the California Senior Legislature, for its ongoing activities on behalf of older persons. The California Senior Legislature shall use at least 10 percent of this balance for purposes of marketing and promoting the fund.",
    "(b) All moneys allocated pursuant to paragraph (2) of subdivision (a) may be carried over from the year in which they were received and encumbered in any following year.",
    "(c) The funds allocated to the California Senior Legislature for the purpose of funding the activities of the California Senior Legislature shall be spent pursuant to the purview of the Joint Rules Committee of the California Senior Legislature in a manner consistent with the bylaws of the California Senior Legislature, established through a majority vote of the California Senior Legislature.",
    "(d) The California Senior Legislature’s Internet Web site shall report the goals of the organization, the number of and summary of bills proposed by the California Senior Legislature, and all events the California Senior Citizen Advocacy Voluntary Tax Contribution Fund supports each year."]
  -- CA:18747@RTC18747.20175193
  | .stateProgram424 =>
    ["(a) Notwithstanding Section 13340 of the Government Code, all money designated under the Protect Our Coast and Oceans Voluntary Tax Contribution Fund space on a tax return and transferred to the California Beach and Coastal Enhancement Account pursuant to Section 18745 shall be continuously appropriated and allocated as follows:",
    "(1) To the Franchise Tax Board and the Controller for reimbursement of all costs incurred by the Franchise Tax Board and the Controller in connection with their duties under this article.",
    "(2) (A) To the California Coastal Commission to support eligible programs awarded grants under the selection criteria established by the California Coastal Commission for the Whale Tail Grants Program, and for direct program-related expenses.",
    "(B) All moneys allocated pursuant to subparagraph (A) may be carried over from the year in which they were received.",
    "(b) The California Coastal Commission shall comply with the Internet Web site reporting requirements described in Section 18873."]
  -- CA:18749.2@RTC18749.2.20175045
  | .stateProgram439 =>
    ["(a) Notwithstanding Section 13340 of the Government Code, all moneys transferred to the Native California Wildlife Rehabilitation Voluntary Tax Contribution Fund shall be continuously appropriated and allocated as follows:",
    "(1) To the Franchise Tax Board and the Controller for reimbursement of all costs incurred by the Franchise Tax Board and the Controller in connection with their duties under this article.",
    "(2) The revenues remaining, after allocation pursuant to paragraph (1), to the Department of Fish and Wildlife for the purposes specified in Article 5 (commencing with Section 1773) of Chapter 7.5 of Division 2 of the Fish and Game Code.",
    "(b) The Department of Fish and Wildlife shall comply with the Internet Web site reporting requirements described in Section 18873."]
  -- CA:18765@RTC18765.20182994
  | .stateProgram401 =>
    ["(a) (1) Notwithstanding Section 13340 of the Government Code, all money transferred to the California Alzheimer’s Disease and Related Dementia Research Voluntary Tax Contribution Fund shall be continuously appropriated and allocated as follows:",
    "(A) To the Franchise Tax Board, the Controller, and the State Department of Public Health for reimbursement of all administrative costs incurred by the Franchise Tax Board, the Controller, and the State Department of Public Health in connection with their duties under this article.",
    "(B) To the State Department of Public Health to support eligible programs awarded grants under the selection criteria established by the State Department of Public Health’s Alzheimer’s Disease Program (Article 4 (commencing with Section 125275) of Chapter 2 of Part 5 of Division 106 of the Health and Safety Code) and for direct program-related expenses.",
    "(2) All moneys allocated pursuant to paragraph (1) may be carried over from the year in which they were received.",
    "(3) Grant moneys shall not be used for any purpose outside this state.",
    "(b) The State Department of Public Health shall comply with the Internet Web site reporting requirements described in Section 18873."]
  -- CA:18795@RTC18795.20174273
  | .stateProgram405 =>
    ["(a) Notwithstanding Section 13340 of the Government Code, all money transferred to the California Breast Cancer Research Voluntary Tax Contribution Fund shall be continuously appropriated and allocated as follows:",
    "(1) To the Franchise Tax Board and the Controller for reimbursement of all costs incurred by the Franchise Tax Board and the Controller in connection with their duties under this article.",
    "(2) To the University of California for the support of the Breast Cancer Research Program (Article 1 (commencing with Section 104145) of Chapter 2 of Part 1 of Division 103 of the Health and Safety Code) for the purposes stated therein that are related solely to breast cancer research. The University of California may use up to 5 percent of the money allocated to it for administering and promoting the program.",
    "(b) The Legislature requests the University of California to report on its Internet Web site the process for awarding money, the amount of money spent on administration, and an itemization of how program funds were awarded, including, but not limited to, information regarding recipients of funds."]
  -- CA:18803@RTC18803.20201735
  | .stateProgram406 =>
    ["(a) All money transferred to the California Firefighters’ Memorial Voluntary Tax Contribution Fund, upon appropriation by the Legislature, shall be allocated as follows:",
    "(1) To the Franchise Tax Board and the Controller for reimbursement of all costs incurred by the Franchise Tax Board and the Controller in connection with their duties under this article.",
    "(2) To the California Fire Foundation.",
    "(b) The money transferred to the California Firefighters’ Memorial Voluntary Tax Contribution Fund pursuant to Section 18802, and allocated pursuant to paragraph (2) of subdivision (a), shall be used for the following purposes:",
    "(1) Maintenance and repair of the California Firefighters’ Memorial on the grounds of the State Capitol.",
    "(2) Ceremonies to honor the memory of fallen firefighters and to assist surviving loved ones, but only from contributions made on tax returns filed on and after January 1, 2004.",
    "(3) An information guide detailing survivor benefits to assist the spouses and children of fallen firefighters, but only from contributions made on tax returns filed on and after January 1, 2004."]
  -- CA:18807@RTC18807.202017310
  | .stateProgram408 =>
    ["All money transferred to the California Peace Officer Memorial Foundation Voluntary Tax Contribution Fund, upon appropriation by the Legislature, shall be allocated as follows:",
    "(a) To the Franchise Tax Board and the Controller for reimbursement of all costs incurred by the Franchise Tax Board and the Controller in connection with their duties under this article.",
    "(b) To the Department of the California Highway Patrol for allocation to the California Peace Officers’ Memorial Commission for building and maintaining the California Peace Officers’ Memorial in Sacramento, California, and for activities performed by the California Peace Officers Memorial Foundation, Inc. in support of families of slain peace officers.",
    "(c) All money transferred to the California Peace Officer Memorial Foundation Voluntary Tax Contribution Fund prior to the enactment of the act adding this subdivision is hereby appropriated for allocation as described in subdivisions (a) and (b).",
    "(d) The California Peace Officers Memorial Foundation, Inc. shall annually post on its internet website information regarding the distribution of the funds in categories consistent with purposes outlined in this section for the preceding calendar year."]
  -- CA:18853@RTC18853.20177234
  | .stateProgram407 =>
    ["(a) Notwithstanding Section 13340 of the Government Code, all money transferred to the Emergency Food for Families Voluntary Tax Contribution Fund shall be continuously appropriated and allocated as follows:",
    "(1) To the Franchise Tax Board and the Controller for reimbursement of all costs incurred by the Franchise Tax Board and the Controller in connection with their duties under this article.",
    "(2) To the State Department of Social Services for allocation to the Emergency Food Assistance Program. Funds shall be allocated for direct services provided by the Emergency Food Assistance Program and may not be used for the department’s administrative costs.",
    "(b) The State Department of Social Services shall report on its Internet Web site the process for awarding money, the amount of money spent on administration, and an itemization of how program funds were awarded, including, but not limited to, information regarding recipients of funds."]
  -- CA:18857.2@RTC18857.2.2021611
  | .stateProgram445 =>
    ["(a) Notwithstanding Section 13340 of the Government Code, all money transferred to the Mental Health Crisis Prevention Voluntary Tax Contribution Fund shall be continuously appropriated and allocated as follows:",
    "(1) To the Franchise Tax Board, the Controller, and the Department of the California Highway Patrol for reimbursement of all costs incurred by the Franchise Tax Board, the Controller, and the Department of the California Highway Patrol in connection with their duties under this article.",
    "(2) (A) To the Department of the California Highway Patrol for disbursement to the National Alliance on Mental Illness California to fund the Crisis Intervention Team program that trains peace officers to assist, and engage safely with, persons living with mental illness.",
    "(B) The National Alliance on Mental Illness California shall not use more than 5 percent of the moneys received pursuant to this article for administrative purposes.",
    "(b) The Department of the California Highway Patrol shall report on its internet website information provided by the National Alliance on Mental Illness on the process for awarding money, the amount of money spent on administration, and an itemization of how program funds were awarded."]
  -- CA:18863@RTC18863.20174277
  | .stateProgram413 =>
    ["(a) Notwithstanding Section 13340 of the Government Code, all money transferred to the California Cancer Research Voluntary Tax Contribution Fund shall be continuously appropriated and allocated as follows:",
    "(1) To the Franchise Tax Board and the Controller for reimbursement of all costs incurred by the Franchise Tax Board and the Controller in connection with their duties under this article.",
    "(2) To the Regents of the University of California for distribution of grants for the purposes of conducting research on the causes and treatments for cancer, expanding community-based education on cancer, and providing culturally sensitive and appropriate prevention and awareness activities targeted toward communities that are disproportionately at risk or afflicted by cancer, and for reimbursement of any costs incurred by the regents for administering the grants authorized pursuant to this section.",
    "(b) The Legislature requests the Regents of the University of California to report on its Internet Web site the process for awarding money, the amount of money spent on administration, and an itemization of how program funds were awarded, including, but not limited to, information regarding recipients of funds."]
  -- CA:18884@RTC18884.20232651
  | .stateProgram447 =>
    ["(a) Notwithstanding Section 13340 of the Government Code, all money transferred to the California ALS Research Network Voluntary Tax Contribution Fund shall be continuously appropriated and allocated as follows:",
    "(1) To the Franchise Tax Board, the Controller, and the State Department of Public Health for reimbursement of all costs incurred by the Franchise Tax Board, the Controller, and the State Department of Public Health in connection with their duties under this article.",
    "(2) (A) To the State Department of Public Health, for disbursement to the Amyotrophic Lateral Sclerosis Association Golden West Chapter, a California based nonprofit organization exempt from taxation under Section 501(c)(3) of the Internal Revenue Code, to support the work of their California ALS Research Network in an effort to develop and advance the understanding, techniques, and modalities effective in the prevention, treatment, and cure of ALS.",
    "(B) The Amyotrophic Lateral Sclerosis Association Golden West Chapter shall not use moneys received pursuant to this article for administrative purposes.",
    "(b) On or before January 1, 2025, and annually thereafter, the Amyotrophic Lateral Sclerosis Association Golden West Chapter shall provide to the State Department of Public Health information on how moneys received pursuant to this article were spent, including an itemization of how program funds were awarded, such as to specific research grants, projects, and events, and the department shall report that information on its internet website."]
  -- CA:18897@RTC18897.202228147
  | .stateProgram422 =>
    ["(a) All moneys transferred to the School Supplies for Homeless Children Voluntary Tax Contribution Fund, notwithstanding Section 13340 of the Government Code, shall be continuously appropriated and allocated as follows:",
    "(1) To the Franchise Tax Board, the State Department of Social Services, and the Controller for reimbursement of all costs incurred by the Franchise Tax Board, the Controller, and the State Department of Social Services in connection with their duties under this article.",
    "(2) To the State Department of Social Services as follows:",
    "(A) For the 2014–15 fiscal year, the Controller shall transfer the funds appropriated to the State Department of Education for this purpose from Budget Items 6110-001-8075 and 6110-101-8075 to the State Department of Social Services. Funds transferred may be used for state operations or local assistance expenditures and for distribution to a nonprofit organization exempt from federal income tax as an organization described in Section 501(c)(3) of the Internal Revenue Code for the sole purpose of assisting pupils in California on a statewide basis pursuant to the federal McKinney-Vento Homeless Assistance Act (42 U.S.C. Sec. 11301 et seq.) by providing school supplies and health-related products to partnering local education agencies for distribution to homeless children, as defined by the federal McKinney-Vento Homeless Assistance Act (42 U.S.C. Sec. 11434a). The nonprofit organization shall provide a minimum 100 percent match for all funds received from the School Supplies for Homeless Children Voluntary Tax Contribution Fund. If the nonprofit organization provides in-kind materials towards the 100 percent match, then the value of the in-kind materials contributing to a 100 percent match shall be verified by the donor donating the in-kind materials and cannot exceed the market value of the materials if sold at retail. The State Department of Social Services shall enter into a subvention services or grant agreement with the nonprofit organization.",
    "(B) The State Department of Social Services’ first designation of a nonprofit organization shall be valid until January 1, 2017. On that date, and every three calendar years thereafter, while this section is operative and in effect, the State Department of Social Services shall designate the same or a different nonprofit organization pursuant to this section. The State Department of Social Services may revoke the designation if the nonprofit organization fails to comply with the provisions of this article. If a designation is revoked, the State Department of Social Services shall designate a new nonprofit organization within three calendar months or as soon as administratively feasible.",
    "(C) Funds shall be distributed by the State Department of Social Services only after evidence is presented to the State Department of Social Services that demonstrates that the local education agencies, domestic violence shelters, or eligible basic living centers and transitional living centers, as specified in subparagraph (C) of paragraph (2), have received the materials described in subparagraph (A).",
    "(3) (A) Funds distributed to the nonprofit organization pursuant to this section shall be used only for costs incurred to procure, assemble, and ship school supplies and health-related products. Funds made available pursuant to this section shall not be used for administrative purposes, to reimburse costs associated with administering grants of school supplies and health-related products to local education agencies or domestic violence shelters, or for any purpose relating to the operation of the nonprofit organization.",
    "(B) The nonprofit organization may provide school supplies and health-related products to children living in domestic violence shelters.",
    "(C) The nonprofit organization may provide school supplies and health-related products to homeless children and homeless youth, as defined in Section 11139.3 of the Government Code, residing in or receiving services from eligible basic living centers and transitional living centers eligible for assistance as specified in the Runaway and Homeless Youth Act (42 U.S.C. 5701 et seq.), as that act read on January 1, 2015.",
    "(b) The State Department of Social Services shall verify that the designated nonprofit organization procured school supplies and health-related products and provided matching funds or in-kind materials as described in this section.",
    "(c) The State Department of Social Services shall annually report on its internet website information on the process for the distribution of funds, the amount of moneys distributed to the designated nonprofit organization, the matching funds or in-kind materials provided by the designated nonprofit organization, and the amount of money spent on administration."]
  -- CA:18900.3@RTC18900.3.20125334
  | .stateProgram423 =>
    ["All moneys transferred to the State Parks Protection Fund, upon appropriation by the Legislature, shall be allocated as follows:",
    "(a) To the Franchise Tax Board and the Controller only for reimbursement of all costs incurred by the Franchise Tax Board and the Controller in connection with their duties under this article.",
    "(b) To the Department of Parks and Recreation to cover the costs of the issuance of state parks day use annual passes to individual taxpayers who made a designation for that purpose pursuant to Section 18900.1, and for purposes related to the protection and preservation of state parks."]
  -- CA:18901.9.2@RTC18901.9.2.20242341
  | .stateProgram431 =>
    ["(a) Notwithstanding Section 13340 of the Government Code, all moneys transferred to the Prevention of Animal Homelessness and Cruelty Voluntary Tax Contribution Fund shall be continuously appropriated and allocated as follows:",
    "(1) To the Franchise Tax Board and the Controller for reimbursement of all costs incurred by the Franchise Tax Board and the Controller in connection with their duties under this article.",
    "(2) To the Department of Food and Agriculture for allocation as follows:",
    "(A) Up to 5 percent of the funds allocated to the department shall be used by the department for the development of a mechanism to provide ongoing public awareness through activities that will promote the charitable tax deduction for the fund and seek continued contributions. These activities may include convening a philanthropic roundtable, developing literature for use by the city, county, or city and county animal control agency or shelter that is current on its reporting requirements to the State Department of Public Health, Veterinary Public Health Section, a society for the prevention of cruelty to animals affiliate, or a humane society affiliate for dissemination, and whatever other activities are deemed necessary and appropriate to promote the fund.",
    "(B) Up to 5 percent of the funds allocated to the department may be used for administration of the grant program.",
    "(C) (i) The remaining funds shall be used to provide grants through the grant program funded by the Pet Lover’s Fund, as described in subdivisions (c) and (e) of Section 5168 of the Vehicle Code.",
    "(ii) Funds described in clause (i) shall not be subject to any allocation described in subdivision (d) of Section 5168 of the Vehicle Code.",
    "(b) The Prevention of Animal Homelessness and Cruelty Voluntary Tax Contribution Fund moneys shall not be used to supplant state General Fund moneys for any purpose.",
    "(c) The Department of Food and Agriculture shall report on its internet website information provided by its grantees, if any, regarding the process for awarding money, the amount of money spent on administration, and an itemization of how program funds were awarded."]
  -- CA:18703@RTC18703.2025992
  | .stateExpires449 =>
    ["(a) Except as otherwise provided in subdivision (b), this article shall remain operative only until January 1 of the seventh calendar year following the first appearance of the Parkinson’s Disease Research Voluntary Tax Contribution Fund on the tax return, and is repealed as of December 1 of that year.",
    "(b) (1) By September 1 of the second calendar year and by September 1 of each subsequent calendar year that the Parkinson’s Disease Research Voluntary Tax Contribution Fund appears on the tax return, the Franchise Tax Board shall determine whether the amount of contributions estimated to be received during the calendar year will equal or exceed the minimum contribution amount for the calendar year. The Franchise Tax Board shall estimate the amount of contributions to be received by using the actual amounts received and an estimate of the contributions that will be received by the end of that calendar year.",
    "(2) If the Franchise Tax Board determines that the amount of the contributions estimated to be received during a calendar year will not at least equal the minimum contribution amount for the calendar year, this article shall be inoperative with respect to taxable years beginning on or after January 1 of that calendar year and shall be repealed on December 1 of that year.",
    "(3) For purposes of this section, the minimum contribution amount for a calendar year means two hundred fifty thousand dollars ($250,000)."]
  -- CA:18723@RTC18723.2025632
  | .stateExpires448 =>
    ["(a) Except as otherwise provided in subdivision (b), this article shall remain operative only until January 1 of the seventh calendar year following the first appearance of the California Pediatric Cancer Research Voluntary Tax Contribution Fund on the tax return, and is repealed as of December 1 of that year.",
    "(b) (1) By September 1 of the second calendar year and each subsequent calendar year that the California Pediatric Cancer Research Voluntary Tax Contribution Fund appears on the tax return, the Franchise Tax Board shall determine whether the amount of contributions estimated to be received during the calendar year will equal or exceed the minimum contribution amount for the calendar year pursuant to paragraph (3). The Franchise Tax Board shall estimate the amount of contributions to be received by using the actual amounts received and an estimate of the contributions that will be received by the end of that calendar year.",
    "(2) If the Franchise Tax Board determines that the amount of the contributions estimated to be received during a calendar year will not at least equal the minimum contribution amount for the calendar year, this article is inoperative with respect to taxable years beginning on or after January 1 of that calendar year and is repealed on December 1 of that calendar year.",
    "(3) For purposes of this section, the minimum contribution amount for a calendar year means two hundred fifty thousand dollars ($250,000).",
    "(c) Notwithstanding the repeal of this article, any contribution amounts designated pursuant to this article prior to its repeal shall continue to be transferred and disbursed in accordance with this article as in effect immediately prior to that repeal."]
  -- CA:18733@RTC18733.2023892
  | .stateExpires438 =>
    ["Notwithstanding subdivision (c) of Section 18873 and Section 18874, this article shall remain in effect only until January 1, 2032, and is repealed as of December 1 of that year."]
  -- CA:18744@RTC18744.20243604
  | .stateExpires403 =>
    ["(a) Except as otherwise provided in subdivision (b), this article shall remain operative only until January 1, 2032, and as of December 1 of that year is repealed.",
    "(b) (1) By September 1, 2006, and by September 1 of each subsequent calendar year that the Rare and Endangered Species Preservation Voluntary Tax Contribution Program appears on a tax return, the Franchise Tax Board shall determine whether the amount of contributions estimated to be received during the calendar year will equal or exceed the minimum contribution amount for the calendar year. The Franchise Tax Board shall estimate the amount of contributions to be received by using the actual amounts received and an estimate of the contributions that will be received by the end of that calendar year.",
    "(2) If the Franchise Tax Board determines that the amount of contributions estimated to be received during a calendar year will not at least equal the minimum contribution amount for the calendar year, this article is inoperative with respect to taxable years beginning on or after January 1 of that calendar year, and shall be repealed on December 1 of that calendar year.",
    "(3) For purposes of this section, the minimum contribution amount for a calendar year means two hundred fifty thousand dollars ($250,000)."]
  -- CA:18748@RTC18748.202410004
  | .stateExpires424 =>
    ["(a) Except as otherwise provided in subdivision (b), this article shall remain in effect only until January 1, 2032, and is repealed as of December 1 of that year.",
    "(b) (1) By September 1 of the 2018 calendar year and each calendar year thereafter that the Protect Our Coast and Oceans Voluntary Tax Contribution Fund appears on the tax return, the Franchise Tax Board shall determine whether the amount of contributions estimated to be received during the calendar year will equal or exceed the minimum contribution amount for the calendar year pursuant to paragraph (3). The Franchise Tax Board shall estimate the amount of contributions to be received by using the actual amounts received and an estimate of the contributions that will be received by the end of that calendar year.",
    "(2) If the Franchise Tax Board determines that the amount of the contributions estimated to be received during a calendar year will not at least equal the minimum contribution amount for the calendar year, this article is inoperative with respect to taxable years beginning on or after January 1 of that calendar year, and shall be repealed on December 1 of that calendar year.",
    "(3) For purposes of this section, the minimum contribution amount for a calendar year means two hundred thousand dollars ($200,000)."]
  -- CA:18749.3@RTC18749.3.20243606
  | .stateExpires439 =>
    ["(a) Except as otherwise provided in subdivision (b), this article shall remain operative only until January 1, 2031, and is repealed as of December 1 of that year.",
    "(b) (1) By September 1 of the second calendar year and by September 1 of each subsequent calendar year that the Native California Wildlife Rehabilitation Voluntary Tax Contribution Fund appears on the tax return, the Franchise Tax Board shall determine whether the amount of contributions estimated to be received during the calendar year will equal or exceed the minimum contribution amount for the calendar year. The Franchise Tax Board shall estimate the amount of contributions to be received by using the actual amounts received and an estimate of the contributions that will be received by the end of that calendar year.",
    "(2) If the Franchise Tax Board determines that the amount of the contributions estimated to be received during a calendar year will not at least equal the minimum contribution amount for the calendar year, this article shall be inoperative with respect to taxable years beginning on or after January 1 of that calendar year and shall be repealed on December 1 of that year.",
    "(3) For purposes of this section, the minimum contribution amount for a calendar year means two hundred fifty thousand dollars ($250,000)."]
  -- CA:18766@RTC18766.20241121
  | .stateExpires401 =>
    ["(a) Except as otherwise provided in subdivision (b), this article shall remain in effect only for taxable years beginning before January 1, 2032, and as of December 1 of that year is repealed.",
    "(b) (1) By September 1, 2019, and by September 1 of each subsequent calendar year that the California Alzheimer’s Disease and Related Dementia Research Voluntary Tax Contribution Fund appears on a tax return, the Franchise Tax Board shall determine whether the amount of contributions estimated to be received during the calendar year will equal or exceed the minimum contributions amount for the calendar year pursuant to paragraph (3). The Franchise Tax Board shall estimate the amount of contributions to be received by using the actual amounts received and an estimate of the contributions that will be received by the end of that calendar year. If the Franchise Tax Board determines that the fund is projected to fall below the minimum contribution amount, the Franchise Tax Board shall provide written notification to the State Department of Public Health.",
    "(2) If the Franchise Tax Board determines that the amount of contributions estimated to be received during a calendar year will not at least equal the minimum contribution amount for the calendar year, this article shall be inoperative with respect to taxable years beginning on or after January 1 of that calendar year and shall be repealed on December 1 of that year.",
    "(3) For purposes of this section, the minimum contribution amount for a calendar year means two hundred fifty thousand dollars ($250,000)."]
  -- CA:18796@RTC18796.20241301
  | .stateExpires405 =>
    ["(a) Except as provided in subdivision (b), this article shall remain in effect only until January 1, 2032, and is repealed on December 1, 2032.",
    "(b) (1) By September 1, 2018, and by September 1 of each subsequent calendar year that the California Breast Cancer Research Voluntary Tax Contribution Fund appears on a tax return, the Franchise Tax Board shall determine whether the amount of contributions estimated to be received during the calendar year will equal or exceed the minimum contribution amount for the calendar year pursuant to paragraph (3). The Franchise Tax Board shall estimate the amount of the contributions to be received by using the actual amounts received and an estimate of the contributions that will be received by the end of that calendar year.",
    "(2) If the Franchise Tax Board determines that the amount of contributions estimated to be received during a calendar year will not at least equal the minimum contribution amount for the calendar year, this article is inoperative with respect to taxable years beginning on or after January 1 of that calendar year and is repealed on December 1 of that calendar year.",
    "(3) For purposes of this section, the minimum contribution amount for a calendar year means two hundred fifty thousand dollars ($250,000).",
    "(c) Notwithstanding the repeal of this article, any contribution amounts designated pursuant to this article before its repeal shall continue to be transferred and disbursed in accordance with this article as in effect immediately before that repeal."]
  -- CA:18804@RTC18804.20201736
  | .stateExpires406 =>
    ["(a) This article shall remain in effect only until January 1, 2028, and as of that date is repealed, unless a later enacted statute, which is enacted before January 1, 2028, deletes or extends that date.",
    "(b) (1) If the repeal date specified in subdivision (a) has been deleted and if, thereafter, in any calendar year the Franchise Tax Board estimates by September 1 that contributions described in this article made on returns filed in that calendar year will be less than the minimum contribution amount prescribed by paragraph (2), then this article is inoperative with respect to taxable years beginning on and after January 1 of that calendar year. The Franchise Tax Board shall estimate the annual contribution amount by September 1 of each year using the actual amounts known to be contributed and an estimate of the remaining year’s contributions.",
    "(2) For purposes of this section, “minimum contribution amount” means two hundred fifty thousand dollars ($250,000) for any calendar year.",
    "(c) Notwithstanding the repeal of this article, any contribution amounts designated pursuant to this article prior to its repeal shall continue to be transferred and disbursed in accordance with this article as in effect immediately prior to that repeal.",
    "(d) The California Fire Foundation shall annually post on its internet website information regarding the distribution of the funds in categories consistent with purposes outlined in Section 18803 for the preceding calendar year."]
  -- CA:18808@RTC18808.202017311
  | .stateExpires408 =>
    ["(a) This article shall remain in effect only until January 1, 2028, and as of that date is repealed, unless a later enacted statute, which is enacted before January 1, 2028, deletes that date.",
    "(b) If the repeal date specified in subdivision (a) has been deleted, all of the following apply:",
    "(1) By September 1 of the calendar year beginning after the effective date of the act deleting the repeal date and by September 1 of each subsequent calendar year that the California Peace Officer Memorial Foundation Voluntary Tax Contribution Fund appears on a tax return, the Franchise Tax Board shall do all of the following:",
    "(A) Determine the minimum contribution amount required to be received during the next calendar year for the fund to appear on the tax return for the taxable year that includes that next calendar year.",
    "(B) Provide written notification to the California Peace Officers’ Memorial Commission of the amount determined in subparagraph (A).",
    "(C) Determine whether the amount of contributions estimated to be received during the calendar year will equal or exceed the minimum contribution amount determined by the Franchise Tax Board for the calendar year pursuant to subparagraph (A). The Franchise Tax Board shall estimate the amount of contributions to be received by using the actual amounts received and an estimate of the contributions that will be received by the end of that calendar year.",
    "(2) If the Franchise Tax Board determines that the amount of contributions estimated to be received during a calendar year will not at least equal the minimum contribution amount for the calendar year, this article is repealed with respect to taxable years beginning on or after January 1 of that calendar year.",
    "(3) For purposes of this section, the minimum contribution amount for a calendar year means two hundred fifty thousand dollars ($250,000) for the first calendar year beginning after the effective date of the act that deleted the repeal date specified in subdivision (a), or the minimum contribution amount adjusted pursuant to subdivision (c).",
    "(c) For each calendar year, beginning with calendar year 2005, the Franchise Tax Board shall adjust, on or before September 1 of that calendar year, the minimum contribution amount specified in subdivision (b) as follows:",
    "(1) The minimum contribution amount for the calendar year shall be an amount equal to the product of the minimum contribution amount for the prior calendar year multiplied by the inflation factor adjustment as specified in paragraph (2) of subdivision (h) of Section 17041, rounded off to the nearest dollar.",
    "(2) The inflation factor adjustment used for the calendar year shall be based on the figures for the percentage change in the California Consumer Price Index received on or before August 1 of the calendar year pursuant to paragraph (1) of subdivision (h) of Section 17041.",
    "(d) Notwithstanding the repeal of this article, any contribution amounts designated pursuant to this article prior to its repeal shall continue to be transferred and disbursed in accordance with this article as in effect immediately prior to that repeal."]
  -- CA:18855@RTC18855.20266573
  | .stateExpires407 =>
    ["(a) Except as otherwise provided in subdivision (b), this article shall remain in effect for taxable years beginning before January 1, 2033, and as of December 1 of that year is repealed, unless a later enacted statute deletes or extends that date.",
    "(b) (1) By September 1, 2006, and by September 1 of each subsequent calendar year that the Emergency Food for Families Voluntary Tax Contribution Fund appears on a tax return, the Franchise Tax Board shall determine whether the amount of contributions estimated to be received during the calendar year will equal or exceed the minimum contribution amount for the calendar year as described in paragraph (3). The Franchise Tax Board shall estimate the amount of contributions to be received by using the actual amounts received and an estimate of the contributions that will be received by the end of that calendar year.",
    "(2) If the Franchise Tax Board determines that the amount of contributions estimated to be received during a calendar year will not at least equal the minimum contribution amount for the calendar year, this article shall be inoperative with respect to taxable years beginning on or after January 1 of that calendar year, and shall be repealed on December 1 of that year.",
    "(3) For purposes of this section, the minimum contribution amount for a calendar year means two hundred fifty thousand dollars ($250,000).",
    "(c) Notwithstanding the repeal of this article, any contribution amounts designated pursuant to this article prior to its repeal shall continue to be transferred and disbursed in accordance with this article as in effect immediately prior to that repeal."]
  -- CA:18857.3@RTC18857.3.2021611
  | .stateExpires445 =>
    ["(a) Except as otherwise provided in subdivision (b), this article shall remain in effect only until January 1 of the seventh taxable year following the first appearance of the Mental Health Crisis Prevention Voluntary Tax Contribution Fund on the personal income tax return, and is repealed as of December 1 of that year.",
    "(b) (1) By September 1 of the second calendar year and each subsequent calendar year that the Mental Health Crisis Prevention Voluntary Tax Contribution Fund appears on the tax return, the Franchise Tax Board shall determine whether the amount of contributions estimated to be received during the calendar year will equal or exceed the minimum contribution amount for the calendar year. The Franchise Tax Board shall estimate the amount of contributions to be received by using the actual amounts received and an estimate of the contributions that will be received by the end of that calendar year.",
    "(2) If the Franchise Tax Board determines that the amount of contributions estimated to be received during a calendar year will not at least equal the minimum contribution amount for the calendar year, this article shall be inoperative with respect to taxable years beginning on or after January 1 of that calendar year, and shall be repealed on December 1 of that year.",
    "(3) For purposes of this section, the minimum contribution amount for a calendar year means two hundred fifty thousand dollars ($250,000)."]
  -- CA:18864@RTC18864.20241302
  | .stateExpires413 =>
    ["(a) Except as otherwise provided in subdivision (b), this article shall remain in effect only until January 1, 2032, and is repealed on December 1, 2032.",
    "(b) (1) By September 1 of the second calendar year and each subsequent calendar year that the California Cancer Research Voluntary Tax Contribution Fund appears on the tax return, the Franchise Tax Board shall determine whether the amount of contributions estimated to be received during the calendar year will equal or exceed the minimum contribution amount for the calendar year pursuant to paragraph (3). The Franchise Tax Board shall estimate the amount of contributions to be received by using the actual amounts received and an estimate of the contributions that will be received by the end of that calendar year.",
    "(2) If the Franchise Tax Board determines that the amount of the contributions estimated to be received during a calendar year will not at least equal the minimum contribution amount for the calendar year, this article is inoperative with respect to taxable years beginning on or after January 1 of that calendar year and is repealed on December 1 of that calendar year.",
    "(3) For purposes of this section, the minimum contribution amount for a calendar year means two hundred fifty thousand dollars ($250,000).",
    "(c) Notwithstanding the repeal of this article, any contribution amounts designated pursuant to this article prior to its repeal shall continue to be transferred and disbursed in accordance with this article as in effect immediately prior to that repeal."]
  -- CA:18885@RTC18885.20232651
  | .stateExpires447 =>
    ["(a) Except as otherwise provided in subdivision (b), this article shall remain in effect only until December 1, 2031, and as of that date is repealed.",
    "(b) (1) By September 1 of the second calendar year and each subsequent calendar year that the California ALS Research Network Voluntary Tax Contribution Fund appears on the tax return, the Franchise Tax Board shall determine whether the amount of contributions estimated to be received during the calendar year will equal or exceed the minimum contribution amount for the calendar year. The Franchise Tax Board shall estimate the amount of contributions to be received by using the actual amounts received and an estimate of the contributions that will be received by the end of that calendar year, and shall provide written notification of those estimates to the State Department of Public Health.",
    "(2) If the Franchise Tax Board determines that the amount of contributions estimated to be received during a calendar year will not at least equal the minimum contribution amount for the calendar year, this article shall be inoperative with respect to taxable years beginning on or after January 1 of that calendar year, and shall be repealed on December 1 of that year.",
    "(3) For purposes of this section, the minimum contribution amount for a calendar year means two hundred fifty thousand dollars ($250,000)."]
  -- CA:18898@RTC18898.2021965
  | .stateExpires422 =>
    ["(a) Except as otherwise provided in subdivision (b), this article shall remain in effect only until January 1, 2029, and is repealed as of December 1 of that year.",
    "(b) (1) By September 1 of the second calendar year and each subsequent calendar year that the School Supplies for Homeless Children Voluntary Tax Contribution Fund appears on the tax return, the Franchise Tax Board shall do all of the following:",
    "(A) Determine the minimum contribution amount required to be received during the next calendar year for the fund to appear on the tax return for the taxable year that includes that next calendar year.",
    "(B) Provide written notification to the State Department of Social Services of the amount determined in subparagraph (A).",
    "(C) Determine whether the amount of contributions estimated to be received during the calendar year will equal or exceed the minimum contribution amount determined by the Franchise Tax Board for the calendar year pursuant to subparagraph (A). The Franchise Tax Board shall estimate the amount of contributions to be received by using the actual amounts received and an estimate of the contributions that will be received by the end of that calendar year.",
    "(2) If the Franchise Tax Board determines that the amount of the contributions estimated to be received during a calendar year will not at least equal the minimum contribution amount for the calendar year, this article shall be inoperative with respect to taxable years beginning on or after January 1 of that calendar year and shall be repealed on December 1 of that year.",
    "(3) For purposes of this section, the minimum contribution amount for a calendar year means two hundred fifty thousand dollars ($250,000) for the second calendar year after the first appearance of the School Supplies for Homeless Children Voluntary Tax Contribution Fund on the personal income tax return or the adjusted minimum contribution amount adjusted pursuant to subdivision (c).",
    "(c) For each calendar year, beginning with the third calendar year after the first appearance of the School Supplies for Homeless Children Voluntary Tax Contribution Fund on the personal income tax return, the Franchise Tax Board shall adjust, on or before September 1 of that calendar year, the minimum contribution amount specified in subdivision (b) as follows:",
    "(1) The minimum estimated contribution amount for the calendar year shall be an amount equal to the product of the minimum estimated contribution amount for the calendar year multiplied by the inflation factor adjustment as specified in subparagraph (A) of paragraph (2) of subdivision (h) of Section 17041, rounded off to the nearest dollar.",
    "(2) The inflation factor adjustment used for the calendar year shall be based on the figures for the percentage change in the California Consumer Price Index for all items received on or before August 1 of the calendar year pursuant to paragraph (1) of subdivision (h) of Section 17041.",
    "(d) Notwithstanding the repeal of this article, any contribution amounts designated pursuant to this article prior to its repeal shall continue to be transferred and disbursed in accordance with this article as in effect immediately prior to that repeal."]
  -- CA:18900.4@RTC18900.4.20125334
  | .stateExpires423 =>
    ["(a) (1) By September 1 of the second calendar year and each subsequent calendar year that the State Parks Protection Fund appears on the tax return, the Franchise Tax Board shall do all of the following:",
    "(A) Determine the minimum contribution amount required to be received during the next calendar year for the fund to appear on the tax return for the taxable year that includes that next calendar year.",
    "(B) Determine whether the amount of contributions estimated to be received during the calendar year will equal or exceed the minimum contribution amount determined by the Franchise Tax Board for the calendar year pursuant to subparagraph (A). The Franchise Tax Board shall estimate the amount of contributions to be received by using the actual amounts received and an estimate of the contributions that will be received by the end of that calendar year.",
    "(2) If the Franchise Tax Board determines that the amount of the contributions estimated to be received during a calendar year will not at least equal the minimum contribution amount for the calendar year, this article is repealed with respect to taxable years beginning on or after January 1 of that calendar year.",
    "(3) For purposes of this section, the minimum contribution amount for a calendar year means two hundred fifty thousand dollars ($250,000) for the second calendar year after the first appearance of the State Parks Protection Fund on the personal income tax return or the minimum contribution amount as adjusted pursuant to subdivision (b).",
    "(b) For each calendar year, beginning with the third calendar year after the first appearance of the State Parks Protection Fund on the personal income tax return, the Franchise Tax Board shall adjust, on or before September 1 of that calendar year, the minimum contribution amount specified in subdivision (a) as follows:",
    "(1) The minimum contribution amount for the calendar year shall be an amount equal to the product of the minimum contribution amount for the prior calendar year multiplied by the inflation factor adjustment as specified in subparagraph (A) of paragraph (2) of subdivision (h) of Section 17041, rounded off to the nearest dollar.",
    "(2) The inflation factor adjustment used for the calendar year shall be based on the figures for the percentage change in the California Consumer Price Index for all items received on or before August 1 of the calendar year pursuant to paragraph (1) of subdivision (h) of Section 17041.",
    "(c) Notwithstanding the repeal of this article, any contribution amounts designated pursuant to this article prior to its repeal shall continue to be transferred and disbursed in accordance with this article as in effect immediately prior to that repeal."]
  -- CA:18901.9.3@RTC18901.9.3.20242341
  | .stateExpires431 =>
    ["(a) Except as otherwise provided in subdivision (b), this article shall remain operative only until January 1 of the seventh calendar year following the first appearance of the Prevention of Animal Homelessness and Cruelty Voluntary Tax Contribution Fund on the tax return, and is repealed as of December 1 of that year.",
    "(b) (1) By September 1 of the second calendar year and by September 1 of each subsequent calendar year that the Prevention of Animal Homelessness and Cruelty Voluntary Tax Contribution Fund appears on the tax return, the Franchise Tax Board shall determine whether the amount of contributions estimated to be received during the calendar year will equal or exceed the minimum contribution amount for the calendar year. The Franchise Tax Board shall estimate the amount of contributions to be received by using the actual amounts received and an estimate of the contributions that will be received by the end of that calendar year.",
    "(2) If the Franchise Tax Board determines that the amount of the contributions estimated to be received during a calendar year will not at least equal the minimum contribution amount for the calendar year, this article shall be inoperative with respect to taxable years beginning on or after January 1 of that calendar year and shall be repealed on December 1 of that year.",
    "(3) For purposes of this section, the minimum contribution amount for a calendar year means two hundred fifty thousand dollars ($250,000).",
    "(c) Notwithstanding the repeal of this article, any contribution amounts designated pursuant to this article prior to its repeal shall continue to be transferred and disbursed in accordance with this article as in effect immediately prior to that repeal."]
  -- CA:18743@RTC18743.20025944
  | .fund18743 =>
    ["It is the intent of the Legislature that this article create an additional funding source for programs for endangered and rare animals and native plant species and shall be used to supplement, not supplant, other funding sources for these programs."]
  -- CA:18761@RTC18761.20092321
  | .fund18761 =>
    ["The Legislature finds and declares all of the following:",
    "(a) Alzheimer’s disease and related dementia disorders are devastating health conditions that cause a loss of intellectual functioning so severe that they interfere with an individual’s daily functioning and eventually result in death. These conditions cause serious financial, social, and emotional hardships on those affected and on their family caregivers.",
    "(b) Between 2008 and 2030 the number of Californians living with Alzheimer’s disease will double in both the general population and among the African American population. In this same period, there is expected to be a tripling of that disease among California’s Latino and Asian Pacific Islander populations.",
    "(c) Among California’s baby boomers 55 years of age and older, their lifetime risk for developing Alzheimer’s disease is one in eight.",
    "(d) Alzheimer’s disease is now the sixth leading cause of death in California.",
    "(e) Families provide almost three-quarters of the value of care for individuals living with Alzheimer’s disease in the community and in facilities, amounting to approximately $72.7 billion out of an estimated total cost of $104 billion. These family caregivers are more likely to experience financial hardship, health difficulties, and a negative impact on their ability to work outside the home.",
    "(f) The cost to the Medi-Cal program for an individual with Alzheimer’s disease or a related dementia is two and one-half times greater than the cost for an individual without a diagnosis of dementia.",
    "(g) While scientists have made great strides in understanding Alzheimer’s disease and other causes of dementia, there is no known prevention or cure at this time.",
    "(h) It is the intent of the Legislature, in enacting this article, to establish a systematic program for the conduct of research regarding the cause, prevention, diagnosis, cure, and treatment of Alzheimer’s disease and related disorders. The outcome of this research may have direct effects and consequences on the development of a comprehensive system that will provide diagnoses and treatment to victims of those health problems. This program shall award grants to eligible physicians, hospitals, laboratories, educational institutions, and other organizations and persons for the purpose of enabling those organizations and persons to conduct research."]
  -- CA:18762@RTC18762.19933126
  | .fund18762 =>
    ["For the purposes of this article, “research” shall include, but not be limited to, expenditures to develop and advance the understanding, techniques, and modalities effective in the care, treatment, and cure of Alzheimer’s victims and their families."]
  -- CA:18773@RTC18773.19933126
  | .fund18773 =>
    ["(a) All money transferred to the California Seniors Special Fund pursuant to Section 18771 shall, upon appropriation, be allocated as follows:",
    "(1) To the Franchise Tax Board and the Controller for reimbursement of all costs incurred by the Franchise Tax Board and the Controller in connection with their duties under this article.",
    "(2) To the California Commission on Aging, the sum of eighty thousand dollars ($80,000) in each fiscal year, or the balance of the fund if less than that amount remains for the operational support of the Area Agency on Aging Advisory Council of California (TACC) for its advocacy efforts on behalf of the senior citizens of California.",
    "(3) The balance, if any, to the California Department of Aging for allocation on a per capita basis of individuals 60 years of age or older to the area agencies on aging for the support of direct services to senior citizens, as those services have been identified in each agency’s area plan. Each area agency on aging which elects to receive moneys from the California Seniors Special Fund shall include in their annual report a narrative describing the amount of moneys so received and the purposes for which the money was expended.",
    "(b) All moneys allocated pursuant to paragraph (2) of subdivision (a) may be carried over from the year in which they were received and encumbered in any following year.",
    "(c) The amount allocated pursuant to paragraph (2) of subdivision (a) may be adjusted annually, as determined by the Department of Finance, to reflect changes in salary adjustments, price increases, and travel reimbursement adjustments included for all state agencies in the annual Budget Act."]
  -- CA:18791@RTC18791.19933126
  | .fund18791 =>
    ["The Legislature finds and declares all of the following:",
    "(a) Breast cancer is a devastating health condition which will affect one out of nine American women during their lifetimes. Every three minutes a woman is diagnosed with breast cancer and every 12 minutes a woman dies of breast cancer. In 1992, 182,000 women in the United States will be diagnosed with breast cancer and 46,300 will die from the disease. In 1992, nearly 19,000 California women will be diagnosed with breast cancer and 7,000 will die from the disease. Periodic mammography screening has reduced breast cancer mortality by almost 50 percent. Nearly 15 percent of early tumors are not detected on mammograms. Thirty percent of all tumors found on mammograms are missed due to poorly performed or misinterpreted tests. The direct and indirect costs concerning a breast cancer diagnosis exact a huge economic toll of eight billion dollars ($8,000,000,000) a year, with the impact on the health system, the loss of worktime, the loss of women employees and lives lost to a disease that bankrupts families emotionally and economically.",
    "(b) There is no known cause, cure, or prevention at this time for breast cancer. Women are encouraged to screen themselves and be screened for breast cancer. According to some studies early detection through mammography reduces the rate of death from breast cancer by 30 to 50 percent. The state of breast cancer screening must be continually improved to identify breast tumors. Current techniques for breast cancer screening include mammography, both film screen and xerography, and ultrasound.",
    "(c) It is the intent of the Legislature in enacting this article, to establish a systematic program to conduct research regarding the cause, cure, and prevention of breast cancer. The outcome of this research may have direct effects and consequences on the development of a comprehensive system which may identify the cause, cure, and prevention of breast cancer as well as improving the screening, diagnoses and treatment of victims of breast cancer. This program shall award grants to eligible physicians, hospitals, laboratories, educational institutions, and other organizations and persons for the purpose of enabling organizations and persons to conduct research."]
  -- CA:18792@RTC18792.19933126
  | .fund18792 =>
    ["For the purpose of this article, “research” shall include, but not be limited to, expenditures to develop and advance the understanding, techniques, and modalities effective in the prevention, cure, screening, and treatment of breast cancer."]
  -- CA:18854@RTC18854.19988182
  | .fund18854 =>
    ["It is the intent of the Legislature that this article create an additional funding source for the Emergency Food Assistance Program and shall be used to supplement, not supplant, other funding sources for this program."]
  -- CA:18871@RTC18871.20031701
  | .fund18871 =>
    ["In implementing this chapter, all of the following requirements shall apply:",
    "(a) Unless otherwise specifically required by law, each voluntary contribution fund or account established by this chapter shall be included on the forms of the return through the taxable year immediately preceding the year of repeal of the article establishing that voluntary contribution fund or account.",
    "(b) Notwithstanding the repeal of any article of this chapter, the voluntary contribution fund or account specified in that article shall continue in effect until December 31 of the year of the repeal of that article, and any contribution designated pursuant to that article on a timely filed initial return for the taxable year immediately preceding the date of repeal shall be transferred and disbursed, and all costs incurred by the Franchise Tax Board and Controller in connection with the transfer and disbursement of these contribution amounts shall continue to be paid, in accordance with that article as it read immediately prior to its repeal.",
    "(c) Unless otherwise specifically required by law, a contribution made to any voluntary contribution fund or account established by this chapter shall be subject to the following provisions:",
    "(1) In the event that no designee is specified, the contribution shall, after reimbursement of the direct actual costs of the Franchise Tax Board for the collection and administration of contributions made under this article, be transferred to the General Fund.",
    "(2) In the event an individual designates a contribution to more than one account or fund listed on the tax return, and the amount available is insufficient to satisfy the total amount designated, the contribution shall be allocated among the designees on a pro rata basis.",
    "(d) (1) If the number of contingent voluntary contribution designations that are eligible to be added to the tax return for a taxable year is greater than the number of voluntary contribution designations removed, those contingent voluntary contribution designations that are eligible to be added to the tax return shall be added to the tax return in the order of the date of enactment, with the voluntary contribution designation with the earliest date of enactment to be added first.",
    "(2) For purposes of this subdivision:",
    "(A) A contingent voluntary contribution designation means a voluntary contribution designation authorized under this chapter that may not be added to the tax return until another voluntary contribution designation is removed from the tax form.",
    "(B) The date of enactment of a contingent voluntary contribution designation authorized under this chapter shall be the date the act authorizing the contingent voluntary contribution designation was filed with the Secretary of State. In the event that more than one act authorizing a contingent voluntary contribution designation is filed with the Secretary of State on the same date, the act with the lowest chapter number will be conclusively presumed to have been filed with the Secretary of State before any other act authorizing a contingent voluntary contribution designation with a higher number.",
    "(e) Notwithstanding subdivision (d), or the contingency language of an act prohibiting the addition of a contingent voluntary contribution designation until another voluntary contribution designation is removed, the Franchise Tax Board may add one or more voluntary contribution designations if the board determines that space is available on the tax return to accommodate the additional voluntary contribution designation."]
  -- CA:18872@RTC18872.1998485151
  | .fund18872 =>
    ["The Legislature finds and declares that it is important to inform taxpayers that they may make voluntary contributions to certain funds or programs, as provided on the state income tax return. The Legislature further finds and declares that many taxpayers remain unaware of the voluntary contribution check-offs on the state income tax return. Therefore, it is the intent of the Legislature to encourage all persons who prepare state income tax returns to inform their clients in writing, prior to the completion of any tax return, that they may make a contribution to any voluntary contribution check-off on the state income tax return if they so choose."]
  -- CA:18873@RTC18873.20165971
  | .fund18873 =>
    ["Notwithstanding any other law, all of the following requirements shall apply to any new voluntary tax contributions, including an extension of any existing voluntary tax contribution:",
    "(a) The words “voluntary tax contribution” shall be included as part of the name of the fund.",
    "(b) (1) The administering agency’s Internet Web site shall report the process for awarding money, the amount of money spent on administration, and an itemization of how program funds were awarded by the agency, including, but not limited to, information regarding recipients of funds.",
    "(2) An “administering agency” means the state agency or other governmental entity, other than the Franchise Tax Board and the Controller, to which funds are allocated to accomplish the purposes of the voluntary tax contribution designation.",
    "(c) (1) Except as otherwise provided in paragraph (2) or where another inoperative or repeal date is provided, the article establishing the voluntary tax contribution shall remain in effect only until January 1 of the seventh calendar year following the first appearance of the contribution on the personal income tax return, and is repealed as of December 1 of that year.",
    "(2) The minimum contribution amount that must be received for the fund to continue appearing on the tax return is two hundred fifty thousand dollars ($250,000) for the second calendar year after the first appearance of the fund on the personal income tax return and each calendar year thereafter.",
    "(d) Contributions made pursuant to the voluntary tax contribution shall be continuously appropriated from the fund to the administering agency to be spent as prescribed in the act in which the voluntary tax contribution is enacted.",
    "(e) This section shall apply only to new voluntary tax contributions, including an extension of any existing voluntary tax contribution, that take effect on or after January 2, 2017."]
  -- CA:18874@RTC18874.201725219
  | .fund18874 =>
    ["(a) Except as provided in subdivision (b) and notwithstanding any other law, the following shall apply to any voluntary tax contribution fund established by this chapter, appearing on the tax return for the 2016 taxable year, that has a minimum contribution amount requirement for the 2017 calendar year in order to continue to appear on the tax return form for the 2017 taxable year:",
    "(1) The minimum contribution amount requirement for the 2017 calendar year is equal to zero dollars ($0).",
    "(2) The minimum contribution amount requirement for the 2018 calendar year, in order to appear on the tax return form for the 2018 taxable year, means the greater of either two hundred fifty thousand dollars ($250,000), pursuant to paragraph (2) of subdivision (c) of Section 18873, or the minimum contribution amount previously determined, pursuant to the provisions of the article establishing the fund, as of September 1, 2016, that would have been for the 2017 calendar year for that fund.",
    "(b) This section does not apply to a voluntary contribution fund that is otherwise subject to repeal, pursuant to the provisions of the article establishing the fund, without regard to satisfying a minimum contribution amount requirement."]
  -- CA:18881@RTC18881.20232651
  | .fund18881 =>
    ["The Legislature finds and declares all of the following:",
    "(a) Amyotrophic lateral sclerosis (ALS), more commonly known as Lou Gehrig’s disease, is a degenerative disease of the motor nerves that causes progressive weakness of all voluntary muscles. People with ALS become unable to move, swallow, speak, and breathe without assistance, usually remaining fully aware of what is happening to them and their families.",
    "(b) ALS is a fatal disease. There is no cure and only a few drug therapies, none of which allow for meaningful life extension. Most ALS patients die within two to five years of symptom onset. Every 90 minutes someone is diagnosed with ALS, and every 90 minutes someone dies of the disease. ALS knows no racial, ethnic, or socioeconomic boundaries, often striking people at midlife and at the height of family, career, and financial responsibilities.",
    "(c) The devastating physical, emotional, and financial effects caused by the progression of ALS and the 24-hour, seven-day-a-week caregiving required impact not only the patient, but the entire family. ALS is a family disease, and the need for a coordinated effort on the part of the research and clinical care community in California is essential.",
    "(d) It is the intent of the Legislature, in enacting this article, to establish a systematic program to bring together California’s academic, clinical, and scientific infrastructure to advance our collective understanding of the causes, cures, and prevention of ALS. The outcome of this collaboration may have direct effects and consequences on the development of a comprehensive system that may identify the causes, cures, and prevention of ALS, as well as improving the screening, diagnosis, and treatment of victims of ALS. This program shall underwrite the costs of bringing together California’s physicians, hospitals, laboratories, educational institutions, and other organizations and persons for the purpose of enabling organizations and persons to advance ideas and activities that will better our understanding of ALS clinical care and explore opportunities that science can play in the diagnosis, treatment, and prevention of ALS."]
  -- US:6096
  | .ballot6096 =>
    ["Every individual (other than a nonresident alien) whose income tax liability for the taxable year is $3 or more may designate that $3 shall be paid over to the Presidential Election Campaign Fund in accordance with the provisions of section 9006(a). In the case of a joint return of husband and wife having an income tax liability of $6 or more, each spouse may designate that $3 shall be paid to the fund.",
    "For purposes of subsection (a), the income tax liability of an individual for any taxable year is the amount of the tax imposed by chapter 1 on such individual for such taxable year (as shown on his return), reduced by the sum of the credits (as shown in his return) allowable under part IV of subchapter A of chapter 1 (other than subpart C thereof).",
    "A designation under subsection (a) may be made with respect to any taxable year—",
    "at the time of filing the return of the tax imposed by chapter 1 for such taxable year, or",
    "at any other time (after the time of filing the return of the tax imposed by chapter 1 for such taxable year) specified in regulations prescribed by the Secretary.",
    "Such designation shall be made in such manner as the Secretary prescribes by regulations except that, if such designation is made at the time of filing the return of the tax imposed by chapter 1 for such taxable year, such designation shall be made either on the first page of the return or on the page bearing the taxpayer’s signature."]
  -- US:280A
  | .homeUse280A =>
    ["Except as otherwise provided in this section, in the case of a taxpayer who is an individual or an S corporation, no deduction otherwise allowable under this chapter shall be allowed with respect to the use of a dwelling unit which is used by the taxpayer during the taxable year as a residence.",
    "Subsection (a) shall not apply to any deduction allowable to the taxpayer without regard to its connection with his trade or business (or with his income-producing activity).",
    "Subsection (a) shall not apply to any item to the extent such item is allocable to a portion of the dwelling unit which is exclusively used on a regular basis—",
    "as the principal place of business for any trade or business of the taxpayer,",
    "as a place of business which is used by patients, clients, or customers in meeting or dealing with the taxpayer in the normal course of his trade or business, or",
    "in the case of a separate structure which is not attached to the dwelling unit, in connection with the taxpayer’s trade or business.",
    "In the case of an employee, the preceding sentence shall apply only if the exclusive use referred to in the preceding sentence is for the convenience of his employer. For purposes of subparagraph (A), the term “principal place of business” includes a place of business which is used by the taxpayer for the administrative or management activities of any trade or business of the taxpayer if there is no other fixed location of such trade or business where the taxpayer conducts substantial administrative or management activities of such trade or business.",
    "Subsection (a) shall not apply to any item to the extent such item is allocable to space within the dwelling unit which is used on a regular basis as a storage unit for the inventory or product samples of the taxpayer held for use in the taxpayer’s trade or business of selling products at retail or wholesale, but only if the dwelling unit is the sole fixed location of such trade or business.",
    "Subsection (a) shall not apply to any item which is attributable to the rental of the dwelling unit or portion thereof (determined after the application of subsection (e)).",
    "Subsection (a) shall not apply to any item to the extent that such item is allocable to the use of any portion of the dwelling unit on a regular basis in the taxpayer’s trade or business of providing day care for children, for individuals who have attained age 65, or for individuals who are physically or mentally incapable of caring for themselves.",
    "Subparagraph (A) shall apply to items accruing for a period only if the owner or operator of the trade or business referred to in subparagraph (A)—",
    "has applied for (and such application has not been rejected),",
    "has been granted (and such granting has not been revoked), or",
    "is exempt from having,",
    "a license, certification, registration, or approval as a day care center or as a family or group day care home under the provisions of any applicable State law. This subparagraph shall apply only to items accruing in periods beginning on or after the first day of the first month which begins more than 90 days after the date of the enactment of the Tax Reduction and Simplification Act of 1977.",
    "If a portion of the taxpayer’s dwelling unit used for the purposes described in subparagraph (A) is not used exclusively for those purposes, the amount of the expenses attributable to that portion shall not exceed an amount which bears the same ratio to the total amount of the items allocable to such portion as the number of hours the portion is used for such purposes bears to the number of hours the portion is available for use.",
    "In the case of a use described in paragraph (1), (2), or (4), and in the case of a use described in paragraph (3) where the dwelling unit is used by the taxpayer during the taxable year as a residence, the deductions allowed under this chapter for the taxable year by reason of being attributed to such use shall not exceed the excess of—",
    "the gross income derived from such use for the taxable year, over",
    "the sum of—",
    "the deductions allocable to such use which are allowable under this chapter for the taxable year whether or not such unit (or portion thereof) was so used, and",
    "the deductions allocable to the trade or business (or rental activity) in which such use occurs (but which are not allocable to such use) for such taxable year.",
    "Any amount not allowable as a deduction under this chapter by reason of the preceding sentence shall be taken into account as a deduction (allocable to such use) under this chapter for the succeeding taxable year. Any amount taken into account for any taxable year under the preceding sentence shall be subject to the limitation of the 1st sentence of this paragraph whether or not the dwelling unit is used as a residence during such taxable year.",
    "Paragraphs (1) and (3) shall not apply to any item which is attributable to the rental of the dwelling unit (or any portion thereof) by the taxpayer to his employer during any period in which the taxpayer uses the dwelling unit (or portion) in performing services as an employee of the employer.",
    "For purposes of this section, a taxpayer uses a dwelling unit during the taxable year as a residence if he uses such unit (or portion thereof) for personal purposes for a number of days which exceeds the greater of—",
    "14 days, or",
    "10 percent of the number of days during such year for which such unit is rented at a fair rental.",
    "For purposes of subparagraph (B), a unit shall not be treated as rented at a fair rental for any day for which it is used for personal purposes.",
    "For purposes of this section, the taxpayer shall be deemed to have used a dwelling unit for personal purposes for a day if, for any part of such day, the unit is used—",
    "for personal purposes by the taxpayer or any other person who has an interest in such unit, or by any member of the family (as defined in section 267(c)(4)) of the taxpayer or such other person;",
    "by any individual who uses the unit under an arrangement which enables the taxpayer to use some other dwelling unit (whether or not a rental is charged for the use of such other unit); or",
    "by any individual (other than an employee with respect to whose use section 119 applies), unless for such day the dwelling unit is rented for a rental which, under the facts and circumstances, is fair rental.",
    "The Secretary shall prescribe regulations with respect to the circumstances under which use of the unit for repairs and annual maintenance will not constitute personal use under this paragraph, except that if the taxpayer is engaged in repair and maintenance on a substantially full time basis for any day, such authority shall not allow the Secretary to treat a dwelling unit as being used for personal use by the taxpayer on such day merely because other individuals who are on the premises on such day are not so engaged.",
    "A taxpayer shall not be treated as using a dwelling unit for personal purposes by reason of a rental arrangement for any period if for such period such dwelling unit is rented, at a fair rental, to any person for use as such person’s principal residence.",
    "Subparagraph (A) shall apply to a rental to a person who has an interest in the dwelling unit only if such rental is pursuant to a shared equity financing agreement.",
    "In the case of a rental pursuant to a shared equity financing agreement, fair rental shall be determined as of the time the agreement is entered into and by taking into account the occupant’s qualified ownership interest.",
    "For purposes of this paragraph, the term “shared equity financing agreement” means an agreement under which—",
    "2 or more persons acquire qualified ownership interests in a dwelling unit, and",
    "the person (or persons) holding 1 or more of such interests—",
    "is entitled to occupy the dwelling unit for use as a principal residence, and",
    "is required to pay rent to 1 or more other persons holding qualified ownership interests in the dwelling unit.",
    "For purposes of this paragraph, the term “qualified ownership interest” means an undivided interest for more than 50 years in the entire dwelling unit and appurtenant land being acquired in the transaction to which the shared equity financing agreement relates.",
    "For purposes of applying subsection (c)(5) to deductions allocable to a qualified rental period, a taxpayer shall not be considered to have used a dwelling unit for personal purposes for any day during the taxable year which occurs before or after a qualified rental period described in subparagraph (B)(i), or before a qualified rental period described in subparagraph (B)(ii), if with respect to such day such unit constitutes the principal residence (within the meaning of section 121) of the taxpayer.",
    "For purposes of subparagraph (A), the term “qualified rental period” means a consecutive period of—",
    "12 or more months which begins or ends in such taxable year, or",
    "less than 12 months which begins in such taxable year and at the end of which such dwelling unit is sold or exchanged, and",
    "for which such unit is rented, or is held for rental, at a fair rental.",
    "In any case where a taxpayer who is an individual or an S corporation uses a dwelling unit for personal purposes on any day during the taxable year (whether or not he is treated under this section as using such unit as a residence), the amount deductible under this chapter with respect to expenses attributable to the rental of the unit (or portion thereof) for the taxable year shall not exceed an amount which bears the same relationship to such expenses as the number of days during each year that the unit (or portion thereof) is rented at a fair rental bears to the total number of days during such year that the unit (or portion thereof) is used.",
    "This subsection shall not apply with respect to deductions which would be allowable under this chapter for the taxable year whether or not such unit (or portion thereof) was rented.",
    "For purposes of this section—",
    "The term “dwelling unit” includes a house, apartment, condominium, mobile home, boat, or similar property, and all structures or other property appurtenant to such dwelling unit.",
    "The term “dwelling unit” does not include that portion of a unit which is used exclusively as a hotel, motel, inn, or similar establishment.",
    "In the case of an S corporation, subparagraphs (A) and (B) of subsection (d)(2) shall be applied by substituting “any shareholder of the S corporation” for “the taxpayer” each place it appears.",
    "If subsection (a) applies with respect to any dwelling unit (or portion thereof) for the taxable year—",
    "section 183 (relating to activities not engaged in for profit) shall not apply to such unit (or portion thereof) for such year, but",
    "such year shall be taken into account as a taxable year for purposes of applying subsection (d) of section 183 (relating to 5-year presumption).",
    "Nothing in this section shall be construed to disallow any deduction allowable under section 162(a)(2) (or any deduction which meets the tests of section 162(a)(2) but is allowable under another provision of this title) by reason of the taxpayer’s being away from home in the pursuit of a trade or business (other than the trade or business of renting dwelling units).",
    "Notwithstanding any other provision of this section or section 183, if a dwelling unit is used during the taxable year by the taxpayer as a residence and such dwelling unit is actually rented for less than 15 days during the taxable year, then—",
    "no deduction otherwise allowable under this chapter because of the rental use of such dwelling unit shall be allowed, and",
    "the income derived from such use for the taxable year shall not be included in the gross income of such taxpayer under section 61."]
  -- US:176
  | .subsidiary176 =>
    ["In the case of a domestic corporation, there shall be allowed as a deduction amounts (to the extent not compensated for) paid or incurred pursuant to an agreement entered into under section 3121( l ) with respect to services performed by United States citizens employed by foreign subsidiary corporations. Any reimbursement of any amount previously allowed as a deduction under this section shall be included in gross income for the taxable year in which received."]
  -- US:178
  | .leaseTerm178 =>
    ["In determining the amount of the deduction allowable to a lessee for exhaustion, wear and tear, obsolescence, or amortization in respect of any cost of acquiring the lease, the term of the lease shall be treated as including all renewal options (and any other period for which the parties reasonably expect the lease to be renewed) if less than 75 percent of such cost is attributable to the period of the term of the lease remaining on the date of its acquisition.",
    "For purposes of subsection (a), in determining the period of the term of the lease remaining on the date of acquisition, there shall not be taken into account any period for which the lease may subsequently be renewed, extended, or continued pursuant to an option exercisable by the lessee."]
  -- US:186
  | .damage186 =>
    ["If a compensatory amount which is included in gross income is received or accrued during the taxable year for a compensable injury, there shall be allowed as a deduction for the taxable year an amount equal to the lesser of—",
    "the amount of such compensatory amount, or",
    "the amount of the unrecovered losses sustained as a result of such compensable injury.",
    "For purposes of this section, the term “compensable injury” means—",
    "injuries sustained as a result of an infringement of a patent issued by the United States,",
    "injuries sustained as a result of a breach of contract or a breach of fiduciary duty or relationship, or",
    "injuries sustained in business, or to property, by reason of any conduct forbidden in the antitrust laws for which a civil action may be brought under section 4 of the Act entitled “An Act to supplement existing laws against unlawful restraints and monopolies, and for other purposes”, approved October 15, 1914 (commonly known as the Clayton Act).",
    "For purposes of this section, the term “compensatory amount” means the amount received or accrued during the taxable year as damages as a result of an award in, or in settlement of, a civil action for recovery for a compensable injury, reduced by any amounts paid or incurred in the taxable year in securing such award or settlement.",
    "For purposes of this section, the amount of any unrecovered loss sustained as a result of any compensable injury is—",
    "the sum of the amount of the net operating losses (as determined under section 172) for each taxable year in whole or in part within the injury period, to the extent that such net operating losses are attributable to such compensable injury, reduced by",
    "the sum of—",
    "the amount of the net operating losses described in subparagraph (A) which were allowed for any prior taxable year as a deduction under section 172 as a net operating loss carryback or carryover to such taxable year, and",
    "the amounts allowed as a deduction under subsection (a) for any prior taxable year for prior recoveries of compensatory amounts for such compensable injury.",
    "For purposes of paragraph (1), the injury period is—",
    "with respect to any infringement of a patent, the period in which such infringement occurred,",
    "with respect to a breach of contract or breach of fiduciary duty or relationship, the period during which amounts would have been received or accrued but for the breach of contract or breach of fiduciary duty or relationship, and",
    "with respect to injuries sustained by reason of any conduct forbidden in the antitrust laws, the period in which such injuries were sustained.",
    "For purposes of paragraph (1)—",
    "a net operating loss for any taxable year shall be treated as attributable to a compensable injury to the extent of the compensable injury sustained during such taxable year, and",
    "if only a portion of a net operating loss for any taxable year is attributable to a compensable injury, such portion shall (in applying section 172 for purposes of this section) be considered to be a separate net operating loss for such year to be applied after the other portion of such net operating loss.",
    "If for the taxable year in which a compensatory amount is received or accrued any portion of a net operating loss carryover to such year is attributable to the compensable injury for which such amount is received or accrued, such portion of such net operating loss carryover shall be reduced by an amount equal to—",
    "the deduction allowed under subsection (a) with respect to such compensatory amount, reduced by",
    "any portion of the unrecovered losses sustained as a result of the compensable injury with respect to which the period for carryover under section 172 has expired."]
  -- US:192
  | .mineClaims192 =>
    ["There is allowed as a deduction for the taxable year an amount equal to the sum of the amounts contributed by the taxpayer during the taxable year to or under a trust or trusts described in section 501(c)(21).",
    "The maximum amount of the deduction allowed by subsection (a) for any taxpayer for any taxable year shall not exceed the greater of—",
    "the amount necessary to fund (with level funding) the remaining unfunded liability of the taxpayer for black lung claims filed (or expected to be filed) by (or with respect to) past or present employees of the taxpayer, or",
    "the aggregate amount necessary to increase each trust described in section 501(c)(21) to the amount required to pay all amounts payable out of such trust for the taxable year.",
    "The amounts described in subsection (b) shall be determined by using reasonable actuarial methods and assumptions which are not inconsistent with regulations prescribed by the Secretary.",
    "Except as provided in subparagraph (C), the funding period for purposes of subsection (b)(1) shall be the greater of—",
    "the average remaining working life of miners who are present employees of the taxpayer, or",
    "10 taxable years.",
    "For purposes of the preceding sentence, the term “miner” has the same meaning as such term has when used in section 402(d) of the Black Lung Benefits Act ( 30 U.S.C. 902(d) ).",
    "To the extent that—",
    "regulations prescribed by the Secretary provide for a different period, or",
    "the Secretary consents to a different period proposed by the taxpayer,",
    "such different period shall be substituted for the funding period provided in subparagraph (B).",
    "In determining the amounts described in subsection (b), only those black lung benefit claims the payment of which is expected to be made from the trust shall be taken into account.",
    "For purposes of this section, a taxpayer shall be deemed to have made a payment of a contribution on the last day of a taxable year if the payment is on account of that taxable year and is made not later than the time prescribed by law for filing the return for that taxable year (including extensions thereof).",
    "No deduction shall be allowed under subsection (a) with respect to any contribution to a trust described in section 501(c)(21) other than a contribution in cash or in items in which such trust may invest under subclause (II) of section 501(c)(21)(A)(ii).",
    "No deduction shall be allowed under section 162(a) with respect to any liability taken into account in determining the deduction under subsection (a) of this section of the taxpayer (or a predecessor).",
    "If the amount of the deduction determined under subsection (a) for the taxable year (without regard to the limitation imposed by subsection (b)) with respect to a trust exceeds the limitation imposed by subsection (b) for the taxable year, the excess shall be carried over to the succeeding taxable year and treated as contributed to the trust during that year.",
    "For purposes of this section, the term “black lung benefit claim” means a claim for compensation for disability or death due to pneumoconiosis under part C of title IV of the Federal Mine Safety and Health Act of 1977 or under any State law providing for such compensation."]
  -- US:194A
  | .withdraw194A =>
    ["There shall be allowed as a deduction for the taxable year an amount equal to the amount—",
    "which is contributed by an employer to a trust described in section 501(c)(22) (relating to withdrawal liability payment fund) which meets the requirements of section 4223(h) of the Employee Retirement Income Security Act of 1974, and",
    "which is properly allocable to such taxable year.",
    "In the case of a contribution described in subsection (a) which relates to any specified period of time which includes more than one taxable year, the amount properly allocable to any taxable year in such period shall be determined by prorating such amounts to such taxable years under regulations prescribed by the Secretary.",
    "No deduction shall be allowed under subsection (a) with respect to any contribution described in subsection (a) which does not relate to any specified period of time."]
  -- US:276
  | .political276 =>
    ["No deduction otherwise allowable under this chapter shall be allowed for any amount paid or incurred for—",
    "advertising in a convention program of a political party, or in any other publication if any part of the proceeds of such publication directly or indirectly inures (or is intended to inure) to or for the use of a political party or a political candidate,",
    "admission to any dinner or program, if any part of the proceeds of such dinner or program directly or indirectly inures (or is intended to inure) to or for the use of a political party or a political candidate, or",
    "admission to an inaugural ball, inaugural gala, inaugural parade, or inaugural concert, or to any similar event which is identified with a political party or a political candidate.",
    "For purposes of this section—",
    "The term “political party” means—",
    "a political party;",
    "a National, State, or local committee of a political party; or",
    "a committee, association, or organization, whether incorporated or not, which directly or indirectly accepts contributions (as defined in section 271(b)(2)) or make expenditures (as defined in section 271(b)(3)) for the purpose of influencing or attempting to influence the selection, nomination, or election of any individual to any Federal, State, or local elective public office, or the election of presidential and vice-presidential electors, whether or not such individual or electors are selected, nominated, or elected.",
    "Proceeds shall be treated as inuring to or for the use of a political candidate only if—",
    "such proceeds may be used directly or indirectly for the purpose of furthering his candidacy for selection, nomination, or election to any elective public office, and",
    "such proceeds are not received by such candidate in the ordinary course of a trade or business (other than the trade or business of holding elective public office).",
    "For disallowance of certain entertainment, etc., expenses, see section 274."]
  -- US:281
  | .terminal281 =>
    ["In computing the taxable income of a terminal railroad corporation—",
    "such corporation shall not be considered to have received or accrued—",
    "the portion of any liability of any railroad corporation, with respect to related terminal services provided by such corporation, which is discharged by crediting such liability with an amount of related terminal income, or",
    "the portion of any charge which would be made by such corporation for related terminal services provided by it, but which is not made as a result of taking related terminal income into account in computing such charge; and",
    "no deduction otherwise allowable under this chapter shall be disallowed as a result of any discharge of liability described in subparagraph (A)(i) or as a result of any computation of charges in the manner described in subparagraph (A)(ii).",
    "In the case of any taxable year ending after the date of the enactment of this section, paragraph (1) shall not apply to the extent that it would (but for this paragraph) operate to create (or increase) a net operating loss for the terminal railroad corporation for the taxable year.",
    "Subject to the limitation in subsection (a)(2), in computing the taxable income of any shareholder of a terminal railroad corporation, no amount shall be considered to have been received or accrued or paid or incurred by such shareholder as a result of any discharge of liability described in subsection (a)(1)(A)(i) or as a result of any computation of charges in the manner described in subsection (a)(1)(A)(ii).",
    "In the case of any taxable year, subsections (a) and (b) shall apply with respect to any discharge of liability described in subsection (a)(1)(A)(i), and to any computation of charges in the manner described in subsection (a)(1)(A)(ii), only if such discharge or computation (as the case may be) was provided for in a written agreement, to which all of the shareholders of the terminal railroad corporation were parties, entered into before the beginning of such taxable year.",
    "For purposes of this section—",
    "The term “terminal railroad corporation” means a domestic railroad corporation which is not a member, other than as a common parent corporation, of an affiliated group (as defined in section 1504) and—",
    "all of the shareholders of which are rail carriers subject to part A of subtitle IV of title 49;",
    "the primary business of which is the providing of railroad terminal and switching facilities and services to rail carriers subject to part A of subtitle IV of title 49 and to the shippers and passengers of such railroad corporations;",
    "a substantial part of the services of which for the taxable year is rendered to one or more of its shareholders; and",
    "each shareholder of which computes its taxable income on the basis of a taxable year beginning or ending on the same day that the taxable year of the terminal railroad corporation begins or ends.",
    "The term “related terminal income” means the income (determined in accordance with regulations prescribed by the Secretary) of a terminal railroad corporation derived—",
    "from services or facilities of a character ordinarily and regularly provided by terminal railroad corporations for railroad corporations or for the employees, passengers, or shippers of railroad corporations;",
    "from the use by persons other than railroad corporations of portions of a facility, or a service, which is used primarily for railroad purposes;",
    "from any railroad corporation for services or facilities provided by such terminal railroad corporation in connection with railroad operations; and",
    "from the United States in payment for facilities or services in connection with mail handling.",
    "For purposes of subparagraph (B), a substantial addition, constructed after the date of the enactment of this section, to a facility shall be treated as a separate facility.",
    "The term “related terminal services” includes only services, and the use of facilities, taken into account in computing related terminal income.",
    "The Secretary shall prescribe such regulations as may be necessary to carry out the purposes of this section."]
  -- US:179B
  | .sulfur179B =>
    ["In the case of a small business refiner (as defined in section 45H(c)(1)) which elects the application of this section, there shall be allowed as a deduction an amount equal to 75 percent of qualified costs (as defined in section 45H(c)(2)) which are paid or incurred by the taxpayer during the taxable year and which are properly chargeable to capital account.",
    "In the case of a small business refiner with average daily domestic refinery runs for the 1-year period ending on December 31, 2002 , in excess of 155,000 barrels, the number of percentage points described in subsection (a) shall be reduced (not below zero) by the product of such number (before the application of this subsection) and the ratio of such excess to 50,000 barrels.",
    "For purposes of this title, the basis of any property shall be reduced by the portion of the cost of such property taken into account under subsection (a).",
    "For purposes of section 1245, the amount of the deduction allowable under subsection (a) with respect to any property which is of a character subject to the allowance for depreciation shall be treated as a deduction allowed for depreciation under section 167.",
    "Section 280B shall not apply to amounts which are treated as expenses under this section.",
    "If—",
    "a small business refiner to which subsection (a) applies is an organization to which part I of subchapter T applies, and",
    "one or more persons directly holding an ownership interest in the refiner are organizations to which part I of subchapter T apply,",
    "the refiner may elect to allocate all or a portion of the deduction allowable under subsection (a) to such persons. Such allocation shall be equal to the person’s ratable share of the total amount allocated, determined on the basis of the person’s ownership interest in the taxpayer. The taxable income of the refiner shall not be reduced under section 1382 by reason of any amount to which the preceding sentence applies.",
    "An election under paragraph (1) for any taxable year shall be made on a timely filed return for such year. Such election, once made, shall be irrevocable for such taxable year.",
    "If any portion of the deduction available under subsection (a) is allocated to owners under paragraph (1), the cooperative shall provide any owner receiving an allocation written notice of the amount of the allocation. Such notice shall be provided before the date on which the return described in paragraph (2) is due."]
  -- US:179C
  | .refinery179C =>
    ["A taxpayer may elect to treat 50 percent of the cost of any qualified refinery property as an expense which is not chargeable to capital account. Any cost so treated shall be allowed as a deduction for the taxable year in which the qualified refinery property is placed in service.",
    "An election under this section for any taxable year shall be made on the taxpayer’s return of the tax imposed by this chapter for the taxable year. Such election shall be made in such manner as the Secretary may by regulations prescribe.",
    "Any election made under this section may not be revoked except with the consent of the Secretary.",
    "The term “qualified refinery property” means any portion of a qualified refinery—",
    "the original use of which commences with the taxpayer,",
    "which is placed in service by the taxpayer after the date of the enactment of this section and before January 1, 2014 ,",
    "in the case any portion of a qualified refinery (other than a qualified refinery which is separate from any existing refinery), which meets the requirements of subsection (e),",
    "which meets all applicable environmental laws in effect on the date such portion was placed in service,",
    "no written binding contract for the construction of which was in effect on or before June 14, 2005 , and",
    "the construction of which is subject to a written binding construction contract entered into before January 1, 2010 ,",
    "which is placed in service before January 1, 2010 , or",
    "in the case of self-constructed property, the construction of which began after June 14, 2005 , and before January 1, 2010 .",
    "For purposes of paragraph (1)(A), if property is—",
    "originally placed in service after the date of the enactment of this section by a person, and",
    "sold and leased back by such person within 3 months after the date such property was originally placed in service,",
    "such property shall be treated as originally placed in service not earlier than the date on which such property is used under the leaseback referred to in subparagraph (B).",
    "A waiver under the Clean Air Act shall not be taken into account in determining whether the requirements of paragraph (1)(D) are met.",
    "For purposes of this section, the term “qualified refinery” means any refinery located in the United States which is designed to serve the primary purpose of processing liquid fuel from crude oil or qualified fuels (as defined in section 45K(c)), or directly from shale or tar sands.",
    "The requirements of this subsection are met if the portion of the qualified refinery—",
    "enables the existing qualified refinery to increase total volume output (determined without regard to asphalt or lube oil) by 5 percent or more on an average daily basis, or",
    "enables the existing qualified refinery to process shale, tar sands, or qualified fuels (as defined in section 45K(c)) at a rate which is equal to or greater than 25 percent of the total throughput of such qualified refinery on an average daily basis.",
    "No deduction shall be allowed under subsection (a) for any qualified refinery property—",
    "the primary purpose of which is for use as a topping plant, asphalt plant, lube oil facility, crude or product terminal, or blending facility, or",
    "which is built solely to comply with consent decrees or projects mandated by Federal, State, or local governments.",
    "If—",
    "a taxpayer to which subsection (a) applies is an organization to which part I of subchapter T applies, and",
    "one or more persons directly holding an ownership interest in the taxpayer are organizations to which part I of subchapter T apply,",
    "the taxpayer may elect to allocate all or a portion of the deduction allowable under subsection (a) to such persons. Such allocation shall be equal to the person’s ratable share of the total amount allocated, determined on the basis of the person’s ownership interest in the taxpayer. The taxable income of the taxpayer shall not be reduced under section 1382 by reason of any amount to which the preceding sentence applies.",
    "An election under paragraph (1) for any taxable year shall be made on a timely filed return for such year. Such election, once made, shall be irrevocable for such taxable year.",
    "If any portion of the deduction available under subsection (a) is allocated to owners under paragraph (1), the cooperative shall provide any owner receiving an allocation written notice of the amount of the allocation. Such notice shall be provided before the date on which the return described in paragraph (2) is due.",
    "No deduction shall be allowed under subsection (a) to any taxpayer for any taxable year unless such taxpayer files with the Secretary a report containing such information with respect to the operation of the refineries of the taxpayer as the Secretary shall require."]
  -- US:179D
  | .building179D =>
    ["There shall be allowed as a deduction an amount equal to the cost of energy efficient commercial building property placed in service during the taxable year.",
    "The deduction under subsection (a) with respect to any building for any taxable year shall not exceed the excess (if any) of—",
    "the product of—",
    "the applicable dollar value, and",
    "the square footage of the building, over",
    "the aggregate amount of the deductions under subsections (a) and (f) with respect to the building for the 3 taxable years immediately preceding such taxable year (or, in the case of any such deduction allowable to a person other than the taxpayer, for any taxable year ending during the 4-taxable-year period ending with such taxable year).",
    "For purposes of paragraph (1)(A)(i), the applicable dollar value shall be an amount equal to $0.50 increased (but not above $1.00) by $0.02 for each percentage point by which the total annual energy and power costs for the building are certified to be reduced by a percentage greater than 25 percent.",
    "In the case of any property which satisfies the requirements of subparagraph (B), paragraph (2) shall be applied by substituting “$2.50” for “$0.50”, “$.10” for “$.02”, and “$5.00” for “$1.00”.",
    "In the case of any energy efficient commercial building property, energy efficient building retrofit property, or property installed pursuant to a qualified retrofit plan, such property shall meet the requirements of this subparagraph if—",
    "installation of such property begins prior to the date that is 60 days after the Secretary publishes guidance with respect to the requirements of paragraphs (4)(A) and (5), or",
    "installation of such property satisfies the requirements of paragraphs (4)(A) and (5).",
    "The requirements described in this subparagraph with respect to any property are that the taxpayer shall ensure that any laborers and mechanics employed by the taxpayer or any contractor or subcontractor in the installation of any property shall be paid wages at rates not less than the prevailing rates for construction, alteration, or repair of a similar character in the locality in which such property is located as most recently determined by the Secretary of Labor, in accordance with subchapter IV of chapter 31 of title 40, United States Code.",
    "Rules similar to the rules of section 45(b)(7)(B) shall apply.",
    "Rules similar to the rules of section 45(b)(8) shall apply.",
    "The Secretary shall issue such regulations or other guidance as the Secretary determines necessary to carry out the purposes of this subsection, including regulations or other guidance which provides for requirements for recordkeeping or information reporting for purposes of administering the requirements of this subsection.",
    "For purposes of this section—",
    "The term “energy efficient commercial building property” means property—",
    "with respect to which depreciation (or amortization in lieu of depreciation) is allowable,",
    "which is installed on or in any building which is—",
    "located in the United States, and",
    "within the scope of Reference Standard 90.1,",
    "which is installed as part of—",
    "the interior lighting systems,",
    "the heating, cooling, ventilation, and hot water systems, or",
    "the building envelope, and",
    "which is certified in accordance with subsection (d)(5) as being installed as part of a plan designed to reduce the total annual energy and power costs with respect to the interior lighting systems, heating, cooling, ventilation, and hot water systems of the building by 25 percent or more in comparison to a reference building which meets the minimum requirements of Reference Standard 90.1 using methods of calculation under subsection (d)(1).",
    "The term “Reference Standard 90.1” means, with respect to any property, the more recent of—",
    "Standard 90.1-2007 published by the American Society of Heating, Refrigerating, and Air Conditioning Engineers and the Illuminating Engineering Society of North America, or",
    "the most recent Standard 90.1 published by the American Society of Heating, Refrigerating, and Air Conditioning Engineers and the Illuminating Engineering Society of North America for which the Department of Energy has issued a final determination and which has been affirmed by the Secretary, after consultation with the Secretary of Energy, for purposes of this section not later than the date that is 4 years before the date such property is placed in service.",
    "The Secretary, after consultation with the Secretary of Energy, shall promulgate regulations which describe in detail methods for calculating and verifying energy and power consumption and cost with respect to any property, based on the provisions of the most recent California Nonresidential Alternative Calculation Method Approval Manual which has been affirmed by the Secretary, after consultation with the Secretary of Energy, for purposes of this section not later than the date that is 4 years before the date such property is placed in service.",
    "Any calculation under paragraph (1) shall be prepared by qualified computer software.",
    "For purposes of this paragraph, the term “qualified computer software” means software—",
    "for which the software designer has certified that the software meets all procedures and detailed methods for calculating energy and power consumption and costs as required by the Secretary,",
    "which provides such forms as required to be filed by the Secretary in connection with energy efficiency of property and the deduction allowed under this section, and",
    "which provides a notice form which documents the energy efficiency features of the building and its projected annual energy costs.",
    "In the case of energy efficient commercial building property installed on or in property owned by a specified tax-exempt entity, the Secretary shall promulgate regulations or guidance to allow the allocation of the deduction to the person primarily responsible for designing the property in lieu of the owner of such property. Such person shall be treated as the taxpayer for purposes of this section.",
    "For purposes of this paragraph, the term “specified tax-exempt entity” means—",
    "the United States, any State or political subdivision thereof, any possession of the United States, or any agency or instrumentality of any of the foregoing,",
    "an Indian tribal government (as defined in section 30D(g)(9)) or Alaska Native Corporation (as defined in section 3 of the Alaska Native Claims Settlement Act ( 43 U.S.C. 1602(m) ), 1 1 So in original. Another closing parenthesis probably should precede the comma. and",
    "any organization exempt from tax imposed by this chapter.",
    "Each certification required under this section shall include an explanation to the building owner regarding the energy efficiency features of the building and its projected annual energy costs as provided in the notice under paragraph (2)(B)(iii).",
    "The Secretary shall prescribe the manner and method for the making of certifications under this section.",
    "The Secretary shall include as part of the certification process procedures for inspection and testing by qualified individuals described in subparagraph (C) to ensure compliance of buildings with energy-savings plans and targets. Such procedures shall be comparable, given the difference between commercial and residential buildings, to the requirements in the Mortgage Industry National Accreditation Procedures for Home Energy Rating Systems.",
    "Individuals qualified to determine compliance shall be only those individuals who are recognized by an organization certified by the Secretary for such purposes.",
    "For purposes of this subtitle, if a deduction is allowed under this section with respect to any energy efficient commercial building property, the basis of such property shall be reduced by the amount of the deduction so allowed.",
    "In the case of a taxpayer which elects (at such time and in such manner as the Secretary may provide) the application of this subsection with respect to any qualified building, there shall be allowed as a deduction for the taxable year which includes the date of the qualifying final certification with respect to the qualified retrofit plan of such building, an amount equal to the lesser of—",
    "the excess described in subsection (b) (determined by substituting “energy use intensity” for “total annual energy and power costs” in paragraph (2) thereof), or",
    "the aggregate adjusted basis (determined after taking into account all adjustments with respect to such taxable year other than the reduction under subsection (e)) of energy efficient building retrofit property placed in service by the taxpayer pursuant to such qualified retrofit plan.",
    "For purposes of this subsection, the term “qualified retrofit plan” means a written plan prepared by a qualified professional which specifies modifications to a building which, in the aggregate, are expected to reduce such building’s energy use intensity by 25 percent or more in comparison to the baseline energy use intensity of such building. Such plan shall provide for a qualified professional to—",
    "as of any date during the 1-year period ending on the date on which the property installed pursuant to such plan is placed in service, certify the energy use intensity of such building as of such date,",
    "certify the status of property installed pursuant to such plan as meeting the requirements of subparagraphs (B) and (C) of paragraph (3), and",
    "as of any date that is more than 1 year after the date on which the property installed pursuant to such plan is placed in service, certify the energy use intensity of such building as of such date.",
    "For purposes of this subsection, the term “energy efficient building retrofit property” means property—",
    "with respect to which depreciation (or amortization in lieu of depreciation) is allowable,",
    "which is installed on or in any qualified building,",
    "which is installed as part of—",
    "the interior lighting systems,",
    "the heating, cooling, ventilation, and hot water systems, or",
    "the building envelope, and",
    "which is certified in accordance with paragraph (2)(B) as meeting the requirements of subparagraphs (B) and (C).",
    "For purposes of this subsection, the term “qualified building” means any building which—",
    "is located in the United States, and",
    "was originally placed in service not less than 5 years before the establishment of the qualified retrofit plan with respect to such building.",
    "For purposes of this subsection, the term “qualifying final certification” means, with respect to any qualified retrofit plan, the certification described in paragraph (2)(C) if the energy use intensity certified in such certification is not more than 75 percent of the baseline energy use intensity of the building.",
    "For purposes of this subsection, the term “baseline energy use intensity” means the energy use intensity certified under paragraph (2)(A), as adjusted to take into account weather.",
    "For purposes of subparagraph (A), the adjustments described in such subparagraph shall be determined in such manner as the Secretary may provide.",
    "For purposes of this subsection—",
    "The term “energy use intensity” means the annualized, measured site energy use intensity determined in accordance with such regulations or other guidance as the Secretary may provide and measured in British thermal units.",
    "The term “qualified professional” means an individual who is a licensed architect or a licensed engineer and meets such other requirements as the Secretary may provide.",
    "In the case of any building with respect to which an election is made under paragraph (1), the term “energy efficient commercial building property” shall not include any energy efficient building retrofit property with respect to which a deduction is allowable under this subsection.",
    "Except as provided in clause (ii), subsection (d) shall not apply for purposes of this subsection.",
    "Rules similar to subsection (d)(3) shall apply for purposes of this subsection.",
    "In the case of a taxable year beginning after 2022, each dollar amount in subsection (b) shall be increased by an amount equal to—",
    "such dollar amount, multiplied by",
    "the cost-of-living adjustment determined under section 1(f)(3) for the calendar year in which the taxable year begins, determined by substituting “calendar year 2021” for “calendar year 2016” in subparagraph (A)(ii) thereof.",
    "Any increase determined under the preceding sentence which is not a multiple of 1 cent shall be rounded to the nearest cent.",
    "The Secretary shall promulgate such regulations as necessary—",
    "to take into account new technologies regarding energy efficiency and renewable energy for purposes of determining energy efficiency and savings under this section, and",
    "to provide for a recapture of the deduction allowed under this section if the plan described in subsection (c)(1)(D) is not fully implemented.",
    "This section shall not apply with respect to property the construction of which begins after June 30, 2026 ."]
  -- US:179E
  | .safety179E =>
    ["A taxpayer may elect to treat 50 percent of the cost of any qualified advanced mine safety equipment property as an expense which is not chargeable to capital account. Any cost so treated shall be allowed as a deduction for the taxable year in which the qualified advanced mine safety equipment property is placed in service.",
    "An election under this section for any taxable year shall be made on the taxpayer’s return of the tax imposed by this chapter for the taxable year. Such election shall specify the advanced mine safety equipment property to which the election applies and shall be made in such manner as the Secretary may by regulations prescribe.",
    "Any election made under this section may not be revoked except with the consent of the Secretary.",
    "For purposes of this section, the term “qualified advanced mine safety equipment property” means any advanced mine safety equipment property for use in any underground mine located in the United States—",
    "the original use of which commences with the taxpayer, and",
    "which is placed in service by the taxpayer after the date of the enactment of this section.",
    "For purposes of this section, the term “advanced mine safety equipment property” means any of the following:",
    "Emergency communication technology or device which is used to allow a miner to maintain constant communication with an individual who is not in the mine.",
    "Electronic identification and location device which allows an individual who is not in the mine to track at all times the movements and location of miners working in or at the mine.",
    "Emergency oxygen-generating, self-rescue device which provides oxygen for at least 90 minutes.",
    "Pre-positioned supplies of oxygen which (in combination with self-rescue devices) can be used to provide each miner on a shift, in the event of an accident or other event which traps the miner in the mine or otherwise necessitates the use of such a self-rescue device, the ability to survive for at least 48 hours.",
    "Comprehensive atmospheric monitoring system which monitors the levels of carbon monoxide, methane, and oxygen that are present in all areas of the mine and which can detect smoke in the case of a fire in a mine.",
    "No expenditures shall be taken into account under subsection (a) with respect to the portion of the cost of any property specified in an election under section 179.",
    "No deduction shall be allowed under subsection (a) to any taxpayer for any taxable year unless such taxpayer files with the Secretary a report containing such information with respect to the operation of the mines of the taxpayer as the Secretary shall require.",
    "This section shall not apply to property placed in service after December 31, 2017 ."]
  -- US:181
  | .production181 =>
    ["A taxpayer may elect to treat the cost of any qualified film or television production, any qualified live theatrical production, and any qualified sound recording production as an expense which is not chargeable to capital account. Any cost so treated shall be allowed as a deduction.",
    "Paragraph (1) shall not apply to so much of the aggregate cost of any qualified film or television production or any qualified live theatrical production as exceeds $15,000,000.",
    "In the case of any qualified film or television production or any qualified live theatrical production the aggregate cost of which is significantly incurred in an area eligible for designation as—",
    "a low-income community under section 45D, or",
    "a distressed county or isolated area of distress by the Delta Regional Authority established under section 2009aa–1 of title 7 , United States Code,",
    "subparagraph (A) shall be applied by substituting “$20,000,000” for “$15,000,000”.",
    "Paragraph (1) shall not apply to so much of the aggregate cost of any qualified sound recording production, or to so much of the aggregate, cumulative cost of all such qualified sound recording productions in the taxable year, as exceeds $150,000.",
    "With respect to the basis of any qualified film or television production, any qualified live theatrical production, or any qualified sound recording production to which an election is made under subsection (a), no other depreciation or amortization deduction shall be allowable.",
    "An election under this section with respect to any qualified film or television production, any qualified live theatrical production, or any qualified sound recording production shall be made in such manner as prescribed by the Secretary and by the due date (including extensions) for filing the taxpayer’s return of tax under this chapter for the taxable year in which costs of the production are first incurred.",
    "Any election made under this section may not be revoked without the consent of the Secretary.",
    "For purposes of this section—",
    "The term “qualified film or television production” means any production described in paragraph (2) if 75 percent of the total compensation of the production is qualified compensation.",
    "A production is described in this paragraph if such production is property described in section 168(f)(3).",
    "In the case of a television series—",
    "each episode of such series shall be treated as a separate production, and",
    "only the first 44 episodes of such series shall be taken into account.",
    "A production is not described in this paragraph if records are required under section 2257 of title 18 , United States Code, to be maintained with respect to any performer in such production.",
    "For purposes of paragraph (1)—",
    "The term “qualified compensation” means compensation for services performed in the United States by actors, production personnel, directors, and producers.",
    "The term “compensation” does not include participations and residuals (as defined in section 167(g)(7)(B)).",
    "For purposes of this section—",
    "The term “qualified live theatrical production” means any production described in paragraph (2) if 75 percent of the total compensation of the production is qualified compensation (as defined in subsection (d)(3)).",
    "A production is described in this paragraph if such production is a live staged production of a play (with or without music) which is derived from a written book or script and is produced or presented by a taxable entity in any venue which has an audience capacity of not more than 3,000 or a series of venues the majority of which have an audience capacity of not more than 3,000.",
    "In the case of multiple live staged productions—",
    "for which the election under this section would be allowable to the same taxpayer, and",
    "which are—",
    "separate phases of a production, or",
    "separate simultaneous stagings of the same production in different geographical locations (not including multiple performance locations of any one touring production),",
    "each such live staged production shall be treated as a separate production.",
    "For purposes of subparagraph (B), the term “phase” with respect to any qualified live theatrical production refers to each of the following, but only if each of the following is treated by the taxpayer as a separate activity for all purposes of this title:",
    "The initial staging of a live theatrical production.",
    "Subsequent additional stagings or touring of such production which are produced by the same producer as the initial staging.",
    "In the case of a live staged production not described in subparagraph (B) which is produced or presented by a taxable entity for not more than 10 weeks of the taxable year, subparagraph (A) shall be applied by substituting “6,500” for “3,000”.",
    "For purposes of clause (i), in the case of any taxable year of less than 12 months, the number of weeks for which a production is produced or presented shall be annualized by multiplying the number of weeks the production is produced or presented during such taxable year by 12 and dividing the result by the number of months in such taxable year.",
    "A production is not described in this paragraph if such production includes or consists of any performance of conduct described in section 2257(h)(1) of title 18 , United States Code.",
    "For purposes of this section, the term “qualified sound recording production” means a sound recording (as defined in section 101 of title 17 , United States Code) produced and recorded in the United States.",
    "For purposes of this section, rules similar to the rules of subsections (b)(2) and (c)(4) of section 194 shall apply.",
    "This section shall not apply to qualified film and television productions, qualified live theatrical productions, or qualified sound recording productions commencing after December 31, 2025 ."]
  -- CA:17201.4@RTC17201.4.200569119
  | .california17201_4 =>
    ["Section 179B of the Internal Revenue Code, relating to deductions for capital costs incurred in complying with Environmental Protection Agency sulfur regulations, shall not apply."]
  -- CA:17257@RTC17257.20101422
  | .california17257 =>
    ["Section 179C of the Internal Revenue Code, relating to election to expense certain refineries, shall not apply."]
  -- CA:17257.2@RTC17257.2.20101423
  | .california17257_2 =>
    ["Section 179D of the Internal Revenue Code, relating to energy efficient commercial buildings deduction, shall not apply."]
  -- CA:17257.4@RTC17257.4.20101424
  | .california17257_4 =>
    ["Section 179E of the Internal Revenue Code, relating to election to expense advanced mine safety equipment, shall not apply."]
  -- CA:17201.5@RTC17201.5.200569120
  | .california17201_5 =>
    ["Section 181 of the Internal Revenue Code, relating to treatment of certain qualified film and television productions, shall not apply."]
  -- US:467
  | .rent467 =>
    ["In the case of the lessor or lessee under any section 467 rental agreement, there shall be taken into account for purposes of this title for any taxable year the sum of—",
    "the amount of the rent which accrues during such taxable year as determined under subsection (b), and",
    "interest for the year on the amounts which were taken into account under this subsection for prior taxable years and which are unpaid.",
    "Except as provided in paragraph (2), the determination of the amount of the rent under any section 467 rental agreement which accrues during any taxable year shall be made—",
    "by allocating rents in accordance with the agreement, and",
    "by taking into account any rent to be paid after the close of the period in an amount determined under regulations which shall be based on present value concepts.",
    "In the case of any section 467 rental agreement to which this paragraph applies, the portion of the rent which accrues during any taxable year shall be that portion of the constant rental amount with respect to such agreement which is allocable to such taxable year.",
    "Paragraph (2) applies to any rental payment agreement if—",
    "such agreement is a disqualified leaseback or long-term agreement, or",
    "such agreement does not provide for the allocation referred to in paragraph (1)(A).",
    "For purposes of this subsection, the term “disqualified leaseback or long-term agreement” means any section 467 rental agreement if—",
    "such agreement is part of a leaseback transaction or such agreement is for a term in excess of 75 percent of the statutory recovery period for the property, and",
    "a principal purpose for providing increasing rents under the agreement is the avoidance of tax imposed by this subtitle.",
    "The Secretary shall prescribe regulations setting forth circumstances under which agreements will not be treated as disqualified leaseback or long-term agreements, including circumstances relating to—",
    "changes in amounts paid determined by reference to price indices,",
    "rents based on a fixed percentage of lessee receipts or similar amounts,",
    "reasonable rent holidays, or",
    "changes in amounts paid to unrelated 3rd parties.",
    "If—",
    "the lessor under any section 467 rental agreement disposes of any property subject to such agreement during the term of such agreement, and",
    "such agreement is a leaseback or long-term agreement to which paragraph (2) of subsection (b) did not apply,",
    "the recapture amount shall be treated as ordinary income. Such gain shall be recognized notwithstanding any other provision of this subtitle.",
    "For purposes of paragraph (1), the term “recapture amount” means the lesser of—",
    "the prior understated inclusions, or",
    "the excess of the amount realized (or in the case of a disposition other than a sale, exchange, or involuntary conversion, the fair market value of the property) over the adjusted basis of such property.",
    "The amount determined under subparagraph (B) shall be reduced by the amount of any gain treated as ordinary income on the disposition under any other provision of this subtitle.",
    "For purposes of this subsection, the term “prior understated inclusion” means the excess (if any) of—",
    "the amount which would have been taken into account by the lessor under subsection (a) for periods before the disposition if subsection (b)(2) had applied to the agreement, over",
    "the amount taken into account under subsection (a) by the lessor for periods before the disposition.",
    "For purposes of this subsection, the term “leaseback or long-term agreement” means any agreement described in subsection (b)(4)(A).",
    "Under regulations prescribed by the Secretary—",
    "exceptions similar to the exceptions applicable under section 1245 or 1250 (whichever is appropriate) shall apply for purposes of this subsection,",
    "any transferee in a disposition excepted by reason of subparagraph (A) who has a transferred basis in the property shall be treated in the same manner as the transferor, and",
    "for purposes of sections 170(e) and 751(c), amounts treated as ordinary income under this section shall be treated in the same manner as amounts treated as ordinary income under section 1245 or 1250.",
    "Except as otherwise provided in this subsection, the term “section 467 rental agreements” means any rental agreement for the use of tangible property under which—",
    "there is at least one amount allocable to the use of property during a calendar year which is to be paid after the close of the calendar year following the calendar year in which such use occurs, or",
    "there are increases in the amount to be paid as rent under the agreement.",
    "This section shall not apply to any amount to be paid for the use of property if the sum of the following amounts does not exceed $250,000—",
    "the aggregate amount of payments received as consideration for such use of property, and",
    "the aggregate value of any other consideration to be received for such use of property.",
    "For purposes of the preceding sentence, rules similar to the rules of clauses (ii) and (iii) of section 1274(c)(4)(C) shall apply.",
    "For purposes of this section—",
    "The term “constant rental amount” means, with respect to any section 467 rental agreement, the amount which, if paid as of the close of each lease period under the agreement, would result in an aggregate present value equal to the present value of the aggregate payments required under the agreement.",
    "A transaction is a leaseback transaction if it involves a leaseback to any person who had an interest in such property at any time within 2 years before such leaseback (or to a related person).",
    "In the case of: The statutory recovery period is: 3-year property 3 years 5-year property 5 years 7-year property 7 years 10-year property 10 years 15-year and 20-year property 15 years Residential rental property and nonresidential real property 19 years Any railroad grading or tunnel bore 50 years.",
    "In the case of property to which section 168 does not apply, subparagraph (A) shall be applied as if section 168 applies to such property.",
    "For purposes of computing present value and interest under subsection (a)(2), the rate used shall be equal to 110 percent of the applicable Federal rate determined under section 1274(d) (compounded semiannually) which is in effect at the time the agreement is entered into with respect to debt instruments having a maturity equal to the term of the agreement.",
    "The term “related person” has the meaning given to such term by section 465(b)(3)(C).",
    "Except as provided in regulations prescribed by the Secretary, there shall not be taken into account in computing the term of any agreement for purposes of this section any extension which is solely at the option of the lessee.",
    "Under regulations prescribed by the Secretary, rules comparable to the rules of this section shall also apply in the case of any agreement where the amount paid under the agreement for the use of property decreases during the term of the agreement.",
    "Under regulations prescribed by the Secretary, rules comparable to the rules of subsection (a)(2) shall also apply in the case of payments for services which meet requirements comparable to the requirements of subsection (d). The preceding sentence shall not apply to any amount to which section 404 or 404A (or any other provision specified in regulations) applies.",
    "The Secretary shall prescribe such regulations as may be appropriate to carry out the purposes of this section, including regulations providing for the application of this section in the case of contingent payments."]
  -- US:470
  | .tenant470 =>
    ["Except as otherwise provided in this section, a tax-exempt use loss for any taxable year shall not be allowed.",
    "Any tax-exempt use loss with respect to any tax-exempt use property which is disallowed under subsection (a) for any taxable year shall be treated as a deduction with respect to such property in the next taxable year.",
    "For purposes of this section—",
    "The term “tax-exempt use loss” means, with respect to any taxable year, the amount (if any) by which—",
    "the sum of—",
    "the aggregate deductions (other than interest) directly allocable to a tax-exempt use property, plus",
    "the aggregate deductions for interest properly allocable to such property, exceed",
    "the aggregate income from such property.",
    "The term “tax-exempt use property” has the meaning given to such term by section 168(h), except that such section shall be applied—",
    "without regard to paragraphs (1)(C) and (3) thereof, and",
    "as if section 197 intangible property (as defined in section 197), and property described in paragraph (1)(B) or (2) of section 167(f), were tangible property.",
    "Such term shall not include any property which would (but for this subparagraph) be tax-exempt use property solely by reason of section 168(h)(6).",
    "For treatment of partnerships as leases to which section 168(h) applies, see section 7701(e).",
    "This section shall not apply to any lease of property which meets the requirements of all of the following paragraphs:",
    "A lease of property meets the requirements of this paragraph if (at all times during the lease term) not more than an allowable amount of funds are—",
    "subject to any arrangement referred to in subparagraph (B), or",
    "set aside or expected to be set aside,",
    "to or for the benefit of the lessor or any lender, or to or for the benefit of the lessee to satisfy the lessee’s obligations or options under the lease. For purposes of clause (ii), funds shall be treated as set aside or expected to be set aside only if a reasonable person would conclude, based on the facts and circumstances, that such funds are set aside or expected to be set aside.",
    "The arrangements referred to in this subparagraph include a defeasance arrangement, a loan by the lessee to the lessor or any lender, a deposit arrangement, a letter of credit collateralized with cash or cash equivalents, a payment undertaking agreement, prepaid rent (within the meaning of the regulations under section 467), a sinking fund arrangement, a guaranteed investment contract, financial guaranty insurance, and any similar arrangement (whether or not such arrangement provides credit support).",
    "Except as otherwise provided in this subparagraph, the term “allowable amount” means an amount equal to 20 percent of the lessor’s adjusted basis in the property at the time the lease is entered into.",
    "To the extent provided in regulations, a higher percentage shall be permitted under clause (i) where necessary because of the credit-worthiness of the lessee. In no event may such regulations permit a percentage of more than 50 percent.",
    "If under the lease the lessee has the option to purchase the property for a fixed price or for other than the fair market value of the property (determined at the time of exercise), the allowable amount at the time such option may be exercised may not exceed 50 percent of the price at which such option may be exercised.",
    "The allowable amount shall be zero with respect to any arrangement which involves—",
    "a loan from the lessee to the lessor or a lender,",
    "any deposit received, letter of credit issued, or payment undertaking agreement entered into by a lender otherwise involved in the transaction, or",
    "in the case of a transaction which involves a lender, any credit support made available to the lessor in which any such lender does not have a claim that is senior to the lessor.",
    "For purposes of subclause (I), the term “loan” shall not include any amount treated as a loan under section 467 with respect to a section 467 rental agreement.",
    "A lease of property meets the requirements of this paragraph if—",
    "the lessor—",
    "has at the time the lease is entered into an unconditional at-risk equity investment (as determined by the Secretary) in the property of at least 20 percent of the lessor’s adjusted basis in the property as of that time, and",
    "maintains such investment throughout the term of the lease, and",
    "the fair market value of the property at the end of the lease term is reasonably expected to be equal to at least 20 percent of such basis.",
    "For purposes of subparagraph (A)(ii), the fair market value at the end of the lease term shall be reduced to the extent that a person other than the lessor bears a risk of loss in the value of the property.",
    "This paragraph shall not apply to any lease with a lease term of 5 years or less.",
    "A lease of property meets the requirements of this paragraph if there is no arrangement under which the lessee bears—",
    "any portion of the loss that would occur if the fair market value of the leased property were 25 percent less than its reasonably expected fair market value at the time the lease is terminated, or",
    "more than 50 percent of the loss that would occur if the fair market value of the leased property at the time the lease is terminated were zero.",
    "The Secretary may by regulations provide that the requirements of this paragraph are not met where the lessee bears more than a minimal risk of loss.",
    "This paragraph shall not apply to any lease with a lease term of 5 years or less.",
    "In the case of a lease—",
    "of property with a class life (as defined in section 168(i)(1)) of more than 7 years, other than fixed-wing aircraft and vessels, and",
    "under which the lessee has the option to purchase the property,",
    "the lease meets the requirements of this paragraph only if the purchase price under the option equals the fair market value of the property (determined at the time of exercise).",
    "In the case of any former tax-exempt use property—",
    "any deduction allowable under subsection (b) with respect to such property for any taxable year shall be allowed only to the extent of any net income (without regard to such deduction) from such property for such taxable year, and",
    "any portion of such unused deduction remaining after application of clause (i) shall be treated as a deduction allowable under subsection (b) with respect to such property in the next taxable year.",
    "For purposes of this subsection, the term “former tax-exempt use property” means any property which—",
    "is not tax-exempt use property for the taxable year, but",
    "was tax-exempt use property for any prior taxable year.",
    "If during the taxable year a taxpayer disposes of the taxpayer’s entire interest in tax-exempt use property (or former tax-exempt use property), rules similar to the rules of section 469(g) shall apply for purposes of this section.",
    "This section shall be applied before the application of section 469.",
    "Sections 1031(a) and 1033(a) shall not apply if—",
    "the exchanged or converted property is tax-exempt use property subject to a lease which was entered into before March 13, 2004 , and which would not have met the requirements of subsection (d) had such requirements been in effect when the lease was entered into, or",
    "the replacement property is tax-exempt use property subject to a lease which does not meet the requirements of subsection (d).",
    "In the case of property acquired by the lessor in a transaction to which section 1031 or 1033 applies, the adjusted basis of such property for purposes of this section shall be equal to the lesser of—",
    "the fair market value of the property as of the beginning of the lease term, or",
    "the amount which would be the lessor’s adjusted basis if such sections did not apply to such transaction.",
    "For purposes of this section—",
    "The terms “lessor”, “lessee”, and “lender” each include any related party (within the meaning of section 197(f)(9)(C)(i)).",
    "The term “lease term” has the meaning given to such term by section 168(i)(3).",
    "The term “lender” means, with respect to any lease, a person that makes a loan to the lessor which is secured (or economically similar to being secured) by the lease or the leased property.",
    "The term “loan” includes any similar arrangement.",
    "The Secretary shall prescribe such regulations as may be necessary or appropriate to carry out the purposes of this section, including regulations which—",
    "allow in appropriate cases the aggregation of property subject to the same lease, and",
    "provide for the determination of the allocation of interest expense for purposes of this section."]
  -- US:471
  | .method471 =>
    ["Whenever in the opinion of the Secretary the use of inventories is necessary in order clearly to determine the income of any taxpayer, inventories shall be taken by such taxpayer on such basis as the Secretary may prescribe as conforming as nearly as may be to the best accounting practice in the trade or business and as most clearly reflecting the income.",
    "A method of determining inventories shall not be treated as failing to clearly reflect income solely because it utilizes estimates of inventory shrinkage that are confirmed by a physical count only after the last day of the taxable year if—",
    "the taxpayer normally does a physical count of inventories at each location on a regular and consistent basis, and",
    "the taxpayer makes proper adjustments to such inventories and to its estimating methods to the extent such estimates are greater than or less than the actual shrinkage.",
    "In the case of any taxpayer (other than a tax shelter prohibited from using the cash receipts and disbursements method of accounting under section 448(a)(3)) which meets the gross receipts test of section 448(c) for any taxable year—",
    "subsection (a) shall not apply with respect to such taxpayer for such taxable year, and",
    "the taxpayer’s method of accounting for inventory for such taxable year shall not be treated as failing to clearly reflect income if such method either—",
    "treats inventory as non-incidental materials and supplies, or",
    "conforms to such taxpayer’s method of accounting reflected in an applicable financial statement of the taxpayer with respect to such taxable year or, if the taxpayer does not have any applicable financial statement with respect to such taxable year, the books and records of the taxpayer prepared in accordance with the taxpayer’s accounting procedures.",
    "For purposes of this subsection, the term “applicable financial statement” has the meaning given the term in section 451(b)(3).",
    "In the case of any taxpayer which is not a corporation or a partnership, the gross receipts test of section 448(c) shall be applied in the same manner as if each trade or business of such taxpayer were a corporation or partnership.",
    "Any change in method of accounting made pursuant to this subsection shall be treated for purposes of section 481 as initiated by the taxpayer and made with the consent of the Secretary.",
    "For rules relating to capitalization of direct and indirect costs of property, see section 263A."]
  -- US:472
  | .stock472 =>
    ["A taxpayer may use the method provided in subsection (b) (whether or not such method has been prescribed under section 471) in inventorying goods specified in an application to use such method filed at such time and in such manner as the Secretary may prescribe. The change to, and the use of, such method shall be in accordance with such regulations as the Secretary may prescribe as necessary in order that the use of such method may clearly reflect income.",
    "In inventorying goods specified in the application described in subsection (a), the taxpayer shall:",
    "Treat those remaining on hand at the close of the taxable year as being: First, those included in the opening inventory of the taxable year (in the order of acquisition) to the extent thereof; and second, those acquired in the taxable year;",
    "Inventory them at cost; and",
    "Treat those included in the opening inventory of the taxable year in which such method is first used as having been acquired at the same time and determine their cost by the average cost method.",
    "Subsection (a) shall apply only if the taxpayer establishes to the satisfaction of the Secretary that the taxpayer has used no procedure other than that specified in paragraphs (1) and (3) of subsection (b) in inventorying such goods to ascertain the income, profit, or loss of the first taxable year for which the method described in subsection (b) is to be used, for the purpose of a report or statement covering such taxable year—",
    "to shareholders, partners, or other proprietors, or to beneficiaries, or",
    "for credit purposes.",
    "The beginning inventory for the first taxable year for which the method described in subsection (b) is used shall be valued at cost. Any change in the inventory amount resulting from the application of the preceding sentence shall be taken into account ratably in each of the 3 taxable years beginning with the first taxable year for which the method described in subsection (b) is first used.",
    "If a taxpayer, having complied with subsection (a), uses the method described in subsection (b) for any taxable year, then such method shall be used in all subsequent taxable years unless—",
    "with the approval of the Secretary a change to a different method is authorized; or,",
    "the Secretary determines that the taxpayer has used for any such subsequent taxable year some procedure other than that specified in paragraph (1) of subsection (b) in inventorying the goods specified in the application to ascertain the income, profit, or loss of such subsequent taxable year for the purpose of a report or statement covering such taxable year (A) to shareholders, partners, or other proprietors, or beneficiaries, or (B) for credit purposes; and requires a change to a method different from that prescribed in subsection (b) beginning with such subsequent taxable year or any taxable year thereafter.",
    "If paragraph (1) or (2) of this subsection applies, the change to, and the use of, the different method shall be in accordance with such regulations as the Secretary may prescribe as necessary in order that the use of such method may clearly reflect income.",
    "The Secretary shall prescribe regulations permitting the use of suitable published governmental indexes in such manner and circumstances as determined by the Secretary for purposes of the method described in subsection (b).",
    "Except as otherwise provided in regulations, all members of the same group of financially related corporations shall be treated as 1 taxpayer for purposes of subsections (c) and (e)(2).",
    "For purposes of paragraph (1), the term “group of financially related corporations” means—",
    "any affiliated group as defined in section 1504 determined by substituting “50 percent” for “80 percent” each place it appears in section 1504(a) and without regard to section 1504(b), and",
    "any other group of corporations which consolidate or combine for purposes of financial statements."]
  -- US:473
  | .restore473 =>
    ["If, for any liquidation year—",
    "there is a qualified liquidation of goods which the taxpayer inventories under the LIFO method, and",
    "the taxpayer elects to have the provisions of this section apply with respect to such liquidation,",
    "then the gross income of the taxpayer for such taxable year shall be adjusted as provided in subsection (b).",
    "If the liquidated goods are replaced (in whole or in part) during any replacement year and such replacement is reflected in the closing inventory for such year, then the gross income for the liquidation year shall be—",
    "decreased by an amount equal to the excess of—",
    "the aggregate replacement cost of the liquidated goods so replaced during such year, over",
    "the aggregate cost of such goods reflected in the opening inventory of the liquidation year, or",
    "increased by an amount equal to the excess of—",
    "the aggregate cost reflected in such opening inventory of the liquidated goods so replaced during such year, over",
    "such aggregate replacement cost.",
    "For purposes of this section—",
    "The term “qualified liquidation” means—",
    "a decrease in the closing inventory of the liquidation year from the opening inventory of such year, but only if",
    "the taxpayer establishes to the satisfaction of the Secretary that such decrease is directly and primarily attributable to a qualified inventory interruption.",
    "The term “qualified inventory interruption” means a regulation, request, or interruption described in subparagraph (B) but only to the extent provided in the notice published pursuant to subparagraph (B).",
    "Whenever the Secretary, after consultation with the appropriate Federal officers, determines—",
    "that—",
    "any Department of Energy regulation or request with respect to energy supplies, or",
    "any embargo, international boycott, or other major foreign trade interruption,",
    "has made difficult or impossible the replacement during the liquidation year of any class of goods for any class of taxpayers, and",
    "that the application of this section to that class of goods and taxpayers is necessary to carry out the purposes of this section,",
    "he shall publish a notice of such determinations in the Federal Register, together with the period to be affected by such notice.",
    "For purposes of this section—",
    "The term “liquidation year” means the taxable year in which occurs the qualified liquidation to which this section applies.",
    "The term “replacement year” means any taxable year in the replacement period; except that such term shall not include any taxable year after the taxable year in which replacement of the liquidated goods is completed.",
    "The term “replacement period” means the shorter of—",
    "the period of the 3 taxable years following the liquidation year, or",
    "the period specified by the Secretary in a notice published in the Federal Register with respect to that qualified inventory interruption.",
    "Any period specified by the Secretary under subparagraph (B) may be modified by the Secretary in a subsequent notice published in the Federal Register.",
    "The term “LIFO method” means the method of inventorying goods described in section 472.",
    "An election under subsection (a) shall be made subject to such conditions, and in such manner and form and at such time, as the Secretary may prescribe by regulation.",
    "An election under this section shall be irrevocable and shall be binding for the liquidation year and for all determinations for prior and subsequent taxable years insofar as such determinations are affected by the adjustments under this section.",
    "For purposes of this chapter—",
    "If the closing inventory of the taxpayer for any replacement year reflects an increase over the opening inventory of such goods for such year, the goods reflecting such increase shall be considered, in the order of their acquisition, as having been acquired in replacement of the goods most recently liquidated (whether or not in a qualified liquidation) and not previously replaced.",
    "In the case of any qualified liquidation, any goods considered under paragraph (1) as having been acquired in replacement of the goods liquidated in such liquidation shall be taken into purchases and included in the closing inventory of the taxpayer for the replacement year at the inventory cost basis of the goods replaced.",
    "If—",
    "an adjustment is required under this section for any taxable year by reason of the replacement of liquidated goods during any replacement year, and",
    "the assessment of a deficiency, or the allowance of a credit or refund of an overpayment of tax attributable to such adjustment, for any taxable year, is otherwise prevented by the operation of any law or rule of law (other than section 7122, relating to compromises),",
    "then such deficiency may be assessed, or credit or refund allowed, within the period prescribed for assessing a deficiency or allowing a credit or refund for the replacement year if a notice for deficiency is mailed, or claim for refund is filed, within such period.",
    "Solely for purposes of determining interest on any overpayment or underpayment attributable to an adjustment made under this section, such overpayment or underpayment shall be treated as an overpayment or underpayment (as the case may be) for the replacement year.",
    "The Secretary shall prescribe such regulations as may be necessary to coordinate the provisions of this section with the provisions of section 472."]
  -- US:474
  | .index474 =>
    ["An eligible small business may elect to use the simplified dollar-value method of pricing inventories for purposes of the LIFO method.",
    "For purposes of this section—",
    "The simplified dollar-value method of pricing inventories is a dollar-value method of pricing inventories under which—",
    "the taxpayer maintains a separate inventory pool for items in each major category in the applicable Government price index, and",
    "the adjustment for each such separate pool is based on the change from the preceding taxable year in the component of such index for the major category.",
    "The term “applicable Government price index” means—",
    "except as provided in subparagraph (B), the Producer Price Index published by the Bureau of Labor Statistics, or",
    "in the case of a retailer using the retail method, the Consumer Price Index published by the Bureau of Labor Statistics.",
    "The term “major category” means—",
    "in the case of the Producer Price Index, any of the 2-digit standard industrial classifications in the Producer Prices Data Report, or",
    "in the case of the Consumer Price Index, any of the general expenditure categories in the Consumer Price Index Detailed Report.",
    "For purposes of this section, a taxpayer is an eligible small business for any taxable year if the average annual gross receipts of the taxpayer for the 3 preceding taxable years do not exceed $5,000,000. For purposes of the preceding sentence, rules similar to the rules of section 448(c)(3) shall apply.",
    "For purposes of this section—",
    "In the case of a taxpayer which is a member of a controlled group, all persons which are component members of such group shall be treated as 1 taxpayer for purposes of determining the gross receipts of the taxpayer.",
    "For purposes of subparagraph (A), persons shall be treated as being component members of a controlled group if such persons would be treated as a single employer under section 52.",
    "The election under this section may be made without the consent of the Secretary.",
    "The election under this section shall apply—",
    "to the taxable year for which it is made, and",
    "to all subsequent taxable years for which the taxpayer is an eligible small business,",
    "unless the taxpayer secures the consent of the Secretary to the revocation of such election.",
    "The term “LIFO method” means the method provided by section 472(b).",
    "In the case of a year of change under this section—",
    "the inventory pools shall—",
    "in the case of the 1st taxable year to which such an election applies, be established in accordance with the major categories in the applicable Government price index, or",
    "in the case of the 1st taxable year after such election ceases to apply, be established in the manner provided by regulations under section 472;",
    "the aggregate dollar amount of the taxpayer’s inventory as of the beginning of the year of change shall be the same as the aggregate dollar value as of the close of the taxable year preceding the year of change, and",
    "the year of change shall be treated as a new base year in accordance with procedures provided by regulations under section 472.",
    "For purposes of this paragraph, the year of change under this section is—",
    "the 1st taxable year to which an election under this section applies, or",
    "in the case of a cessation of such an election, the 1st taxable year after such election ceases to apply."]
  -- CA:24688@RTC24688.199387770
  | .state24688 =>
    ["Section 467 of the Internal Revenue Code, relating to certain payments for the use of property or services, shall apply, except as otherwise provided."]
  -- CA:24694@RTC24694.200569171
  | .state24694 =>
    ["Section 470 of the Internal Revenue Code, relating to limitation on deductions allocable to property used by governments or other tax-exempt entities, shall apply, except as otherwise provided."]
  -- CA:24701@RTC24701.20193933
  | .state24701 =>
    ["(a) Section 471 of the Internal Revenue Code, relating to the general rule for inventories, shall apply, except as otherwise provided.",
    "(b) (1) For taxable years beginning on or after January 1, 2019, amendments made by Section 13102(c) of the Tax Cuts and Jobs Act (Public Law 115-97) to Section 471 of the Internal Revenue Code, relating to the general rule for inventories, shall apply, except as otherwise provided.",
    "(2) (A) Any change in method of accounting made pursuant to this subdivision shall be treated for purposes of applying Section 24721, as initiated by the taxpayer and made with the consent of the Franchise Tax Board.",
    "(B) Section 13102(e)(1) of the Tax Cuts and Jobs Act (Public Law 115-97) does not apply to this subdivision.",
    "(C) Notwithstanding subparagraph (B), a taxpayer may elect to apply the provisions of this subdivision to taxable years beginning on or after January 1, 2018, and before January 1, 2019.",
    "(c) Section 472 of the Internal Revenue Code, relating to last-in, first-out inventories, shall apply, except as otherwise provided."]
  -- CA:24708@RTC24708.199387775
  | .state24708 =>
    ["Section 474 of the Internal Revenue Code, relating to simplified dollar-value LIFO method for certain small businesses, shall apply, except as otherwise provided."]
end TaxLaw.IncomeDeductionsVoluntaryGiftsLaw
