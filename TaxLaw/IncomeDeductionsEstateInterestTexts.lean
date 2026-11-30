import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.IncomeDeductionsEstateInterestLaw
open Lean

inductive Code where
  | include2033
  | include2034
  | include2035
  | include2036
  | include2037
  | include2038
  | include2039
  | include2040
  | include2041
  | include2042
  | include2043
  | include2044
  | include2045
  | include2046
  | include2514
  | include2516
  | include2518
  | include2519
  | land2031
  | period2032
  | ruralEstate
  | escapeBalance
  | witnessCounty
  | alternates
  | challengeMember
  | countiesAppeal
  | fileAfterNotice
  | retainPosting
  | collectJune
  | publishDistrict
  | costJudge
  | retainCertificate
  | licenseRenewal
  | cigaretteEffect
  | billingStart
  | utilityDeposit
  | telephoneSplit
  | serviceSurcharges
  | serviceSecurity
  | refusalCount
  | lithiumCommittee
  | motorAssessment
  | dieselSection6
  | dieselSection7
  | accountRecovery
  | exemptAnnual
  | exemptState
  | authority23771
  | authority23774
  | authority23775
  | authority23776
  | authority23777
  | authority23778
  | error
  | period
  | interest
  | suit
  | ventureFrame
  | pubFrame
  | personalPeriod
  | residentLeg
  | partYearStatus
  | labor
  | convention
  | insuredParty
  | rdpTreatment
  | stateIncorporation
  | preReform
  | timingAct
  | relatedSources
  | priceSeries
  | sec17731
  | sec17731_5
  | sec17733
  | sec17736
  | sec17737
  | sec17742
  | sec17745
  | sec17751
  | sec17752
  | sec17760_5
  | secUS_644
  | secUS_645
  | secUS_663
  | secUS_681
  | secUS_683
  | secUS_684
  | secUS_685
  | secUS_692
  | sec17855
  | sec17859
  | secUS_708
  | sec17951
  | sec17952_5
  | sec17955
  | sec18001
  | sec18002
  | sec18004
  | sec18005
  | sec18006
  | sec17935
  | sec17937
  | sec17941
  | sec17942
  | sec17944
  | sec17947
  | sec17948
  | sec17948_3
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .include2033 => "US:2033"
  | .include2034 => "US:2034"
  | .include2035 => "US:2035"
  | .include2036 => "US:2036"
  | .include2037 => "US:2037"
  | .include2038 => "US:2038"
  | .include2039 => "US:2039"
  | .include2040 => "US:2040"
  | .include2041 => "US:2041"
  | .include2042 => "US:2042"
  | .include2043 => "US:2043"
  | .include2044 => "US:2044"
  | .include2045 => "US:2045"
  | .include2046 => "US:2046"
  | .include2514 => "US:2514"
  | .include2516 => "US:2516"
  | .include2518 => "US:2518"
  | .include2519 => "US:2519"
  | .land2031 => "US:2031"
  | .period2032 => "US:2032"
  | .ruralEstate => "US:2032A"
  | .escapeBalance => "533"
  | .witnessCounty => "1609.5"
  | .alternates => "1622.5"
  | .challengeMember => "1624.4"
  | .countiesAppeal => "1751"
  | .fileAfterNotice => "3364"
  | .retainPosting => "3374"
  | .collectJune => "3437"
  | .publishDistrict => "3703"
  | .costJudge => "3798.1"
  | .retainCertificate => "4107"
  | .licenseRenewal => "11153"
  | .cigaretteEffect => "30128"
  | .billingStart => "40025"
  | .utilityDeposit => "40036"
  | .telephoneSplit => "41013"
  | .serviceSurcharges => "41024"
  | .serviceSecurity => "41041"
  | .refusalCount => "46701"
  | .lithiumCommittee => "47110"
  | .motorAssessment => "8405"
  | .dieselSection6 => "60706.1"
  | .dieselSection7 => "60707.1"
  | .accountRecovery => "8732.5"
  | .exemptAnnual => "US:6033"
  | .exemptState => "23772"
  | .authority23771 => "23771"
  | .authority23774 => "23774"
  | .authority23775 => "23775"
  | .authority23776 => "23776"
  | .authority23777 => "23777"
  | .authority23778 => "23778"
  | .error => "US:6514"
  | .period => "US:6532"
  | .interest => "US:6602"
  | .suit => "US:7405"
  | .ventureFrame => "17008"
  | .pubFrame => "17008.5"
  | .personalPeriod => "17010"
  | .residentLeg => "17014"
  | .partYearStatus => "17015.5"
  | .labor => "17020.12"
  | .convention => "17020.15"
  | .insuredParty => "17020.6"
  | .rdpTreatment => "17021.7"
  | .stateIncorporation => "17024.5"
  | .preReform => "17029.5"
  | .timingAct => "17034"
  | .relatedSources => "17037"
  | .priceSeries => "17038"
  | .sec17731 => "17731"
  | .sec17731_5 => "17731.5"
  | .sec17733 => "17733"
  | .sec17736 => "17736"
  | .sec17737 => "17737"
  | .sec17742 => "17742"
  | .sec17745 => "17745"
  | .sec17751 => "17751"
  | .sec17752 => "17752"
  | .sec17760_5 => "17760.5"
  | .secUS_644 => "US:644"
  | .secUS_645 => "US:645"
  | .secUS_663 => "US:663"
  | .secUS_681 => "US:681"
  | .secUS_683 => "US:683"
  | .secUS_684 => "US:684"
  | .secUS_685 => "US:685"
  | .secUS_692 => "US:692"
  | .sec17855 => "17855"
  | .sec17859 => "17859"
  | .secUS_708 => "US:708"
  | .sec17951 => "17951"
  | .sec17952_5 => "17952.5"
  | .sec17955 => "17955"
  | .sec18001 => "18001"
  | .sec18002 => "18002"
  | .sec18004 => "18004"
  | .sec18005 => "18005"
  | .sec18006 => "18006"
  | .sec17935 => "17935"
  | .sec17937 => "17937"
  | .sec17941 => "17941"
  | .sec17942 => "17942"
  | .sec17944 => "17944"
  | .sec17947 => "17947"
  | .sec17948 => "17948"
  | .sec17948_3 => "17948.3"

def Code.words : Code → List String
  -- US:2033
  | .include2033 =>
    ["The value of the gross estate shall include the value of all property to the extent of the interest therein of the decedent at the time of his death."]
  -- US:2034
  | .include2034 =>
    ["The value of the gross estate shall include the value of all property to the extent of any interest therein of the surviving spouse, existing at the time of the decedent’s death as dower or curtesy, or by virtue of a statute creating an estate in lieu of dower or curtesy."]
  -- US:2035
  | .include2035 =>
    ["If—",
    "the decedent made a transfer (by trust or otherwise) of an interest in any property, or relinquished a power with respect to any property, during the 3-year period ending on the date of the decedent’s death, and",
    "the value of such property (or an interest therein) would have been included in the decedent’s gross estate under section 2036, 2037, 2038, or 2042 if such transferred interest or relinquished power had been retained by the decedent on the date of his death,",
    "the value of the gross estate shall include the value of any property (or interest therein) which would have been so included.",
    "The amount of the gross estate (determined without regard to this subsection) shall be increased by the amount of any tax paid under chapter 12 by the decedent or his estate on any gift made by the decedent or his spouse during the 3-year period ending on the date of the decedent’s death.",
    "For purposes of—",
    "section 303(b) (relating to distributions in redemption of stock to pay death taxes),",
    "section 2032A (relating to special valuation of certain farms, etc., real property), and",
    "subchapter C of chapter 64 (relating to lien for taxes),",
    "the value of the gross estate shall include the value of all property to the extent of any interest therein of which the decedent has at any time made a transfer, by trust or otherwise, during the 3-year period ending on the date of the decedent’s death.",
    "An estate shall be treated as meeting the 35 percent of adjusted gross estate requirement of section 6166(a)(1) only if the estate meets such requirement both with and without the application of subsection (a).",
    "Paragraph (1) shall not apply to any transfer (other than a transfer with respect to a life insurance policy) made during a calendar year to any donee if the decedent was not required by section 6019 (other than by reason of section 6019(2)) to file any gift tax return for such year with respect to transfers to such donee.",
    "Subsection (a) and paragraph (1) of subsection (c) shall not apply to any bona fide sale for an adequate and full consideration in money or money’s worth.",
    "For purposes of this section and section 2038, any transfer from any portion of a trust during any period that such portion was treated under section 676 as owned by the decedent by reason of a power in the grantor (determined without regard to section 672(e)) shall be treated as a transfer made directly by the decedent."]
  -- US:2036
  | .include2036 =>
    ["The value of the gross estate shall include the value of all property to the extent of any interest therein of which the decedent has at any time made a transfer (except in case of a bona fide sale for an adequate and full consideration in money or money’s worth), by trust or otherwise, under which he has retained for his life or for any period not ascertainable without reference to his death or for any period which does not in fact end before his death—",
    "the possession or enjoyment of, or the right to the income from, the property, or",
    "the right, either alone or in conjunction with any person, to designate the persons who shall possess or enjoy the property or the income therefrom.",
    "For purposes of subsection (a)(1), the retention of the right to vote (directly or indirectly) shares of stock of a controlled corporation shall be considered to be a retention of the enjoyment of transferred property.",
    "For purposes of paragraph (1), a corporation shall be treated as a controlled corporation if, at any time after the transfer of the property and during the 3-year period ending on the date of the decedent’s death, the decedent owned (with the application of section 318), or had the right (either alone or in conjunction with any person) to vote, stock possessing at least 20 percent of the total combined voting power of all classes of stock.",
    "For purposes of applying section 2035 with respect to paragraph (1), the relinquishment or cessation of voting rights shall be treated as a transfer of property made by the decedent.",
    "This section shall not apply to a transfer made before March 4, 1931 ; nor to a transfer made after March 3, 1931 , and before June 7, 1932 , unless the property transferred would have been includible in the decedent’s gross estate by reason of the amendatory language of the joint resolution of March 3, 1931 ( 46 Stat. 1516 )."]
  -- US:2037
  | .include2037 =>
    ["The value of the gross estate shall include the value of all property to the extent of any interest therein of which the decedent has at any time after September 7, 1916 , made a transfer (except in case of a bona fide sale for an adequate and full consideration in money or money’s worth), by trust or otherwise, if—",
    "possession or enjoyment of the property can, through ownership of such interest, be obtained only by surviving the decedent, and",
    "the decedent has retained a reversionary interest in the property (but in the case of a transfer made before October 8, 1949 , only if such reversionary interest arose by the express terms of the instrument of transfer), and the value of such reversionary interest immediately before the death of the decedent exceeds 5 percent of the value of such property.",
    "For purposes of this section, the term “reversionary interest” includes a possibility that property transferred by the decedent—",
    "may return to him or his estate, or",
    "may be subject to a power of disposition by him,",
    "but such term does not include a possibility that the income alone from such property may return to him or become subject to a power of disposition by him. The value of a reversionary interest immediately before the death of the decedent shall be determined (without regard to the fact of the decedent’s death) by usual methods of valuation, including the use of tables of mortality and actuarial principles, under regulations prescribed by the Secretary. In determining the value of a possibility that property may be subject to a power of disposition by the decedent, such possibility shall be valued as if it were a possibility that such property may return to the decedent or his estate. Notwithstanding the foregoing, an interest so transferred shall not be included in the decedent’s gross estate under this section if possession or enjoyment of the property could have been obtained by any beneficiary during the decedent’s life through the exercise of a general power of appointment (as defined in section 2041) which in fact was exercisable immediately before the decedent’s death."]
  -- US:2038
  | .include2038 =>
    ["The value of the gross estate shall include the value of all property—",
    "To the extent of any interest therein of which the decedent has at any time made a transfer (except in case of a bona fide sale for an adequate and full consideration in money or money’s worth), by trust or otherwise, where the enjoyment thereof was subject at the date of his death to any change through the exercise of a power (in whatever capacity exercisable) by the decedent alone or by the decedent in conjunction with any other person (without regard to when or from what source the decedent acquired such power), to alter, amend, revoke, or terminate, or where any such power is relinquished during the 3 year period ending on the date of the decedent’s death.",
    "To the extent of any interest therein of which the decedent has at any time made a transfer (except in case of a bona fide sale for an adequate and full consideration in money or money’s worth), by trust or otherwise, where the enjoyment thereof was subject at the date of his death to any change through the exercise of a power, either by the decedent alone or in conjunction with any person, to alter, amend, or revoke, or where the decedent relinquished any such power during the 3 year period ending on the date of the decedent’s death. Except in the case of transfers made after June 22, 1936 , no interest of the decedent of which he has made a transfer shall be included in the gross estate under paragraph (1) unless it is includible under this paragraph.",
    "For purposes of this section, the power to alter, amend, revoke, or terminate shall be considered to exist on the date of the decedent’s death even though the exercise of the power is subject to a precedent giving of notice or even though the alteration, amendment, revocation, or termination takes effect only on the expiration of a stated period after the exercise of the power, whether or not on or before the date of the decedent’s death notice has been given or the power has been exercised. In such cases proper adjustment shall be made representing the interests which would have been excluded from the power if the decedent had lived, and for such purpose, if the notice has not been given or the power has not been exercised on or before the date of his death, such notice shall be considered to have been given, or the power exercised, on the date of his death."]
  -- US:2039
  | .include2039 =>
    ["The gross estate shall include the value of an annuity or other payment receivable by any beneficiary by reason of surviving the decedent under any form of contract or agreement entered into after March 3, 1931 (other than as insurance under policies on the life of the decedent), if, under such contract or agreement, an annuity or other payment was payable to the decedent, or the decedent possessed the right to receive such annuity or payment, either alone or in conjunction with another for his life or for any period not ascertainable without reference to his death or for any period which does not in fact end before his death.",
    "Subsection (a) shall apply to only such part of the value of the annuity or other payment receivable under such contract or agreement as is proportionate to that part of the purchase price therefor contributed by the decedent. For purposes of this section, any contribution by the decedent’s employer or former employer to the purchase price of such contract or agreement (whether or not to an employee’s trust or fund forming part of a pension, annuity, retirement, bonus or profit sharing plan) shall be considered to be contributed by the decedent if made by reason of his employment."]
  -- US:2040
  | .include2040 =>
    ["The value of the gross estate shall include the value of all property to the extent of the interest therein held as joint tenants with right of survivorship by the decedent and any other person, or as tenants by the entirety by the decedent and spouse, or deposited, with any person carrying on the banking business, in their joint names and payable to either or the survivor, except such part thereof as may be shown to have originally belonged to such other person and never to have been received or acquired by the latter from the decedent for less than an adequate and full consideration in money or money’s worth: Provided , That where such property or any part thereof, or part of the consideration with which such property was acquired, is shown to have been at any time acquired by such other person from the decedent for less than an adequate and full consideration in money or money’s worth, there shall be excepted only such part of the value of such property as is proportionate to the consideration furnished by such other person: Provided further , That where any property has been acquired by gift, bequest, devise, or inheritance, as a tenancy by the entirety by the decedent and spouse, then to the extent of one-half of the value thereof, or, where so acquired by the decedent and any other person as joint tenants with right of survivorship and their interests are not otherwise specified or fixed by law, then to the extent of the value of a fractional part to be determined by dividing the value of the property by the number of joint tenants with right of survivorship.",
    "Notwithstanding subsection (a), in the case of any qualified joint interest, the value included in the gross estate with respect to such interest by reason of this section is one-half of the value of such qualified joint interest.",
    "For purposes of paragraph (1), the term “qualified joint interest” means any interest in property held by the decedent and the decedent’s spouse as—",
    "tenants by the entirety, or",
    "joint tenants with right of survivorship, but only if the decedent and the spouse of the decedent are the only joint tenants."]
  -- US:2041
  | .include2041 =>
    ["The value of the gross estate shall include the value of all property—",
    "To the extent of any property with respect to which a general power of appointment created on or before October 21, 1942 , is exercised by the decedent—",
    "by will, or",
    "by a disposition which is of such nature that if it were a transfer of property owned by the decedent, such property would be includible in the decedent’s gross estate under sections 2035 to 2038, inclusive;",
    "but the failure to exercise such a power or the complete release of such a power shall not be deemed an exercise thereof. If a general power of appointment created on or before October 21, 1942 , has been partially released so that it is no longer a general power of appointment, the exercise of such power shall not be deemed to be the exercise of a general power of appointment if—",
    "such partial release occurred before November 1, 1951 , or",
    "the donee of such power was under a legal disability to release such power on October 21, 1942 , and such partial release occurred not later than 6 months after the termination of such legal disability.",
    "To the extent of any property with respect to which the decedent has at the time of his death a general power of appointment created after October 21, 1942 , or with respect to which the decedent has at any time exercised or released such a power of appointment by a disposition which is of such nature that if it were a transfer of property owned by the decedent, such property would be includible in the decedent’s gross estate under sections 2035 to 2038, inclusive. For purposes of this paragraph (2), the power of appointment shall be considered to exist on the date of the decedent’s death even though the exercise of the power is subject to a precedent giving of notice or even though the exercise of the power takes effect only on the expiration of a stated period after its exercise, whether or not on or before the date of the decedent’s death notice has been given or the power has been exercised.",
    "To the extent of any property with respect to which the decedent—",
    "by will, or",
    "by a disposition which is of such nature that if it were a transfer of property owned by the decedent such property would be includible in the decedent’s gross estate under section 2035, 2036, or 2037,",
    "exercises a power of appointment created after October 21, 1942 , by creating another power of appointment which under the applicable local law can be validly exercised so as to postpone the vesting of any estate or interest in such property, or suspend the absolute ownership or power of alienation of such property, for a period ascertainable without regard to the date of the creation of the first power.",
    "For purposes of subsection (a)—",
    "The term “general power of appointment” means a power which is exercisable in favor of the decedent, his estate, his creditors, or the creditors of his estate; except that—",
    "A power to consume, invade, or appropriate property for the benefit of the decedent which is limited by an ascertainable standard relating to the health, education, support, or maintenance of the decedent shall not be deemed a general power of appointment.",
    "A power of appointment created on or before October 21, 1942 , which is exercisable by the decedent only in conjunction with another person shall not be deemed a general power of appointment.",
    "In the case of a power of appointment created after October 21, 1942 , which is exercisable by the decedent only in conjunction with another person—",
    "If the power is not exercisable by the decedent except in conjunction with the creator of the power—such power shall not be deemed a general power of appointment.",
    "If the power is not exercisable by the decedent except in conjunction with a person having a substantial interest in the property, subject to the power, which is adverse to exercise of the power in favor of the decedent—such power shall not be deemed a general power of appointment. For the purposes of this clause a person who, after the death of the decedent, may be possessed of a power of appointment (with respect to the property subject to the decedent’s power) which he may exercise in his own favor shall be deemed as having an interest in the property and such interest shall be deemed adverse to such exercise of the decedent’s power.",
    "If (after the application of clauses (i) and (ii)) the power is a general power of appointment and is exercisable in favor of such other person—such power shall be deemed a general power of appointment only in respect of a fractional part of the property subject to such power, such part to be determined by dividing the value of such property by the number of such persons (including the decedent) in favor of whom such power is exercisable.",
    "For purposes of clauses (ii) and (iii), a power shall be deemed to be exercisable in favor of a person if it is exercisable in favor of such person, his estate, his creditors, or the creditors of his estate.",
    "The lapse of a power of appointment created after October 21, 1942 , during the life of the individual possessing the power shall be considered a release of such power. The preceding sentence shall apply with respect to the lapse of powers during any calendar year only to the extent that the property, which could have been appointed by exercise of such lapsed powers, exceeded in value, at the time of such lapse, the greater of the following amounts:",
    "$5,000, or",
    "5 percent of the aggregate value, at the time of such lapse, of the assets out of which, or the proceeds of which, the exercise of the lapsed powers could have been satisfied.",
    "For purposes of this section, a power of appointment created by a will executed on or before October 21, 1942 , shall be considered a power created on or before such date if the person executing such will dies before July 1, 1949 , without having republished such will, by codicil or otherwise, after October 21, 1942 ."]
  -- US:2042
  | .include2042 =>
    ["The value of the gross estate shall include the value of all property—",
    "To the extent of the amount receivable by the executor as insurance under policies on the life of the decedent.",
    "To the extent of the amount receivable by all other beneficiaries as insurance under policies on the life of the decedent with respect to which the decedent possessed at his death any of the incidents of ownership, exercisable either alone or in conjunction with any other person. For purposes of the preceding sentence, the term “incident of ownership” includes a reversionary interest (whether arising by the express terms of the policy or other instrument or by operation of law) only if the value of such reversionary interest exceeded 5 percent of the value of the policy immediately before the death of the decedent. As used in this paragraph, the term “reversionary interest” includes a possibility that the policy, or the proceeds of the policy, may return to the decedent or his estate, or may be subject to a power of disposition by him. The value of a reversionary interest at any time shall be determined (without regard to the fact of the decedent’s death) by usual methods of valuation, including the use of tables of mortality and actuarial principles, pursuant to regulations prescribed by the Secretary. In determining the value of a possibility that the policy or proceeds thereof may be subject to a power of disposition by the decedent, such possibility shall be valued as if it were a possibility that such policy or proceeds may return to the decedent or his estate."]
  -- US:2043
  | .include2043 =>
    ["If any one of the transfers, trusts, interests, rights, or powers enumerated and described in sections 2035 to 2038, inclusive, and section 2041 is made, created, exercised, or relinquished for a consideration in money or money’s worth, but is not a bona fide sale for an adequate and full consideration in money or money’s worth, there shall be included in the gross estate only the excess of the fair market value at the time of death of the property otherwise to be included on account of such transaction, over the value of the consideration received therefor by the decedent.",
    "For purposes of this chapter, a relinquishment or promised relinquishment of dower or curtesy, or of a statutory estate created in lieu of dower or curtesy, or of other marital rights in the decedent’s property or estate, shall not be considered to any extent a consideration “in money or money’s worth”.",
    "For purposes of section 2053 (relating to expenses, indebtedness, and taxes), a transfer of property which satisfies the requirements of paragraph (1) of section 2516 (relating to certain property settlements) shall be considered to be made for an adequate and full consideration in money or money’s worth."]
  -- US:2044
  | .include2044 =>
    ["The value of the gross estate shall include the value of any property to which this section applies in which the decedent had a qualifying income interest for life.",
    "This section applies to any property if—",
    "a deduction was allowed with respect to the transfer of such property to the decedent—",
    "under section 2056 by reason of subsection (b)(7) thereof, or",
    "under section 2523 by reason of subsection (f) thereof, and",
    "section 2519 (relating to dispositions of certain life estates) did not apply with respect to a disposition by the decedent of part or all of such property.",
    "For purposes of this chapter and chapter 13, property includible in the gross estate of the decedent under subsection (a) shall be treated as property passing from the decedent."]
  -- US:2045
  | .include2045 =>
    ["Except as otherwise specifically provided by law, sections 2034 to 2042, inclusive, shall apply to the transfers, trusts, estates, interests, rights, powers, and relinquishment of powers, as severally enumerated and described therein, whenever made, created, arising, existing, exercised, or relinquished."]
  -- US:2046
  | .include2046 =>
    ["For provisions relating to the effect of a qualified disclaimer for purposes of this chapter, see section 2518."]
  -- US:2514
  | .include2514 =>
    ["An exercise of a general power of appointment created on or before October 21, 1942 , shall be deemed a transfer of property by the individual possessing such power; but the failure to exercise such a power or the complete release of such a power shall not be deemed an exercise thereof. If a general power of appointment created on or before October 21, 1942 , has been partially released so that it is no longer a general power of appointment, the subsequent exercise of such power shall not be deemed to be the exercise of a general power of appointment if—",
    "such partial release occurred before November 1, 1951 , or",
    "the donee of such power was under a legal disability to release such power on October 21, 1942 , and such partial release occurred not later than six months after the termination of such legal disability.",
    "The exercise or release of a general power of appointment created after October 21, 1942 , shall be deemed a transfer of property by the individual possessing such power.",
    "For purposes of this section, the term “general power of appointment” means a power which is exercisable in favor of the individual possessing the power (hereafter in this subsection referred to as the “possessor”), his estate, his creditors, or the creditors of his estate; except that—",
    "A power to consume, invade, or appropriate property for the benefit of the possessor which is limited by an ascertainable standard relating to the health, education, support, or maintenance of the possessor shall not be deemed a general power of appointment.",
    "A power of appointment created on or before October 21, 1942 , which is exercisable by the possessor only in conjunction with another person shall not be deemed a general power of appointment.",
    "In the case of a power of appointment created after October 21, 1942 , which is exercisable by the possessor only in conjunction with another person—",
    "if the power is not exercisable by the possessor except in conjunction with the creator of the power—such power shall not be deemed a general power of appointment;",
    "if the power is not exercisable by the possessor except in conjunction with a person having a substantial interest, in the property subject to the power, which is adverse to exercise of the power in favor of the possessor—such power shall not be deemed a general power of appointment. For the purposes of this subparagraph a person who, after the death of the possessor, may be possessed of a power of appointment (with respect to the property subject to the possessor’s power) which he may exercise in his own favor shall be deemed as having an interest in the property and such interest shall be deemed adverse to such exercise of the possessor’s power;",
    "if (after the application of subparagraphs (A) and (B)) the power is a general power of appointment and is exercisable in favor of such other person—such power shall be deemed a general power of appointment only in respect of a fractional part of the property subject to such power, such part to be determined by dividing the value of such property by the number of such persons (including the possessor) in favor of whom such power is exercisable.",
    "For purposes of subparagraphs (B) and (C), a power shall be deemed to be exercisable in favor of a person if it is exercisable in favor of such person, his estate, his creditors, or the creditors of his estate.",
    "If a power of appointment created after October 21, 1942 , is exercised by creating another power of appointment which, under the applicable local law, can be validly exercised so as to postpone the vesting of any estate or interest in the property which was subject to the first power, or suspend the absolute ownership or power of alienation of such property, for a period ascertainable without regard to the date of the creation of the first power, such exercise of the first power shall, to the extent of the property subject to the second power, be deemed a transfer of property by the individual possessing such power.",
    "The lapse of a power of appointment created after October 21, 1942 , during the life of the individual possessing the power shall be considered a release of such power. The rule of the preceding sentence shall apply with respect to the lapse of powers during any calendar year only to the extent that the property which could have been appointed by exercise of such lapsed powers exceeds in value the greater of the following amounts:",
    "$5,000, or",
    "5 percent of the aggregate value of the assets out of which, or the proceeds of which, the exercise of the lapsed powers could be satisfied.",
    "For purposes of this section a power of appointment created by a will executed on or before October 21, 1942 , shall be considered a power created on or before such date if the person executing such will dies before July 1, 1949 , without having republished such will, by codicil or otherwise, after October 21, 1942 ."]
  -- US:2516
  | .include2516 =>
    ["Where a husband and wife enter into a written agreement relative to their marital and property rights and divorce occurs within the 3-year period beginning on the date 1 year before such agreement is entered into (whether or not such agreement is approved by the divorce decree), any transfers of property or interests in property made pursuant to such agreement—",
    "to either spouse in settlement of his or her marital or property rights, or",
    "to provide a reasonable allowance for the support of issue of the marriage during minority,",
    "shall be deemed to be transfers made for a full and adequate consideration in money or money’s worth."]
  -- US:2518
  | .include2518 =>
    ["For purposes of this subtitle, if a person makes a qualified disclaimer with respect to any interest in property, this subtitle shall apply with respect to such interest as if the interest had never been transferred to such person.",
    "For purposes of subsection (a), the term “qualified disclaimer” means an irrevocable and unqualified refusal by a person to accept an interest in property but only if—",
    "such refusal is in writing,",
    "such writing is received by the transferor of the interest, his legal representative, or the holder of the legal title to the property to which the interest relates not later than the date which is 9 months after the later of—",
    "the day on which the transfer creating the interest in such person is made, or",
    "the day on which such person attains age 21,",
    "such person has not accepted the interest or any of its benefits, and",
    "as a result of such refusal, the interest passes without any direction on the part of the person making the disclaimer and passes either—",
    "to the spouse of the decedent, or",
    "to a person other than the person making the disclaimer.",
    "For purposes of subsection (a)—",
    "A disclaimer with respect to an undivided portion of an interest which meets the requirements of the preceding sentence shall be treated as a qualified disclaimer of such portion of the interest.",
    "A power with respect to property shall be treated as an interest in such property.",
    "A written transfer of the transferor’s entire interest in the property—",
    "which meets requirements similar to the requirements of paragraphs (2) and (3) of subsection (b), and",
    "which is to a person or persons who would have received the property had the transferor made a qualified disclaimer (within the meaning of subsection (b)),",
    "shall be treated as a qualified disclaimer."]
  -- US:2519
  | .include2519 =>
    ["For purposes of this chapter and chapter 11, any disposition of all or part of a qualifying income interest for life in any property to which this section applies shall be treated as a transfer of all interests in such property other than the qualifying income interest.",
    "This section applies to any property if a deduction was allowed with respect to the transfer of such property to the donor—",
    "under section 2056 by reason of subsection (b)(7) thereof, or",
    "under section 2523 by reason of subsection (f) thereof.",
    "For right of recovery for gift tax in the case of property treated as transferred under this section, see section 2207A(b)."]
  -- US:2031
  | .land2031 =>
    ["The value of the gross estate of the decedent shall be determined by including to the extent provided for in this part, the value at the time of his death of all property, real or personal, tangible or intangible, wherever situated.",
    "In the case of stock and securities of a corporation the value of which, by reason of their not being listed on an exchange and by reason of the absence of sales thereof, cannot be determined with reference to bid and asked prices or with reference to sales prices, the value thereof shall be determined by taking into consideration, in addition to all other factors, the value of stock or securities of corporations engaged in the same or a similar line of business which are listed on an exchange.",
    "If the executor makes the election described in paragraph (6), then, except as otherwise provided in this subsection, there shall be excluded from the gross estate the lesser of—",
    "the applicable percentage of the value of land subject to a qualified conservation easement, reduced by the amount of any deduction under section 2055(f) with respect to such land, or",
    "$500,000.",
    "For purposes of paragraph (1), the term “applicable percentage” means 40 percent reduced (but not below zero) by 2 percentage points for each percentage point (or fraction thereof) by which the value of the qualified conservation easement is less than 30 percent of the value of the land (determined without regard to the value of such easement and reduced by the value of any retained development right (as defined in paragraph (5))). The values taken into account under the preceding sentence shall be such values as of the date of the contribution referred to in paragraph (8)(B).",
    "",
    "The exclusion provided in paragraph (1) shall not apply to the extent that the land is debt-financed property.",
    "For purposes of this paragraph—",
    "The term “debt-financed property” means any property with respect to which there is an acquisition indebtedness (as defined in clause (ii)) on the date of the decedent’s death.",
    "The term “acquisition indebtedness” means, with respect to debt-financed property, the unpaid amount of—",
    "the indebtedness incurred by the donor in acquiring such property,",
    "the indebtedness incurred before the acquisition of such property if such indebtedness would not have been incurred but for such acquisition,",
    "the indebtedness incurred after the acquisition of such property if such indebtedness would not have been incurred but for such acquisition and the incurrence of such indebtedness was reasonably foreseeable at the time of such acquisition, and",
    "the extension, renewal, or refinancing of an acquisition indebtedness.",
    "Paragraph (1) shall not apply to the value of any development right retained by the donor in the conveyance of a qualified conservation easement.",
    "If every person in being who has an interest (whether or not in possession) in the land executes an agreement to extinguish permanently some or all of any development rights (as defined in subparagraph (D)) retained by the donor on or before the date for filing the return of the tax imposed by section 2001, then any tax imposed by section 2001 shall be reduced accordingly. Such agreement shall be filed with the return of the tax imposed by section 2001. The agreement shall be in such form as the Secretary shall prescribe.",
    "Any failure to implement the agreement described in subparagraph (B) not later than the earlier of—",
    "the date which is 2 years after the date of the decedent’s death, or",
    "the date of the sale of such land subject to the qualified conservation easement,",
    "shall result in the imposition of an additional tax in the amount of the tax which would have been due on the retained development rights subject to such agreement. Such additional tax shall be due and payable on the last day of the 6th month following such date.",
    "For purposes of this paragraph, the term “development right” means any right to use the land subject to the qualified conservation easement in which such right is retained for any commercial purpose which is not subordinate to and directly supportive of the use of such land as a farm for farming purposes (within the meaning of section 2032A(e)(5)).",
    "The election under this subsection shall be made on or before the due date (including extensions) for filing the return of tax imposed by section 2001 and shall be made on such return. Such an election, once made, shall be irrevocable.",
    "An executor making the election described in paragraph (6) shall, for purposes of calculating the amount of tax imposed by section 2001, include the value of any development right (as defined in paragraph (5)) retained by the donor in the conveyance of such qualified conservation easement. The computation of tax on any retained development right prescribed in this paragraph shall be done in such manner and on such forms as the Secretary shall prescribe.",
    "For purposes of this subsection—",
    "The term “land subject to a qualified conservation easement” means land—",
    "which is located in the United States or any possession of the United States,",
    "which was owned by the decedent or a member of the decedent’s family at all times during the 3-year period ending on the date of the decedent’s death, and",
    "with respect to which a qualified conservation easement has been made by an individual described in subparagraph (C), as of the date of the election described in paragraph (6).",
    "The term “qualified conservation easement” means a qualified conservation contribution (as defined in section 170(h)(1)) of a qualified real property interest (as defined in section 170(h)(2)(C)), except that clause (iv) of section 170(h)(4)(A) shall not apply, and the restriction on the use of such interest described in section 170(h)(2)(C) shall include a prohibition on more than a de minimis use for a commercial recreational activity.",
    "An individual is described in this subparagraph if such individual is—",
    "the decedent,",
    "a member of the decedent’s family,",
    "the executor of the decedent’s estate, or",
    "the trustee of a trust the corpus of which includes the land to be subject to the qualified conservation easement.",
    "The term “member of the decedent’s family” means any member of the family (as defined in section 2032A(e)(2)) of the decedent.",
    "In any case in which the qualified conservation easement is granted after the date of the decedent’s death and on or before the due date (including extensions) for filing the return of tax imposed by section 2001, the deduction under section 2055(f) with respect to such easement shall be allowed to the estate but only if no charitable deduction is allowed under chapter 1 to any person with respect to the grant of such easement.",
    "This section shall apply to an interest in a partnership, corporation, or trust if at least 30 percent of the entity is owned (directly or indirectly) by the decedent, as determined under the rules described in section 2057(e)(3) (as in effect before its repeal).",
    "For executor’s right to be furnished on request a statement regarding any valuation made by the Secretary within the gross estate, see section 7517."]
  -- US:2032
  | .period2032 =>
    ["The value of the gross estate may be determined, if the executor so elects, by valuing all the property included in the gross estate as follows:",
    "In the case of property distributed, sold, exchanged, or otherwise disposed of, within 6 months after the decedent’s death such property shall be valued as of the date of distribution, sale, exchange, or other disposition.",
    "In the case of property not distributed, sold, exchanged, or otherwise disposed of, within 6 months after the decedent’s death such property shall be valued as of the date 6 months after the decedent’s death.",
    "Any interest or estate which is affected by mere lapse of time shall be included at its value as of the time of death (instead of the later date) with adjustment for any difference in its value as of the later date not due to mere lapse of time.",
    "No deduction under this chapter of any item shall be allowed if allowance for such items is in effect given by the alternate valuation provided by this section. Wherever in any other subsection or section of this chapter reference is made to the value of property at the time of the decedent’s death, such reference shall be deemed to refer to the value of such property used in determining the value of the gross estate. In case of an election made by the executor under this section, then—",
    "for purposes of the charitable deduction under section 2055 or 2106(a)(2), any bequest, legacy, devise, or transfer enumerated therein, and",
    "for the purpose of the marital deduction under section 2056, any interest in property passing to the surviving spouse,",
    "shall be valued as of the date of the decedent’s death with adjustment for any difference in value (not due to mere lapse of time or the occurrence or nonoccurrence of a contingency) of the property as of the date 6 months after the decedent’s death (substituting, in the case of property distributed by the executor or trustee, or sold, exchanged, or otherwise disposed of, during such 6-month period, the date thereof).",
    "No election may be made under this section with respect to an estate unless such election will decrease—",
    "the value of the gross estate, and",
    "the sum of the tax imposed by this chapter and the tax imposed by chapter 13 with respect to property includible in the decedent’s gross estate (reduced by credits allowable against such taxes).",
    "The election provided for in this section shall be made by the executor on the return of the tax imposed by this chapter. Such election, once made, shall be irrevocable.",
    "No election may be made under this section if such return is filed more than 1 year after the time prescribed by law (including extensions) for filing such return."]
  -- US:2032A
  | .ruralEstate =>
    ["If—",
    "the decedent was (at the time of his death) a citizen or resident of the United States, and",
    "the executor elects the application of this section and files the agreement referred to in subsection (d)(2),",
    "then, for purposes of this chapter, the value of qualified real property shall be its value for the use under which it qualifies, under subsection (b), as qualified real property.",
    "The aggregate decrease in the value of qualified real property taken into account for purposes of this chapter which results from the application of paragraph (1) with respect to any decedent shall not exceed $750,000.",
    "In the case of estates of decedents dying in a calendar year after 1998, the $750,000 amount contained in paragraph (2) shall be increased by an amount equal to—",
    "$750,000, multiplied by",
    "the cost-of-living adjustment determined under section 1(f)(3) for such calendar year by substituting “calendar year 1997” for “calendar year 2016” in subparagraph (A)(ii) thereof.",
    "If any amount as adjusted under the preceding sentence is not a multiple of $10,000, such amount shall be rounded to the next lowest multiple of $10,000.",
    "For purposes of this section, the term “qualified real property” means real property located in the United States which was acquired from or passed from the decedent to a qualified heir of the decedent and which, on the date of the decedent’s death, was being used for a qualified use by the decedent or a member of the decedent’s family, but only if—",
    "50 percent or more of the adjusted value of the gross estate consists of the adjusted value of real or personal property which—",
    "on the date of the decedent’s death, was being used for a qualified use by the decedent or a member of the decedent’s family, and",
    "was acquired from or passed from the decedent to a qualified heir of the decedent.",
    "25 percent or more of the adjusted value of the gross estate consists of the adjusted value of real property which meets the requirements of subparagraphs (A)(ii) and (C),",
    "during the 8-year period ending on the date of the decedent’s death there have been periods aggregating 5 years or more during which—",
    "such real property was owned by the decedent or a member of the decedent’s family and used for a qualified use by the decedent or a member of the decedent’s family, and",
    "there was material participation by the decedent or a member of the decedent’s family in the operation of the farm or other business, and",
    "such real property is designated in the agreement referred to in subsection (d)(2).",
    "For purposes of this section, the term “qualified use” means the devotion of the property to any of the following:",
    "use as a farm for farming purposes, or",
    "use in a trade or business other than the trade or business of farming.",
    "For purposes of paragraph (1), the term “adjusted value” means—",
    "in the case of the gross estate, the value of the gross estate for purposes of this chapter (determined without regard to this section), reduced by any amounts allowable as a deduction under paragraph (4) of section 2053(a), or",
    "in the case of any real or personal property, the value of such property for purposes of this chapter (determined without regard to this section), reduced by any amounts allowable as a deduction in respect of such property under paragraph (4) of section 2053(a).",
    "If, on the date of the decedent’s death, the requirements of paragraph (1)(C)(ii) with respect to the decedent for any property are not met, and the decedent—",
    "was receiving old-age benefits under title II of the Social Security Act for a continuous period ending on such date, or",
    "was disabled for a continuous period ending on such date,",
    "then paragraph (1)(C)(ii) shall be applied with respect to such property by substituting “the date on which the longer of such continuous periods began” for “the date of the decedent’s death” in paragraph (1)(C).",
    "For purposes of subparagraph (A), an individual shall be disabled if such individual has a mental or physical impairment which renders him unable to materially participate in the operation of the farm or other business.",
    "For purposes of subsection (c)(6)(B)(i), if the requirements of paragraph (1)(C)(ii) are met with respect to any decedent by reason of subparagraph (A), the period ending on the date on which the continuous period taken into account under subparagraph (A) began shall be treated as the period immediately before the decedent’s death.",
    "If property is qualified real property with respect to a decedent (hereinafter in this paragraph referred to as the “first decedent”) and such property was acquired from or passed from the first decedent to the surviving spouse of the first decedent, for purposes of applying this subsection and subsection (c) in the case of the estate of such surviving spouse, active management of the farm or other business by the surviving spouse shall be treated as material participation by such surviving spouse in the operation of such farm or business.",
    "For the purposes of subparagraph (A), the determination of whether property is qualified real property with respect to the first decedent shall be made without regard to subparagraph (D) of paragraph (1) and without regard to whether an election under this section was made.",
    "In any case in which to do so will enable the requirements of paragraph (1)(C)(ii) to be met with respect to the surviving spouse, this subsection and subsection (c) shall be applied by taking into account any application of paragraph (4).",
    "If, within 10 years after the decedent’s death and before the death of the qualified heir—",
    "the qualified heir disposes of any interest in qualified real property (other than by a disposition to a member of his family), or",
    "the qualified heir ceases to use for the qualified use the qualified real property which was acquired (or passed) from the decedent,",
    "then, there is hereby imposed an additional estate tax.",
    "The amount of the additional tax imposed by paragraph (1) with respect to any interest shall be the amount equal to the lesser of—",
    "the adjusted tax difference attributable to such interest, or",
    "the excess of the amount realized with respect to the interest (or, in any case other than a sale or exchange at arm’s length, the fair market value of the interest) over the value of the interest determined under subsection (a).",
    "For purposes of subparagraph (A), the adjusted tax difference attributable to an interest is the amount which bears the same ratio to the adjusted tax difference with respect to the estate (determined under subparagraph (C)) as—",
    "the excess of the value of such interest for purposes of this chapter (determined without regard to subsection (a)) over the value of such interest determined under subsection (a), bears to",
    "a similar excess determined for all qualified real property.",
    "For purposes of subparagraph (B), the term “adjusted tax difference with respect to the estate” means the excess of what would have been the estate tax liability but for subsection (a) over the estate tax liability. For purposes of this subparagraph, the term “estate tax liability” means the tax imposed by section 2001 reduced by the credits allowable against such tax.",
    "For purposes of this paragraph, where the qualified heir disposes of a portion of the interest acquired by (or passing to) such heir (or a predecessor qualified heir) or there is a cessation of use of such a portion—",
    "the value determined under subsection (a) taken into account under subparagraph (A)(ii) with respect to such portion shall be its pro rata share of such value of such interest, and",
    "the adjusted tax difference attributable to the interest taken into account with respect to the transaction involving the second or any succeeding portion shall be reduced by the amount of the tax imposed by this subsection with respect to all prior transactions involving portions of such interest.",
    "In the case of qualified woodland to which an election under subsection (e)(13)(A) applies, if the qualified heir disposes of (or severs) any standing timber on such qualified woodland—",
    "such disposition (or severance) shall be treated as a disposition of a portion of the interest of the qualified heir in such property, and",
    "the amount of the additional tax imposed by paragraph (1) with respect to such disposition shall be an amount equal to the lesser of—",
    "the amount realized on such disposition (or, in any case other than a sale or exchange at arm’s length, the fair market value of the portion of the interest disposed or severed), or",
    "the amount of additional tax determined under this paragraph (without regard to this subparagraph) if the entire interest of the qualified heir in the qualified woodland had been disposed of, less the sum of the amount of the additional tax imposed with respect to all prior transactions involving such woodland to which this subparagraph applied.",
    "For purposes of the preceding sentence, the disposition of a right to sever shall be treated as the disposition of the standing timber. The amount of additional tax imposed under paragraph (1) in any case in which a qualified heir disposes of his entire interest in the qualified woodland shall be reduced by any amount determined under this subparagraph with respect to such woodland.",
    "In the case of an interest acquired from (or passing from) any decedent, if subparagraph (A) or (B) of paragraph (1) applies to any portion of an interest, subparagraph (B) or (A), as the case may be, of paragraph (1) shall not apply with respect to the same portion of such interest.",
    "The additional tax imposed by this subsection shall become due and payable on the day which is 6 months after the date of the disposition or cessation referred to in paragraph (1).",
    "The qualified heir shall be personally liable for the additional tax imposed by this subsection with respect to his interest unless the heir has furnished bond which meets the requirements of subsection (e)(11).",
    "For purposes of paragraph (1)(B), real property shall cease to be used for the qualified use if—",
    "such property ceases to be used for the qualified use set forth in subparagraph (A) or (B) of subsection (b)(2) under which the property qualified under subsection (b), or",
    "during any period of 8 years ending after the date of the decedent’s death and before the date of the death of the qualified heir, there had been periods aggregating more than 3 years during which—",
    "in the case of periods during which the property was held by the decedent, there was no material participation by the decedent or any member of his family in the operation of the farm or other business, and",
    "in the case of periods during which the property was held by any qualified heir, there was no material participation by such qualified heir or any member of his family in the operation of the farm or other business.",
    "If the date on which the qualified heir begins to use the qualified real property (hereinafter in this subparagraph referred to as the commencement date) is before the date 2 years after the decedent’s death—",
    "no tax shall be imposed under paragraph (1) by reason of the failure by the qualified heir to so use such property before the commencement date, and",
    "the 10-year period under paragraph (1) shall be extended by the period after the decedent’s death and before the commencement date.",
    "For purposes of paragraph (6)(B)(ii), the active management of a farm or other business by—",
    "an eligible qualified heir, or",
    "a fiduciary of an eligible qualified heir described in clause (ii) or (iii) of subparagraph (C),",
    "shall be treated as material participation by such eligible qualified heir in the operation of such farm or business. In the case of an eligible qualified heir described in clause (ii), (iii), or (iv) of subparagraph (C), the preceding sentence shall apply only during periods during which such heir meets the requirements of such clause.",
    "For purposes of this paragraph, the term “eligible qualified heir” means a qualified heir who—",
    "is the surviving spouse of the decedent,",
    "has not attained the age of 21,",
    "is disabled (within the meaning of subsection (b)(4)(B)), or",
    "is a student.",
    "For purposes of subparagraph (C), an individual shall be treated as a student with respect to periods during any calendar year if (and only if) such individual is a student (within the meaning of section 152(f)(2)) for such calendar year.",
    "For purposes of this subsection, a surviving spouse or lineal descendant of the decedent shall not be treated as failing to use qualified real property in a qualified use solely because such spouse or descendant rents such property to a member of the family of such spouse or descendant on a net cash basis. For purposes of the preceding sentence, a legally adopted child of an individual shall be treated as the child of such individual by blood.",
    "A qualified conservation contribution (as defined in section 170(h)) by gift or otherwise shall not be deemed a disposition under subsection (c)(1)(A).",
    "The election under this section shall be made on the return of the tax imposed by section 2001. Such election shall be made in such manner as the Secretary shall by regulations prescribe. Such an election, once made, shall be irrevocable.",
    "The agreement referred to in this paragraph is a written agreement signed by each person in being who has an interest (whether or not in possession) in any property designated in such agreement consenting to the application of subsection (c) with respect to such property.",
    "The Secretary shall prescribe procedures which provide that in any case in which the executor makes an election under paragraph (1) (and submits the agreement referred to in paragraph (2)) within the time prescribed therefor, but—",
    "the notice of election, as filed, does not contain all required information, or",
    "signatures of 1 or more persons required to enter into the agreement described in paragraph (2) are not included on the agreement as filed, or the agreement does not contain all required information,",
    "the executor will have a reasonable period of time (not exceeding 90 days) after notification of such failures to provide such information or signatures.",
    "For purposes of this section—",
    "The term “qualified heir” means, with respect to any property, a member of the decedent’s family who acquired such property (or to whom such property passed) from the decedent. If a qualified heir disposes of any interest in qualified real property to any member of his family, such member shall thereafter be treated as the qualified heir with respect to such interest.",
    "The term “member of the family” means, with respect to any individual, only—",
    "an ancestor of such individual,",
    "the spouse of such individual,",
    "a lineal descendant of such individual, of such individual’s spouse, or of a parent of such individual, or",
    "the spouse of any lineal descendant described in subparagraph (C).",
    "For purposes of the preceding sentence, a legally adopted child of an individual shall be treated as the child of such individual by blood.",
    "In the case of real property which meets the requirements of subparagraph (C) of subsection (b)(1), residential buildings and related improvements on such real property occupied on a regular basis by the owner or lessee of such real property or by persons employed by such owner or lessee for the purpose of operating or maintaining such real property, and roads, buildings, and other structures and improvements functionally related to the qualified use shall be treated as real property devoted to the qualified use.",
    "The term “farm” includes stock, dairy, poultry, fruit, furbearing animal, and truck farms, plantations, ranches, nurseries, ranges, greenhouses or other similar structures used primarily for the raising of agricultural or horticultural commodities, and orchards and woodlands.",
    "The term “farming purposes” means—",
    "cultivating the soil or raising or harvesting any agricultural or horticultural commodity (including the raising, shearing, feeding, caring for, training, and management of animals) on a farm;",
    "handling, drying, packing, grading, or storing on a farm any agricultural or horticultural commodity in its unmanufactured state, but only if the owner, tenant, or operator of the farm regularly produces more than one-half of the commodity so treated; and",
    "the planting, cultivating, caring for, or cutting of trees, or",
    "the preparation (other than milling) of trees for market.",
    "Material participation shall be determined in a manner similar to the manner used for purposes of paragraph (1) of section 1402(a) (relating to net earnings from self-employment).",
    "Except as provided in subparagraph (B), the value of a farm for farming purposes shall be determined by dividing—",
    "the excess of the average annual gross cash rental for comparable land used for farming purposes and located in the locality of such farm over the average annual State and local real estate taxes for such comparable land, by",
    "the average annual effective interest rate for all new Federal Land Bank loans.",
    "For purposes of the preceding sentence, each average annual computation shall be made on the basis of the 5 most recent calendar years ending before the date of the decedent’s death.",
    "If there is no comparable land from which the average annual gross cash rental may be determined but there is comparable land from which the average net share rental may be determined, subparagraph (A)(i) shall be applied by substituting “average annual net share rental” for “average annual gross cash rental”.",
    "For purposes of this paragraph, the term “net share rental” means the excess of—",
    "the value of the produce received by the lessor of the land on which such produce is grown, over",
    "the cash operating expenses of growing such produce which, under the lease, are paid by the lessor.",
    "The formula provided by subparagraph (A) shall not be used—",
    "where it is established that there is no comparable land from which the average annual gross cash rental may be determined, or",
    "where the executor elects to have the value of the farm for farming purposes determined and that there is no comparable land from which the average net share rental may be determined under paragraph (8).",
    "In any case to which paragraph (7)(A) does not apply, the following factors shall apply in determining the value of any qualified real property:",
    "The capitalization of income which the property can be expected to yield for farming or closely held business purposes over a reasonable period of time under prudent management using traditional cropping patterns for the area, taking into account soil capacity, terrain configuration, and similar factors,",
    "The capitalization of the fair rental value of the land for farm land or closely held business purposes,",
    "Assessed land values in a State which provides a differential or use value assessment law for farmland or closely held business,",
    "Comparable sales of other farm or closely held business land in the same geographical area far enough removed from a metropolitan or resort area so that nonagricultural use is not a significant factor in the sales price, and",
    "Any other factor which fairly values the farm or closely held business value of the property.",
    "Property shall be considered to have been acquired from or to have passed from the decedent if—",
    "such property is so considered under section 1014(b) (relating to basis of property acquired from a decedent),",
    "such property is acquired by any person from the estate, or",
    "such property is acquired by any person from a trust (to the extent such property is includible in the gross estate of the decedent).",
    "If the decedent and his surviving spouse at any time held qualified real property as community property, the interest of the surviving spouse in such property shall be taken into account under this section to the extent necessary to provide a result under this section with respect to such property which is consistent with the result which would have obtained under this section if such property had not been community property.",
    "If the qualified heir makes written application to the Secretary for determination of the maximum amount of the additional tax which may be imposed by subsection (c) with respect to the qualified heir’s interest, the Secretary (as soon as possible, and in any event within 1 year after the making of such application) shall notify the heir of such maximum amount. The qualified heir, on furnishing a bond in such amount and for such period as may be required, shall be discharged from personal liability for any additional tax imposed by subsection (c) and shall be entitled to a receipt or writing showing such discharge.",
    "The term “active management” means the making of the management decisions of a business (other than the daily operating decisions).",
    "In the case of any qualified woodland with respect to which the executor elects to have this subparagraph apply, trees growing on such woodland shall not be treated as a crop.",
    "The term “qualified woodland” means any real property which—",
    "is used in timber operations, and",
    "is an identifiable area of land such as an acre or other area for which records are normally maintained in conducting timber operations.",
    "The term “timber operations” means—",
    "the planting, cultivating, caring for, or cutting of trees, or",
    "the preparation (other than milling) of trees for market.",
    "An election under subparagraph (A) shall be made on the return of the tax imposed by section 2001. Such election shall be made in such manner as the Secretary shall by regulations prescribe. Such an election, once made, shall be irrevocable.",
    "In the case of any qualified replacement property, any period during which there was ownership, qualified use, or material participation with respect to the replaced property by the decedent or any member of his family shall be treated as a period during which there was such ownership, use, or material participation (as the case may be) with respect to the qualified replacement property.",
    "Subparagraph (A) shall not apply to the extent that the fair market value of the qualified replacement property (as of the date of its acquisition) exceeds the fair market value of the replaced property (as of the date of its disposition).",
    "For purposes of this paragraph—",
    "The term “qualified replacement property” means any real property which is—",
    "acquired in an exchange which qualifies under section 1031, or",
    "the acquisition of which results in the nonrecognition of gain under section 1033.",
    "Such term shall only include property which is used for the same qualified use as the replaced property was being used before the exchange.",
    "The term “replaced property” means—",
    "the property transferred in the exchange which qualifies under section 1031, or",
    "the property compulsorily or involuntarily converted (within the meaning of section 1033).",
    "If qualified real property is disposed of or ceases to be used for a qualified use, then—",
    "the statutory period for the assessment of any additional tax under subsection (c) attributable to such disposition or cessation shall not expire before the expiration of 3 years from the date the Secretary is notified (in such manner as the Secretary may by regulations prescribe) of such disposition or cessation (or if later in the case of an involuntary conversion or exchange to which subsection (h) or (i) applies, 3 years from the date the Secretary is notified of the replacement of the converted property or of an intention not to replace or of the exchange of property), and",
    "such additional tax may be assessed before the expiration of such 3-year period notwithstanding the provisions of any other law or rule of law which would otherwise prevent such assessment.",
    "The Secretary shall prescribe regulations setting forth the application of this section and section 6324B in the case of an interest in a partnership, corporation, or trust which, with respect to the decedent, is an interest in a closely held business (within the meaning of paragraph (1) of section 6166(b)). For purposes of the preceding sentence, an interest in a discretionary trust all the beneficiaries of which are qualified heirs shall be treated as a present interest.",
    "If there is an involuntary conversion of an interest in qualified real property—",
    "no tax shall be imposed by subsection (c) on such conversion if the cost of the qualified replacement property equals or exceeds the amount realized on such conversion, or",
    "if clause (i) does not apply, the amount of the tax imposed by subsection (c) on such conversion shall be the amount determined under subparagraph (B).",
    "The amount determined under this subparagraph with respect to any involuntary conversion is the amount of the tax which (but for this subsection) would have been imposed on such conversion reduced by an amount which—",
    "bears the same ratio to such tax, as",
    "the cost of the qualified replacement property bears to the amount realized on the conversion.",
    "For purposes of subsection (c)—",
    "any qualified replacement property shall be treated in the same manner as if it were a portion of the interest in qualified real property which was involuntarily converted; except that with respect to such qualified replacement property the 10-year period under paragraph (1) of subsection (c) shall be extended by any period, beyond the 2-year period referred to in section 1033(a)(2)(B)(i), during which the qualified heir was allowed to replace the qualified real property,",
    "any tax imposed by subsection (c) on the involuntary conversion shall be treated as a tax imposed on a partial disposition, and",
    "paragraph (6) of subsection (c) shall be applied—",
    "by not taking into account periods after the involuntary conversion and before the acquisition of the qualified replacement property, and",
    "by treating material participation with respect to the converted property as material participation with respect to the qualified replacement property.",
    "For purposes of this subsection—",
    "The term “involuntary conversion” means a compulsory or involuntary conversion within the meaning of section 1033.",
    "The term “qualified replacement property” means—",
    "in the case of an involuntary conversion described in section 1033(a)(1), any real property into which the qualified real property is converted, or",
    "in the case of an involuntary conversion described in section 1033(a)(2), any real property purchased by the qualified heir during the period specified in section 1033(a)(2)(B) for purposes of replacing the qualified real property.",
    "Such term only includes property which is to be used for the qualified use set forth in subparagraph (A) or (B) of subsection (b)(2) under which the qualified real property qualified under subsection (a).",
    "The rules of the last sentence of section 1033(a)(2)(A) shall apply for purposes of paragraph (3)(B)(ii).",
    "If an interest in qualified real property is exchanged solely for an interest in qualified exchange property in a transaction which qualifies under section 1031, no tax shall be imposed by subsection (c) by reason of such exchange.",
    "If an interest in qualified real property is exchanged for an interest in qualified exchange property and other property in a transaction which qualifies under section 1031, the amount of the tax imposed by subsection (c) by reason of such exchange shall be the amount of tax which (but for this subparagraph) would have been imposed on such exchange under subsection (c)(1), reduced by an amount which—",
    "bears the same ratio to such tax, as",
    "the fair market value of the qualified exchange property bears to the fair market value of the qualified real property exchanged.",
    "For purposes of clause (ii) of the preceding sentence, fair market value shall be determined as of the time of the exchange.",
    "For purposes of subsection (c)—",
    "any interest in qualified exchange property shall be treated in the same manner as if it were a portion of the interest in qualified real property which was exchanged,",
    "any tax imposed by subsection (c) by reason of the exchange shall be treated as a tax imposed on a partial disposition, and",
    "paragraph (6) of subsection (c) shall be applied by treating material participation with respect to the exchanged property as material participation with respect to the qualified exchange property.",
    "For purposes of this subsection, the term “qualified exchange property” means real property which is to be used for the qualified use set forth in subparagraph (A) or (B) of subsection (b)(2) under which the real property exchanged therefor originally qualified under subsection (a)."]
  -- CA:533@RTC533.20042006
  | .escapeBalance =>
    ["(a) If an escape assessment is made as a result of an audit that discloses that property assessed to the party audited has been incorrectly assessed either for a past tax year for which taxes have been paid and a claim for refund is not barred by Section 5097 or for any tax year for which the taxes are unpaid, the tax refunds resulting from the incorrect assessments shall be an offset against proposed tax liabilities, including accumulated penalties and interest, resulting from escaped assessments for any tax year covered by the audit.",
    "(b) If a tax refund, authorized under this section exceeds any proposed tax liabilities, including accumulated penalties and interest, the party audited shall be notified by the tax collector of the amount of the excess and of the fact that a claim for cancellation or refund may be filed with the county as provided by Section 5096 or 5096.7."]
  -- CA:1609.5@RTC1609.5.200347117
  | .witnessCounty =>
    ["(a) Whenever an employee of the board is desired as a witness before a county board in a hearing on an application for reduction, a subpoena requiring his or her attendance may be served by delivering a copy either to the employee personally or to the executive director of the board at his or her office in Sacramento.",
    "(b) The employee shall attend as a witness as required by the subpoena, regardless of the distance to be traveled, provided that the subpoena is accompanied by fees payable to the State Board of Equalization in the amount of two hundred dollars ($200) per day for each day that the employee is required to remain in attendance pursuant to the subpoena. These fees are to be paid by the party requesting the subpoena.",
    "(c) The employee shall receive the salary or other compensation to which he or she is normally entitled during the time that he or she travels to and from the place where the hearing is conducted and while he or she is required to remain at that place pursuant to the subpoena. He or she shall also receive usual and customary travel expenses and per diem. If the actual expenses should later prove to be less than the amount paid by the party, the excess shall be refunded by the board.",
    "(d) If the employee is subpoenaed at the request of the applicant and the county board grants a reduction in the assessment, the county board may reimburse the applicant in whole or in part for the actual witness fees paid pursuant to this section.",
    "(e) Any person who pays or offers to pay any money or other form of consideration for the services of any employee of the board required to appear as a witness, other than the compensation provided in this section, is guilty of a misdemeanor, and any employee who receives this payment is guilty of a misdemeanor."]
  -- CA:1622.5@RTC1622.5.19691399
  | .alternates =>
    ["In any county in which two or more boards have been created and are functioning:",
    "(a) The clerk of the assessment appeals boards may assign one or more members from one board to serve temporarily as members of another board, and",
    "(b) The board of supervisors may appoint alternate members for each board. Whenever any regular member of a board is temporarily unable to act as a member of the board, an alternate member may sit on the board and shall have the same authority to act as a regular member. Where such alternate member is likewise temporarily unable to act the clerk may assign an alternate member of the same board or of any other board to act as a member of the board and such alternate member may sit on the board and shall have the same authority to act as a regular member.",
    "In any county in which one board has been created and is functioning the board of supervisors may appoint alternate members for the board. Whenever any regular member of the board is temporarily unable to act as a member of the board, an alternate member may sit on the board and shall have the same authority to act as a regular member."]
  -- CA:1624.4@RTC1624.4.1996108723
  | .challengeMember =>
    ["(a) The party affected by an equalization proceeding or his or her agent, or the assessor, may make and file with the clerk of the assessment appeals board in which the proceeding is pending a written statement objecting to the hearing of a matter before a member of the board, and setting forth the facts constituting the ground of the disqualification of the member. Copies of the written statement shall be served by the presenting party on each party in the proceeding and on the board member alleged in the statement to be disqualified.",
    "(b) Within 10 days after the filing of the statement, or within 10 days after the service of the statement as provided in subdivision (a), whichever is later, the board member alleged therein to be disqualified may file with the clerk his or her consent in writing that the action or proceeding be tried before another member, or may file with the clerk his or her written answer admitting or denying any or all of the allegations contained in the statement and setting forth any additional fact or facts material or relevant to the question of his or her disqualification. The clerk shall transmit a copy of the member’s consent or answer to each party who shall have appeared in the proceeding. Every statement and every answer shall be verified by oath in the manner prescribed by Section 446 of the Code of Civil Procedure for the verification of pleadings. The statement of a party objecting to the member on the ground of the member’s disqualification, shall be presented at the earliest practicable opportunity, after discovery of the facts constituting the ground of the member’s disqualification, and in any event before the commencement of the hearing of any issue of fact in the proceeding before the member.",
    "(c) No member of the board, who shall deny his or her own disqualification, shall hear or pass upon the question of the disqualification. The question of the member’s disqualification shall be heard and determined by some other member agreed upon by the parties who have appeared in the proceeding, or, in the event of their failing to agree, by a member assigned to act by the clerk. Within five days after the expiration of the time allowed by this section for the member to answer, the clerk shall assign a member, not disqualified, to hear and determine the matter of the disqualification."]
  -- CA:1751@RTC1751.20171321
  | .countiesAppeal =>
    ["For the purposes of this chapter, the following definitions shall apply:",
    "(a) “Multijurisdictional assessment appeals board” or “board” means a board established by two or more counties pursuant to this chapter meeting as an assessment appeals board on behalf of the participating counties.",
    "(b) “Participating county” means a county that has entered into an agreement, by enactment of an ordinance pursuant to Section 1752.1, to create a multijurisdictional assessment appeals board for the purpose of equalizing the valuation of assessed property."]
  -- CA:3364@RTC3364.1973370
  | .fileAfterNotice =>
    ["Immediately after the publication is completed, the tax collector shall file with the county recorder a copy of the publication and an attached affidavit. This affidavit is prima facie evidence of the facts stated. The affidavit shall show:",
    "(a) That it is affixed to a true copy of the publication.",
    "(b) The manner of publication.",
    "(c) If the publication was in a newspaper, its name and place of publication and the date of each appearance.",
    "(d) If not published in a newspaper, the places of posting.",
    "The county recorder may destroy such publications and affidavits that have been on file in his office for more than seven years."]
  -- CA:3374@RTC3374.1975155
  | .retainPosting =>
    ["Immediately after the publication is completed, the tax collector shall file with the county recorder a copy of the publication and an attached affidavit. This affidavit is prima facie evidence of the facts stated. The affidavit shall show:",
    "(a) That it is affixed to a true copy of the publication.",
    "(b) The manner of publication.",
    "(c) If the publication was in a newspaper, its name and place of publication and the date of each appearance.",
    "(d) If not published in a newspaper, the places of posting.",
    "The county recorder may destroy such publications and affidavits that have been on file in the recorder’s office for more than seven years."]
  -- CA:3437@RTC3437.199994126
  | .collectJune =>
    ["The amount due on any property may be paid until the close of business on June 30 if it was separately valued on the secured roll. If June 30 falls on a Saturday, Sunday, or legal holiday, and payment is received by the close of business on the next business day, redemption penalties shall not attach. If the board of supervisors, by adoption of an ordinance or resolution, closes the county’s offices for business prior to the time of delinquency on the “next business day” or for that whole day, that day shall be considered a legal holiday for purposes of this section. Section 2512 shall apply to remittances made by mail."]
  -- CA:3703@RTC3703.201670322
  | .publishDistrict =>
    ["If in the judgment of the board of supervisors any property to be sold under this chapter will bring at auction less than the cost of publication in a newspaper, the publication of the notice of intended sale may be made in the same manner as if there were no newspaper published in the county seat or in the public notice district."]
  -- CA:3798.1@RTC3798.1.1955379
  | .costJudge =>
    ["If in the judgment of the board of supervisors any property to be sold under this chapter would bring at auction less than the cost of publication in a newspaper, the publication may be made in the same manner as if there were no newspaper published in the county."]
  -- CA:4107@RTC4107.199012626
  | .retainCertificate =>
    ["Any redemption certificate may be destroyed by the county tax collector if (a) the destruction has been approved by order of the board of supervisors of the county, and (b) a certified, permanent record on a substitute media has been prepared in accordance with Section 26205 of the Government Code and the substitute media will be retained for at least 12 years from the date of creation of the original document. The substitute media may also be destroyed following the expiration of the 12-year retention period."]
  -- CA:11153@RTC11153.19939661
  | .licenseRenewal =>
    ["A vehicle license fee surcharge ordinance or resolution adopted pursuant to this part shall be operative on January 1 of the year following adoption of the ordinance or resolution. A local vehicle license fee surcharge shall apply to any original registration occurring on or after that January 1, and to any renewal of registration with an expiration date on or after that January 1."]
  -- CA:30128@RTC30128.1988
  | .cigaretteEffect =>
    ["This article shall take effect on January 1, 1989."]
  -- CA:40025@RTC40025.198210677
  | .billingStart =>
    ["The rate fixed by the board pursuant to subdivision (b) of Section 40016 shall apply with respect to billing periods beginning on or after July 1, 1983."]
  -- CA:40036@RTC40036.19986491
  | .utilityDeposit =>
    ["(a) When necessary to ensure compliance with this part, the board may require any person subject to this part to place with it the security that the board determines. Security in the form of cash, insured deposits in banks or savings and loan institutions, or a bond or bonds duly executed by an admitted surety insurer, payable to the state, conditioned upon faithful performance of all of the requirements of this part and expressly providing for the payment of all taxes, penalties, and other obligations of the person arising out of this part, shall be held in trust to be used solely in the manner provided by this section. The amount of security shall be fixed by the board, not to exceed twice the estimated average quarterly liability of persons filing for quarterly periods, determined in the manner that the board deems proper. Security held by the board shall be released after a three-year period in which the person has filed all returns and paid all tax due to the state under this part or any amount of tax required to be collected and paid to the state within the time required.",
    "(b) If, when a person discontinues business, the board holds security pursuant to this section in the form of cash or insured deposits in banks or savings and loan institutions, the security when applied to the account of the taxpayer shall be deemed a payment on any liability of the person to the board on the date the business is discontinued.",
    "(c) This section shall not apply to a taxpayer who either has timely filed all returns and paid all tax due to the state under this part for the three consecutive years prior to the effective date of this section, or has, on or before July 31, 1998, timely filed all returns and paid all tax due to the state under this part since the taxpayer registered with the board pursuant to Section 40035. However, the board may require security from any such taxpayer who fails to remain in compliance with the reporting and payment requirements of this part subsequent to the effective date of this section."]
  -- CA:41013@RTC41013.20227477
  | .telephoneSplit =>
    ["“Surcharge” means a tax or taxes levied by this state. Commencing January 1, 2023, “surcharge,” or “surcharges” as used in this part, refers to two separate charges, one related to 911 service and one related to 988 service."]
  -- CA:41024@RTC41024.202274714
  | .serviceSurcharges =>
    ["Every service user in this state is liable for the surcharges until they have been paid to this state, except that payment to a service supplier registered under this part is sufficient to relieve the service user from further liability for the surcharges.",
    "Any surcharge collected from a service user that has not been remitted to the department shall be deemed a debt owed to the state by the person required to collect and remit that surcharge. Nothing in this part shall impose any obligation upon a service supplier to take any legal action to enforce the collection of the surcharges imposed by this part. The service supplier shall provide the department with amounts uncollected which total three dollars ($3) or more on a cumulative basis with respect to a single service user along with the names, addresses, and reasons of the service users refusing to pay the surcharges imposed by this part."]
  -- CA:41041@RTC41041.202143262
  | .serviceSecurity =>
    ["(a) When necessary to ensure compliance with this part, the department may require any person subject to this part to place with it the security that the department determines. Security in the form of cash, insured deposits in banks or savings and loan institutions, or a bond or bonds duly executed by an admitted surety insurer, payable to the state, conditioned upon faithful performance of all of the requirements of this part and expressly providing for the payment of all surcharges, penalties, and other obligations of the person arising out of this part, shall be held in trust to be used solely in the manner provided by this section. The amount of security shall be fixed by the department, not to exceed twice the estimated average quarterly liability of persons filing for quarterly periods, or three times the estimated average monthly liability of persons filing for monthly periods, determined in the manner that the department deems proper. Security held by the department shall be released after a three-year period in which the person has filed all returns and paid all surcharges due to the state under this part or any amount of surcharge required to be collected and paid to the state within the time required.",
    "(b) If, when a person discontinues business, the department holds security pursuant to this section in the form of cash or insured deposits in banks or savings and loan institutions, the security when applied to the account of the taxpayer shall be deemed a payment on any liability of the person to the department on the date the business is discontinued.",
    "(c) This section shall not apply to a taxpayer who either has timely filed all returns and paid all surcharges due to the state under this part for the three consecutive years prior to the effective date of this section, or has, on or before July 31, 1998, timely filed all returns and paid all surcharges due to the state under this part since the taxpayer registered with the department pursuant to Section 41040. However, the department may require security from any taxpayer who fails to remain in compliance with the reporting and payment requirements of this part subsequent to the effective date of this section."]
  -- CA:46701@RTC46701.19913006
  | .refusalCount =>
    ["Any person who refuses to furnish any return required to be made, or who refuses to furnish a supplemental return or other data required by the board, is guilty of a misdemeanor and subject to a fine in an amount not to exceed five hundred dollars ($500) for each offense in the discretion of the court, together with costs of investigation and prosecution."]
  -- CA:47110@RTC47110.20235063
  | .lithiumCommittee =>
    ["(a) The Lithium Extraction Tax Citizens Oversight Committee is hereby established within the department for the purposes of ensuring that revenues from the lithium extraction excise tax are distributed pursuant to subparagraph (A) of paragraph (2) of subdivision (a) and subdivision (b) of Section 47100 and revenues deposited pursuant to subdivision (b) are allocated pursuant to Section 2951 of the Fish and Game Code, and making recommendations on how to improve community engagement and maximize community benefits from the revenues.",
    "(b) The committee shall be composed of the following members:",
    "(1) Three public members who reside in the local communities where the lithium extraction occurs, to be appointed by the Governor.",
    "(2) Two public members who reside in the local communities where the lithium extraction occurs, to be appointed by the Senate Rules Committee. Of these two public members, one shall have environmental justice expertise and the other shall have economic development expertise.",
    "(3) Two public members who reside in the local communities where the lithium extraction occurs, to be appointed by the Speaker of the Assembly. Of these two public members, one shall have environmental restoration expertise and the other shall have vocational training expertise.",
    "(c) The members of the committee shall serve at the pleasure of the appointing power and shall be appointed for terms of two years.",
    "(d) The members of the committee shall serve without compensation.",
    "(e) (1) Meetings of the committee shall be subject to the Bagley-Keene Open Meeting Act (Article 9 (commencing with Section 11120) of Chapter 1 of Part 1 of Division 3 of Title 2 of the Government Code).",
    "(2) The committee shall meet not more than once per calendar quarter.",
    "(3) The committee shall hold its first meeting on the calendar quarter following the calendar quarter when the first revenues of the lithium extraction excise tax have been collected.",
    "(f) The committee shall be responsible for the collection and analysis of any information included in the report required pursuant to Section 47115.",
    "(g) The department’s duties pursuant to this section shall be limited to the following:",
    "(1) Administrative support for meetings held pursuant to subdivision (e).",
    "(2) Compilation of the report required to be submitted by the committee pursuant to Section 47115."]
  -- CA:8405@RTC8405.2000105348
  | .motorAssessment =>
    ["(a) Notwithstanding any other provision of this part, any person who willfully evades or attempts in any manner to evade or defeat the payment of the tax imposed by this part is guilty of a misdemeanor punishable by a fine of not less than five thousand dollars ($5,000) and not more than twenty thousand dollars ($20,000), imprisonment, or both the fine and imprisonment in the discretion of the court. In addition to the fine or imprisonment, or both, each person convicted under this section shall pay up to two dollars ($2) for each gallon of motor vehicle fuel, or portion thereof, knowingly removed, entered, blended, or possessed, kept, stored, or retained for the purpose of removal or removed, or offered for removal, or entry, or entered, or for sale, or actually sold, or offered for sale, in violation of this section, as determined by the court.",
    "(b) Proceeds of the assessed penalty shall be distributed to the treasurer of the county in which the action was brought for allocation to the prosecuting agency in the amount necessary to reimburse the agency for its costs of prosecution, and to the county for its reasonable costs of administration of this paragraph. Any remaining proceeds shall be deposited in the Motor Vehicle Fuel Account in the Transportation Tax Fund, and shall be available, upon appropriation by the Legislature, to pay administrative costs of the board to enforce this part."]
  -- CA:60706.1@RTC60706.1.1996124108
  | .dieselSection6 =>
    ["In addition to the fine or imprisonment, or both, each person convicted under Section 60706 shall pay, in the court’s discretion, up to two dollars ($2) for each gallon of diesel fuel, or portion thereof, knowingly removed, entered, blended, or delivered into a fuel tank, or possessed, kept, stored, or retained for the purpose of removal or removed, or offered for removal, or entry, or entered, or for sale, or actually sold, or offered for sale, or for the purpose of use, or actually used, or for the purpose of delivery into a fuel tank, or actually delivered into a fuel tank, or offered for delivery into a fuel tank, in violation of Section 60706, as determined by the court. Proceeds of the assessed penalty shall be distributed to the treasurer of the county in which the action was brought. After reimbursing the prosecuting agency for its costs of prosecution, and after deducting the county’s reasonable costs of administration, the remaining proceeds shall be distributed to the Motor Vehicle Fuel Account in the Transportation Tax Fund. Funds distributed pursuant to this section to the Motor Vehicle Fuel Account shall be available, upon appropriation by the Legislature, to pay administrative costs of the board to enforce this part."]
  -- CA:60707.1@RTC60707.1.1996124109
  | .dieselSection7 =>
    ["In addition to the fine or imprisonment, or both, each person convicted under Section 60707 shall pay, in the court’s discretion, up to two dollars ($2) for each gallon of diesel fuel, or portion thereof, knowingly removed, entered, blended, or delivered into a fuel tank, or possessed, kept, stored, or retained for the purpose of removal or removed, or offered for removal, or entry, or entered, or for the purpose of sale, or actually sold, or offered for sale, or for the purpose of use, or actually used, or delivery into a fuel tank, or delivered into a fuel tank, or offered for delivery into a fuel tank, in violation of Section 60707, as determined by the court. Proceeds of the assessed penalty shall be distributed to the treasurer of the county in which the action was brought. After reimbursing the prosecuting agency for its costs of prosecution, and after deducting the county’s reasonable costs of administration, the remaining proceeds shall be distributed to the Motor Vehicle Fuel Account in the Transportation Tax Fund. Funds distributed pursuant to this section to the Motor Vehicle Fuel Account shall be available, upon appropriation by the Legislature, to pay administrative costs of the board to enforce this part."]
  -- CA:8732.5@RTC8732.5.19591180
  | .accountRecovery =>
    ["A vendor is relieved from liability to collect use fuel tax which became due and payable subsequent to July 1, 1958, insofar as the sales of the fuel are represented by accounts which have been found worthless and charged off for income tax purposes. If the vendor has previously paid the amount of the tax, he may, under rules and regulations prescribed by the board, take a credit in such amount. If any such accounts are thereafter in whole or in part collected by the vendor, the gallons of fuel represented by the amounts collected shall be included in the first return filed after such collection and the amount of the tax thereon paid with the return. The board may, at its option, require the seller to submit periodical reports listing accounts delinquent for a 90-day period or over."]
  -- US:6033
  | .exemptAnnual =>
    ["Except as provided in paragraph (3), every organization exempt from taxation under section 501(a) shall file an annual return, stating specifically the items of gross income, receipts, and disbursements, and such other information for the purpose of carrying out the internal revenue laws as the Secretary may by forms or regulations prescribe, and shall keep such records, render under oath such statements, make such other returns, and comply with such rules and regulations as the Secretary may from time to time prescribe; except that, in the discretion of the Secretary, any organization described in section 401(a) may be relieved from stating in its return any information which is reported in returns filed by the employer which established such organization.",
    "Every tax-exempt entity described in section 4965(c) shall file (in such form and manner and at such time as determined by the Secretary) a disclosure of—",
    "such entity’s being a party to any prohibited tax shelter transaction (as defined in section 4965(e)), and",
    "the identity of any other party to such transaction which is known by such tax-exempt entity.",
    "Paragraph (1) shall not apply to—",
    "churches, their integrated auxiliaries, and conventions or associations of churches,",
    "any organization (other than a private foundation, as defined in section 509(a)) described in subparagraph (C), the gross receipts of which in each taxable year are normally not more than $5,000, or",
    "the exclusively religious activities of any religious order.",
    "The Secretary may relieve any organization required under paragraph (1) (other than an organization described in section 509(a)(3)) to file an information return from filing such a return where he determines that such filing is not necessary to the efficient administration of the internal revenue laws.",
    "The organizations referred to in subparagraph (A)(ii) are—",
    "a religious organization described in section 501(c)(3);",
    "an educational organization described in section 170(b)(1)(A)(ii);",
    "a charitable organization, or an organization for the prevention of cruelty to children or animals, described in section 501(c)(3), if such organization is supported, in whole or in part, by funds contributed by the United States or any State or political subdivision thereof, or is primarily supported by contributions of the general public;",
    "an organization described in section 501(c)(3), if such organization is operated, supervised, or controlled by or in connection with a religious organization described in clause (i);",
    "an organization described in section 501(c)(8); and",
    "an organization described in section 501(c)(1), if such organization is a corporation wholly owned by the United States or any agency or instrumentality thereof, or a wholly-owned subsidiary of such a corporation.",
    "Every organization described in section 501(c)(3) which is subject to the requirements of subsection (a) shall furnish annually information, at such time and in such manner as the Secretary may by forms or regulations prescribe, setting forth—",
    "its gross income for the year,",
    "its expenses attributable to such income and incurred within the year,",
    "its disbursements within the year for the purposes for which it is exempt,",
    "a balance sheet showing its assets, liabilities, and net worth as of the beginning of such year,",
    "the total of the contributions and gifts received by it during the year, and the names and addresses of all substantial contributors,",
    "the names and addresses of its foundation managers (within the meaning of section 4946(b)(1)) and highly compensated employees,",
    "the compensation and other payments made during the year to each individual described in paragraph (6),",
    "in the case of an organization with respect to which an election under section 501(h) is effective for the taxable year, the following amounts for such organization for such taxable year:",
    "the lobbying expenditures (as defined in section 4911(c)(1)),",
    "the lobbying nontaxable amount (as defined in section 4911(c)(2)),",
    "the grass roots expenditures (as defined in section 4911(c)(3)), and",
    "the grass roots nontaxable amount (as defined in section 4911(c)(4)),",
    "such other information with respect to direct or indirect transfers to, and other direct or indirect transactions and relationships with, other organizations described in section 501(c) (other than paragraph (3) thereof) or section 527 as the Secretary may require to prevent—",
    "diversion of funds from the organization’s exempt purpose, or",
    "misallocation of revenues or expenses,",
    "the respective amounts (if any) of the taxes imposed on the organization, or any organization manager of the organization, during the taxable year under any of the following provisions (and the respective amounts (if any) of reimbursements paid by the organization during the taxable year with respect to taxes imposed on any such organization manager under any of such provisions):",
    "section 4911 (relating to tax on excess expenditures to influence legislation),",
    "section 4912 (relating to tax on disqualifying lobbying expenditures of certain organizations),",
    "section 4955 (relating to taxes on political expenditures of section 501(c)(3) organizations), except to the extent that, by reason of section 4962, the taxes imposed under such section are not required to be paid or are credited or refunded, and",
    "section 4959 (relating to taxes on failures by hospital organizations),",
    "the respective amounts (if any) of—",
    "the taxes imposed with respect to the organization on any organization manager, or any disqualified person, during the taxable year under section 4958 (relating to taxes on private excess benefit from certain charitable organizations), and",
    "reimbursements paid by the organization during the taxable year with respect to taxes imposed under such section,",
    "except to the extent that, by reason of section 4962, the taxes imposed under such section are not required to be paid or are credited or refunded,",
    "such information as the Secretary may require with respect to any excess benefit transaction (as defined in section 4958),",
    "such information with respect to disqualified persons as the Secretary may prescribe,",
    "such information as the Secretary may require with respect to disaster relief activities,",
    "in the case of an organization to which the requirements of section 501(r) apply for the taxable year—",
    "a description of how the organization is addressing the needs identified in each community health needs assessment conducted under section 501(r)(3) and a description of any such needs that are not being addressed together with the reasons why such needs are not being addressed, and",
    "the audited financial statements of such organization (or, in the case of an organization the financial statements of which are included in a consolidated financial statement with other organizations, such consolidated financial statement), and",
    "such other information for purposes of carrying out the internal revenue laws as the Secretary may require.",
    "For purposes of paragraph (8), if section 4911(f) applies to the organization for the taxable year, such organization shall furnish the amounts with respect to the affiliated group as well as with respect to such organization.",
    "In the case of an organization which is a private foundation (within the meaning of section 509(a))—",
    "the Secretary shall by regulations provide that the private foundation shall include in its annual return under this section such information (not required to be furnished by subsection (b) or the forms or regulations prescribed thereunder) as would have been required to be furnished under section 6056 (relating to annual reports by private foundations) as such section 6056 was in effect on January 1, 1979 , and",
    "the foundation managers shall furnish copies of the annual return under this section to such State officials, at such times, and under such conditions, as the Secretary may by regulations prescribe.",
    "Nothing in paragraph (1) shall require the inclusion of the name and address of any recipient (other than a disqualified person within the meaning of section 4946) of 1 or more charitable gifts or grants made by the foundation to such recipient as an indigent or needy person if the aggregate of such gifts or grants made by the foundation to such recipient during the year does not exceed $1,000.",
    "The following organizations shall comply with the requirements of this section in the same manner as organizations described in section 501(c)(3) which are exempt from tax under section 501(a):",
    "A trust described in section 4947(a)(1) (relating to nonexempt charitable trusts).",
    "A private foundation which is not exempt from tax under section 501(a).",
    "If this subsection applies to an organization for any taxable year, such organization—",
    "shall include on any return required to be filed under subsection (a) for such year information setting forth the total expenditures of the organization to which section 162(e)(1) applies and the total amount of the dues or other similar amounts paid to the organization to which such expenditures are allocable, and",
    "except as provided in paragraphs (2)(A)(i) and (3), shall, at the time of assessment or payment of such dues or other similar amounts, provide notice to each person making such payment which contains a reasonable estimate of the portion of such dues or other similar amounts to which such expenditures are so allocable.",
    "This subsection shall apply to any organization which is exempt from taxation under section 501 other than an organization described in section 501(c)(3).",
    "This subsection shall not apply to the in-house expenditures (within the meaning of section 162(e)(4)(B)(ii)) of an organization for a taxable year if such expenditures do not exceed $2,000. In determining whether a taxpayer exceeds the $2,000 limit under this clause, there shall not be taken into account overhead costs otherwise allocable to activities described in subparagraphs (A) and (D) of section 162(e)(1).",
    "This subsection shall not apply to any amount on which tax is imposed by reason of section 527(f).",
    "For purposes of this paragraph—",
    "Expenditures to which section 162(e)(1) applies shall be treated as paid out of dues or other similar amounts to the extent thereof.",
    "If expenditures to which section 162(e)(1) applies exceed the dues or other similar amounts for any taxable year, such excess shall be treated as expenditures to which section 162(e)(1) applies which are paid or incurred by the organization during the following taxable year.",
    "If an organization—",
    "elects not to provide the notices described in paragraph (1)(A) for any taxable year, or",
    "fails to include in such notices the amount allocable to expenditures to which section 162(e)(1) applies (determined on the basis of actual amounts rather than the reasonable estimates under paragraph (1)(A)(ii)),",
    "then there is hereby imposed on such organization for such taxable year a tax in an amount equal to the product of the highest rate of tax imposed by section 11 for the taxable year and the aggregate amount not included in such notices by reason of such election or failure.",
    "The Secretary may waive the tax imposed by subparagraph (A)(ii) for any taxable year if the organization agrees to adjust its estimates under paragraph (1)(A)(ii) for the following taxable year to correct any failures.",
    "For purposes of this title, the tax imposed by subparagraph (A) shall be treated in the same manner as a tax imposed by chapter 1 (relating to income taxes).",
    "Paragraph (1)(A) shall not apply to an organization which establishes to the satisfaction of the Secretary that substantially all of the dues or other similar amounts paid by persons to such organization are not deductible without regard to section 162(e).",
    "Every organization described in section 501(c)(4) which is subject to the requirements of subsection (a) shall include on the return required under subsection (a)—",
    "the information referred to in paragraphs (11), (12) and (13) of subsection (b) with respect to such organization, and",
    "in the case of the first such return filed by such an organization after submitting a notice to the Secretary under section 506(a), such information as the Secretary shall by regulation require in support of the organization’s treatment as an organization described in section 501(c)(4).",
    "This section shall apply to a political organization (as defined by section 527(e)(1)) which has gross receipts of $25,000 or more for the taxable year. In the case of a political organization which is a qualified State or local political organization (as defined in section 527(e)(5)), the preceding sentence shall be applied by substituting “$100,000” for “$25,000”.",
    "Political organizations described in paragraph (1) shall file an annual return—",
    "containing the information required, and complying with the other requirements, under subsection (a)(1) for organizations exempt from taxation under section 501(a), with such modifications as the Secretary considers appropriate to require only information which is necessary for the purposes of carrying out section 527, and",
    "containing such other information as the Secretary deems necessary to carry out the provisions of this subsection.",
    "Paragraph (2) shall not apply to an organization—",
    "which is a State or local committee of a political party, or political committee of a State or local candidate,",
    "which is a caucus or association of State or local officials,",
    "which is an authorized committee (as defined in section 301(6) of the Federal Election Campaign Act of 1971) of a candidate for Federal office,",
    "which is a national committee (as defined in section 301(14) of the Federal Election Campaign Act of 1971) of a political party,",
    "which is a United States House of Representatives or United States Senate campaign committee of a political party committee,",
    "which is required to report under the Federal Election Campaign Act of 1971 as a political committee (as defined in section 301(4) of such Act), or",
    "to which section 527 applies for the taxable year solely by reason of subsection (f)(1) of such section.",
    "The Secretary may relieve any organization required under paragraph (2) to file an information return from filing such a return if the Secretary determines that such filing is not necessary to the efficient administration of the internal revenue laws.",
    "Each controlling organization (within the meaning of section 512(b)(13)) which is subject to the requirements of subsection (a) shall include on the return required under subsection (a)—",
    "any interest, annuities, royalties, or rents received from each controlled entity (within the meaning of section 512(b)(13)),",
    "any loans made to each such controlled entity, and",
    "any transfers of funds between such controlling organization and each such controlled entity.",
    "Any organization the gross receipts of which in any taxable year result in such organization being referred to in subsection (a)(3)(A)(ii) or (a)(3)(B)—",
    "shall furnish annually, in electronic form, and at such time and in such manner as the Secretary may by regulations prescribe, information setting forth—",
    "the legal name of the organization,",
    "any name under which such organization operates or does business,",
    "the organization’s mailing address and Internet web site address (if any),",
    "the organization’s taxpayer identification number,",
    "the name and address of a principal officer, and",
    "evidence of the continuing basis for the organization’s exemption from the filing requirements under subsection (a)(1), and",
    "upon the termination of the existence of the organization, shall furnish notice of such termination.",
    "If an organization described in subsection (a)(1) or (i) fails to file the annual return or notice required under either subsection for 2 consecutive years, the Secretary shall notify the organization—",
    "that the Internal Revenue Service has no record of such a return or notice from such organization for 2 consecutive years, and",
    "about the revocation that will occur under subparagraph (B) if the organization fails to file such a return or notice by the due date for the next such return or notice required to be filed.",
    "The notification under the preceding sentence shall include information about how to comply with the filing requirements under subsections (a)(1) and (i).",
    "If an organization described in subsection (a)(1) or (i) fails to file an annual return or notice required under either subsection for 3 consecutive years, such organization’s status as an organization exempt from tax under section 501(a) shall be considered revoked on and after the date set by the Secretary for the filing of the third annual return or notice. The Secretary shall publish and maintain a list of any organization the status of which is so revoked.",
    "Any organization the tax-exempt status of which is revoked under paragraph (1) must apply in order to obtain reinstatement of such status regardless of whether such organization was originally required to make such an application.",
    "If, upon application for reinstatement of status as an organization exempt from tax under section 501(a), an organization described in paragraph (1) can show to the satisfaction of the Secretary evidence of reasonable cause for the failure described in such paragraph, the organization’s exempt status may, in the discretion of the Secretary, be reinstated effective from the date of the revocation under such paragraph.",
    "Every organization described in section 4966(d)(1) shall, on the return required under subsection (a) for the taxable year—",
    "list the total number of donor advised funds (as defined in section 4966(d)(2)) it owns at the end of such taxable year,",
    "indicate the aggregate value of assets held in such funds at the end of such taxable year, and",
    "indicate the aggregate contributions to and grants made from such funds during such taxable year.",
    "Every organization described in section 509(a)(3) shall, on the return required under subsection (a)—",
    "list the supported organizations (as defined in section 509(f)(3)) with respect to which such organization provides support,",
    "indicate whether the organization meets the requirements of clause (i), (ii), or (iii) of section 509(a)(3)(B), and",
    "certify that the organization meets the requirements of section 509(a)(3)(C).",
    "An organization described in section 501(c)(29) shall include on the return required under subsection (a) the following information:",
    "The amount of the reserves required by each State in which the organization is licensed to issue qualified health plans.",
    "The amount of reserves on hand.",
    "Any organization required to file a return under this section shall file such return in electronic form.",
    "Each applicable educational institution described in section 4968(c) which is subject to the requirements of subsection (a) shall include on the return required under subsection (a)—",
    "the number of tuition-paying students taken into account under section 4968(c), and",
    "the number of students of such institution (determined under the rules of section 4968(e)).",
    "For provisions relating to statements, etc., regarding exempt status of organizations, see section 6001. For reporting requirements as to certain liquidations, dissolutions, terminations, and contractions, see section 6043(b). For provisions relating to penalties for failure to file a return required by this section, see section 6652(c). For provisions relating to information required in connection with certain plans of deferred compensation, see section 6058."]
  -- CA:23772@RTC23772.2020594
  | .exemptState =>
    ["(a) For the purposes of this part—",
    "(1) Except as provided in paragraph (2), every organization exempt from taxation under Section 23701 and every trust treated as a private foundation because of Section 4947(a)(1) of the Internal Revenue Code shall file an annual return, stating specifically the items of gross income, receipts, and disbursements, and any other information for the purpose of carrying out the laws under this part as the Franchise Tax Board may by rules or regulations prescribe, and shall keep any records, render under oath any statements, make any other returns, and comply with any rules and regulations as the Franchise Tax Board may from time to time prescribe. The return shall be filed on or before the 15th day of the fifth full calendar month following the close of the taxable year.",
    "(2) Exceptions from filing—",
    "(A) Mandatory exceptions—Paragraph (1) shall not apply to—",
    "(i) Churches, their integrated auxiliaries, and conventions or association of churches,",
    "(ii) An organization (other than a private foundation as defined in Section 23709), the gross receipts of which in each taxable year are normally not more than fifty thousand dollars ($50,000), or",
    "(iii) The exclusively religious activities of any religious order.",
    "(B) Discretionary exceptions—The Franchise Tax Board may permit the filing of a simplified return for organizations based on either gross receipts or total assets or both gross receipts and total assets, or may permit the filing of an information statement (without fee), or may permit the filing of a group return for incorporated or unincorporated branches of a state or national organization where it determines that an information return is not necessary to the efficient administration of this part.",
    "(b) Every organization described in Section 23701d that is subject to the requirements of subdivision (a) is required to furnish annually information, at the time and in the manner as the Franchise Tax Board may by rules or regulations prescribe, setting forth all of the following:",
    "(1) Its gross income for the year.",
    "(2) Its expenses attributable to gross income and incurred within the year.",
    "(3) Its disbursements within the year for the purposes for which it is exempt.",
    "(4) A balance sheet showing its assets, liabilities, and net worth as of the beginning of that year.",
    "(5) The total of the contributions and gifts received by it during the year, and the names and addresses of all substantial contributors.",
    "(6) The names and addresses of its foundation manager (within the meaning of Section 4946 of the Internal Revenue Code) and highly compensated employees.",
    "(7) The compensation and other payments made during the year to each individual described in paragraph (6).",
    "(8) In the case of an organization with respect to which an election under Section 23704.5 is effective for the taxable year, the following amounts for that organization for that taxable year:",
    "(A) The lobbying expenditures (as defined in Section 4911(c)(1) of the Internal Revenue Code).",
    "(B) The lobbying nontaxable amount (as defined in Section 4911(c)(2) of the Internal Revenue Code).",
    "(C) The grassroots expenditures (as defined in Section 4911(c)(3) of the Internal Revenue Code).",
    "(D) The grassroots nontaxable amount (as defined in Section 4911(c)(4) of the Internal Revenue Code). For purposes of this paragraph, if Section 23740 applies to the organization for the taxable year, the organization shall furnish the amounts with respect to the affiliated group as well as with respect to the organization.",
    "(9) Other information with respect to direct or indirect transfers to, and other direct or indirect transactions and relationships with, other organizations described in Sections 23701a to 23701w, inclusive (other than Sections 23701d, 23701k, and 23701t), as the Franchise Tax Board may require to prevent either of the following:",
    "(A) Diversion of funds from the organization’s exempt purpose.",
    "(B) Misallocation of revenue or expense.",
    "(10) Information with respect to qualified disaster relief activities.",
    "(11) Any other relevant information as the Franchise Tax Board may prescribe.",
    "(12) Each controlling organization, within the meaning of Section 512(b)(13) of the Internal Revenue Code, which is subject to the requirements of subdivision (a), shall include on the return required under subdivision (a) all of the following information:",
    "(A) Any interest, royalties, annuities, or rents received from each controlled entity, within the meaning of Section 512(b)(13) of the Internal Revenue Code.",
    "(B) Any loans made to each controlled entity.",
    "(C) Any transfers of funds between such controlling organization and each such controlled entity.",
    "(13) (A) Any organization, the gross receipts of which in any taxable year result in the organization being referred to in clause (ii) of subparagraph (A) of paragraph (2) of subdivision (a), or subparagraph (B) of paragraph (2) of subdivision (a), shall do both of the following:",
    "(i) Furnish annually, in electronic form, and at the time and in the manner as may be prescribed by the Franchise Tax Board, the legal name of the organization, any name under which the organization operates or does business, the organization’s mailing address and the internet website address, if any, the organization’s taxpayer identification number, the name and address of a principal officer, and evidence of the continuing basis for the organization’s exemption from the filing requirements under paragraph (1) of subdivision (a).",
    "(ii) Upon termination of the existence of the organization, shall furnish notice of the termination.",
    "(B) This paragraph shall apply to notices and returns with respect to annual periods beginning on or after January 1, 2010.",
    "(14) (A) If an organization described in paragraph (1) of subdivision (a) or paragraph (13) of this subdivision fails to file an annual return or notice required under either paragraph (1) of subdivision (a) or paragraph (13) of this subdivision for three consecutive years, that organization’s status as an organization exempt from tax under Section 23701 shall be considered revoked on and after the date set by the Franchise Tax Board for the filing of the third annual return or notice. The Franchise Tax Board shall publish and maintain a list of any organization for which the tax-exempt status is revoked.",
    "(B) Any organization for which the tax-exempt status is revoked under subparagraph (A) must apply for reinstatement of that status regardless of whether that organization was originally required to make an application for tax-exempt status.",
    "(C) If, upon application for reinstatement of status as an organization exempt from tax under Section 23701, an organization described in subparagraph (A) can show to the satisfaction of the Franchise Tax Board evidence of reasonable cause for the failure described in that subparagraph, the organization’s exempt status may, in the discretion of the Franchise Tax Board, be reinstated effective from the date of the revocation under that subparagraph.",
    "(D) This paragraph shall apply to notices and returns with respect to annual periods beginning on or after January 1, 2010.",
    "(c) For the purposes of this part—",
    "(1) In the case of a failure to file a return required under this section on the date and in the manner prescribed therefor (determined with regard to any extension of time for filing), unless it is shown that the failure is due to reasonable cause, there shall be paid (on notice and demand by the Franchise Tax Board and in the same manner as tax) by the exempt organization or trust failing so to file, five dollars ($5) for each month or part thereof during which the failure continues, but the total amount imposed hereunder on any organization for failure to file any return may not exceed forty dollars ($40).",
    "(2) The Franchise Tax Board may make written demand upon a private foundation failing to file under paragraph (1) of this subdivision specifying therein a reasonable future date by which the filing shall be made, and if the filing is not made on or before that date, and unless it is shown that failure so to file is due to reasonable cause, there shall be paid (on notice and demand by the Franchise Tax Board and in the same manner as tax) by the person failing so to file, in addition to the penalty prescribed in paragraph (1), a penalty of five dollars ($5) each month or part thereof after the expiration of the time specified in the written demand during which the failure continues, but the total amount imposed hereunder on all persons for the failure to file shall not exceed twenty-five dollars ($25). If more than one person is liable under this paragraph for a failure to file, all of those persons shall be jointly and severally liable with respect to the failure. The term “person” as used herein means any officer, director, trustee, employee, member, or other individual who is under a duty to perform the act in respect of which the violation occurs.",
    "(3) This subdivision shall not apply with respect to any notice required under paragraph (13) of subdivision (b).",
    "(d) The amendments made to this section by Chapter 858 of the Statutes of 2012 shall apply to taxable years beginning on or after January 1, 2012.",
    "(e) The amendments made to this section by the act adding this subdivision shall become operative on January 1, 2021."]
  -- CA:23771@RTC23771.2000862101
  | .authority23771 =>
    ["(a) Except as provided in subdivision (b), every organization, otherwise exempt under Article 1 (commencing with Section 23701), but having income of the character described in Article 2 (commencing with Section 23731), shall file a return, verified by an executive officer under penalty of perjury in the form prescribed by the Franchise Tax Board, on or before the 15th day of the fifth month following the close of the taxable year, reporting its income from those activities and shall pay a tax as required by Section 23731 on its unrelated business taxable income as defined in Section 23732.",
    "(b) An education IRA described in Section 23712 shall file a return described in subdivision (a) on or before the 15th day of the fourth month following the close of the taxable year."]
  -- CA:23774@RTC23774.2000862103
  | .authority23774 =>
    ["(a) Except as provided in subdivision (b), every organization exempt from filing an annual information return by reason of subdivision (a) of Section 23772, may be required to file an annual statement on or before the 15th day of the fifth calendar month following the close of the taxable year setting forth in the manner as may be required by the Franchise Tax Board the following information: the name and address of the organization, its major activities, its sources of income, and the section of the Internal Revenue Code under which it is exempt. Organizations other than those described in clause (i) and (iii) of subparagraph (A) of paragraph (2) of subdivision (a) of Section 23772 may also be required by the Franchise Tax Board to furnish information with respect to their gross receipts and their assets.",
    "(b) Every religious organization exempt from filing an annual information return by reason of subdivision (a) of Section 23772, which because of sincerely held religious convictions refuses to file an annual statement as prescribed in subdivision (a), may submit in lieu thereof a notarized statement on its organizational letterhead containing the following information: the name and address of the organization, its major activities, its sources of income, and the section of the Internal Revenue Code under which it is exempt. That information shall be for the sole purpose of verifying the absence of unrelated business income of the organization. The statement shall be submitted on or before the 15th day of the fifth calendar month following the close of the taxable year."]
  -- CA:23775@RTC23775.2000862104
  | .authority23775 =>
    ["Except for purposes of amending the articles of incorporation to set forth a new name, under regulations prescribed by the Franchise Tax Board, the corporate powers, rights and privileges of an exempt domestic corporation may be suspended and the exercise of the corporate powers, rights and privileges of a foreign exempt corporation in this state may be forfeited if the organization fails to file the annual return or statement required under Section 23772 or 23774, or pay any amount due under Section 23703 or 23772 on or before the last day of the 12th month following the close of the taxable year."]
  -- CA:23776@RTC23776.199998792
  | .authority23776 =>
    ["(a) Any organization which has suffered the suspension or forfeiture provided for in Section 23775 may, in accordance with Section 23305a, be relieved therefrom upon the filing of all of the following:",
    "(1) An application for revivor.",
    "(2) When required by the Franchise Tax Board, a new application for exemption under Section 23701.",
    "(3) Any returns, statements, notifications, or amounts due under Sections 23772, 23774, or 23775 which were not previously submitted or paid and which resulted in the suspension or forfeiture.",
    "(4) An information return or statement and the amounts specified under Section 23772 for each year, or part thereof, during the period of suspension or forfeiture in which the organization conducted any activities or received income, grants, gifts or any other asset.",
    "(b) Any organization exempt from tax under Section 23701 which has suffered the suspension or forfeiture provided for in Section 23301 or 23301.5 may be required by the Franchise Tax Board to file a new application for exemption in connection with an application for revivor under Section 23305."]
  -- CA:23777@RTC23777.2000862105
  | .authority23777 =>
    ["The exemption granted to any organization under the provisions of Article 1 (commencing with Section 23701) of this chapter may be revoked by the Franchise Tax Board if the organization fails to—",
    "(a) File any return required under this chapter or pay any amount due under this part or Part 10.2 (commencing with Section 18401) on or before the last day of the 12th month following the close of the taxable year;",
    "(b) Comply with Section 19504 (relating to powers of the Franchise Tax Board to examine records and subpoena witnesses); or",
    "(c) Confine its activities to those permitted by the section under which the exemption was granted."]
  -- CA:23778@RTC23778.2020596
  | .authority23778 =>
    ["An organization whose exemption was revoked under Section 23703 or 23777 may be reestablished as an exempt organization upon:",
    "(a) The filing or payment of both of the following:",
    "(1) A new application for exemption.",
    "(2) Any returns, statements, or payment of any amounts due under this part or Part 10.2 (commencing with Section 18401) that were not previously submitted or paid and that resulted in the revocation.",
    "(b) When revocation occurred under subdivision (c) of Section 23777, satisfactory proof that all of the following have occurred:",
    "(1) The organization has corrected its nonexempt activities.",
    "(2) That it will operate in an exempt manner in the future.",
    "(3) The payment of any tax for periods the organization was not qualified for exemption."]
  -- US:6514
  | .error =>
    ["A refund of any portion of an internal revenue tax shall be considered erroneous and a credit of any such portion shall be considered void—",
    "If made after the expiration of the period of limitation for filing claim therefor, unless within such period claim was filed; or",
    "In the case of a claim filed within the proper time and disallowed by the Secretary, if the credit or refund was made after the expiration of the period of limitation for filing suit, unless within such period suit was begun by the taxpayer.",
    "For procedure by the United States to recover erroneous refunds, see sections 6532(b) and 7405.",
    "Any credit against a liability in respect of any taxable year shall be void if any payment in respect of such liability would be considered an overpayment under section 6401(a)."]
  -- US:6532
  | .period =>
    ["No suit or proceeding under section 7422(a) for the recovery of any internal revenue tax, penalty, or other sum, shall be begun before the expiration of 6 months from the date of filing the claim required under such section unless the Secretary renders a decision thereon within that time, nor after the expiration of 2 years from the date of mailing by certified mail or registered mail by the Secretary to the taxpayer of a notice of the disallowance of the part of the claim to which the suit or proceeding relates.",
    "The 2-year period prescribed in paragraph (1) shall be extended for such period as may be agreed upon in writing between the taxpayer and the Secretary.",
    "If any person files a written waiver of the requirement that he be mailed a notice of disallowance, the 2-year period prescribed in paragraph (1) shall begin on the date such waiver is filed.",
    "Any consideration, reconsideration, or action by the Secretary with respect to such claim following the mailing of a notice by certified mail or registered mail of disallowance shall not operate to extend the period within which suit may be begun.",
    "For substitution of 120-day period for the 6-month period contained in paragraph (1) in a title 11 case, see section 505(a)(2) of title 11 of the United States Code.",
    "Recovery of an erroneous refund by suit under section 7405 shall be allowed only if such suit is begun within 2 years after the making of such refund, except that such suit may be brought at any time within 5 years from the making of the refund if it appears that any part of the refund was induced by fraud or misrepresentation of a material fact.",
    "Except as provided by paragraph (2), no suit or proceeding under section 7426 shall be begun after the expiration of 2 years from the date of the levy or agreement giving rise to such action.",
    "If a request is made for the return of property described in section 6343(b), the 2-year period prescribed in paragraph (1) shall be extended for a period of 12 months from the date of filing of such request or for a period of 6 months from the date of mailing by registered or certified mail by the Secretary to the person making such request of a notice of disallowance of the part of the request to which the action relates, whichever is shorter."]
  -- US:6602
  | .interest =>
    ["Any portion of an internal revenue tax (or any interest, assessable penalty, additional amount, or addition to tax) which has been erroneously refunded, and which is recoverable by suit pursuant to section 7405, shall bear interest at the underpayment rate established under section 6621 from the date of the payment of the refund."]
  -- US:7405
  | .suit =>
    ["Any portion of a tax imposed by this title, refund of which is erroneously made, within the meaning of section 6514, may be recovered by civil action brought in the name of the United States.",
    "Any portion of a tax imposed by this title which has been erroneously refunded (if such refund would not be considered as erroneous under section 6514) may be recovered by civil action brought in the name of the United States.",
    "For provision relating to interest on erroneous refunds, see section 6602.",
    "For periods of limitations on actions under this section, see section 6532(b)."]
  -- CA:17008@RTC17008.1955939
  | .ventureFrame =>
    ["“Partnership” includes a syndicate, group, pool, joint venture, or other unincorporated organization, through or by means of which any business, financial operation, or venture is carried on, and which is not, within the meaning of this part, a trust or estate or a corporation.",
    "“Partner” includes a member in such a syndicate, group, pool, joint venture, or organization.",
    "A person shall be recognized as a partner for income purposes if he owns a capital interest in a partnership in which capital is a material income-producing factor, whether or not such interest was derived by purchase or gift from any other person."]
  -- CA:17008.5@RTC17008.5.2010141
  | .pubFrame =>
    ["Section 7704 of the Internal Revenue Code, relating to certain publicly traded partnerships treated as corporations, shall apply, except as otherwise provided.",
    "(a) Section 7704(a) of the Internal Revenue Code shall not apply to an electing 1987 partnership, as defined in Section 23038.5, which is subject to the tax imposed by Section 23038.5.",
    "(b) The amendment made to this section by Chapter 611 of the Statutes of 1997 shall apply to taxable years beginning on or after January 1, 1998.",
    "(c) Section 7704(d) of the Internal Revenue Code, relating to qualifying income, shall apply, except as otherwise provided, without regard to taxable year to the same extent as applicable for federal income tax purposes.",
    "(d) The amendment to this section by the act amending this subdivision shall apply to taxable years beginning on or after January 1, 2010."]
  -- CA:17010@RTC17010.1955939
  | .personalPeriod =>
    ["“Taxable year” means the calendar year or the fiscal year upon the basis of which the taxable income is computed under this part. If no fiscal year has been established, “taxable year” means the calendar year.",
    "“Taxable year” means, in the case of a return made for a fractional part of a year under this part or under regulations prescribed by the Franchise Tax Board, the period for which the return is made."]
  -- CA:17014@RTC17014.199412434
  | .residentLeg =>
    ["(a) “Resident” includes:",
    "(1) Every individual who is in this state for other than a temporary or transitory purpose.",
    "(2) Every individual domiciled in this state who is outside the state for a temporary or transitory purpose.",
    "(b) Any individual (and spouse) who is domiciled in this state shall be considered outside this state for a temporary or transitory purpose while that individual:",
    "(1) Holds an elective office of the government of the United States, or",
    "(2) Is employed on the staff of an elective officer in the legislative branch of the government of the United States as described in paragraph (1), or",
    "(3) Holds an appointive office in the executive branch of the government of the United States (other than the armed forces of the United States or career appointees in the United States Foreign Service) if the appointment to that office was by the President of the United States and subject to confirmation by the Senate of the United States and whose tenure of office is at the pleasure of the President of the United States.",
    "(c) Any individual who is a resident of this state continues to be a resident even though temporarily absent from the state.",
    "(d) For any taxable year beginning on or after January 1, 1994, any individual domiciled in this state who is absent from the state for an uninterrupted period of at least 546 consecutive days under an employment-related contract shall be considered outside this state for other than a temporary or transitory purpose.",
    "(1)For purposes of this subdivision, returns to this state, totaling in the aggregate not more than 45 days during a taxable year, shall be disregarded.",
    "(2)This subdivision shall not apply to any individual, including any spouse described in paragraph (3), who has income from stocks, bonds, notes, or other intangible personal property in excess of two hundred thousand dollars ($200,000) in any taxable year in which the employment-related contract is in effect. In the case of an individual who is married, this paragraph shall be applied to the income of each spouse separately.",
    "(3)Any spouse who is absent from the state for an uninterrupted period of at least 546 consecutive days to accompany a spouse who, under this subdivision, is considered outside this state for other than a temporary or transitory purpose shall, for purposes of this subdivision, also be considered outside this state for other than a temporary or transitory purpose.",
    "(4) This subdivision shall not apply to any individual if the principal purpose of the individual’s absence from this state is to avoid any tax imposed by this part."]
  -- CA:17015.5@RTC17015.5.20019201
  | .partYearStatus =>
    ["For purposes of Part 10.2 (commencing with Section 18401) and this part, the term “part-year resident” means a taxpayer who meets both of the following conditions during the same taxable year.",
    "(a) Is a resident of this state during a portion of the taxable year.",
    "(b) Is a nonresident of this state during a portion of the taxable year."]
  -- CA:17020.12@RTC17020.12.202112438
  | .labor =>
    ["(a) For the purposes of this part, except as otherwise provided, the determination of whether an individual is an employee shall be governed by Article 1.5 (commencing with Section 2775) of Chapter 2 of Division 3 of the Labor Code.",
    "(b) Section 7701(a)(20) of the Internal Revenue Code, relating to definition of “employee,” applies, except as otherwise provided."]
  -- CA:17020.15@RTC17020.15.2010143
  | .convention =>
    ["(a) Section 7701(n) of the Internal Revenue Code, relating to convention or association of churches, shall apply, except as otherwise provided.",
    "(b) The phrase “this part” shall be substituted for “this title” in Section 7701(n) of the Internal Revenue Code."]
  -- CA:17020.6@RTC17020.6.2010142
  | .insuredParty =>
    ["For purposes of this part:",
    "(a) Section 7702 of the Internal Revenue Code, relating to life insurance contracts, shall apply, except as otherwise provided.",
    "(b) Section 7702A of the Internal Revenue Code, relating to modified endowment contract defined, shall apply, except as otherwise provided.",
    "(c) (1) Section 7702B of the Internal Revenue Code, relating to treatment of qualified long-term care insurance, shall apply, except as otherwise provided.",
    "(2) The amendments made by Section 844 of the Pension Protection Act of 2006 (Public Law 109-280) to Section 7702B of the Internal Revenue Code shall not apply."]
  -- CA:17021.7@RTC17021.7.20074261
  | .rdpTreatment =>
    ["(a) (1) For purposes of this part, the domestic partner of the taxpayer shall be treated as the spouse of the taxpayer for purposes of applying only Sections 105(b), 106(a), 162(l), 162(n), and 213(a) of the Internal Revenue Code and for purposes of determining whether an individual is the taxpayer’s “dependent” or “member of their family” as these terms are used in those sections.",
    "(2) This subdivision shall apply to each taxable year beginning on or after January 1, 2002.",
    "(b) (1) Except as otherwise provided, the domestic partner or former domestic partner of a taxpayer shall be treated as the spouse or former spouse of that taxpayer for purposes of applying provisions of this part, Part 10.2 (commencing with Section 18401), Part 10.7 (commencing with Section 21001), and Part 11 (commencing with Section 23001), and for purposes of applying provisions of the Internal Revenue Code that are applicable for purposes of this part, Part 10.2, Part 10.7, or Part 11.",
    "(2) A domestic partner shall not be treated as the spouse of a taxpayer as required by paragraph (1) in the following circumstances:",
    "(A) Where the treatment would result in the classification of a business entity for purposes of this part, Part 10.2, or Part 11 that would be different than the classification of that business entity for federal income tax purposes.",
    "(B) Where the treatment required by paragraph (1) would result in disqualification for federal income tax purposes of a plan that otherwise qualifies under Section 401(a) of the Internal Revenue Code.",
    "(C) Where the treatment would result in a tax-favored account that would not be qualified as a tax-favored account for federal income tax purposes. For purposes of this subparagraph, “tax-favored account” means an individual account, plan, or arrangement that is exempt from income tax under Chapter 1 of the Internal Revenue Code, including an individual retirement account, as described in Section 408 of the Internal Revenue Code, an Archer MSA, as described in Section 220 of the Internal Revenue Code, a qualified tuition program, as described in Section 529 of the Internal Revenue Code, and a Coverdell education savings account, as described in Section 530 of the Internal Revenue Code.",
    "(3) The amendments made by the act adding this subdivision shall be operative for each taxable year beginning on or after January 1, 2007.",
    "(c) For purposes of this section, the term “domestic partner” means an individual partner in a domestic partner relationship within the meaning of Section 297 of the Family Code."]
  -- CA:17024.5@RTC17024.5.20262361
  | .stateIncorporation =>
    ["(a) (1) Unless otherwise specifically provided, the terms “Internal Revenue Code,” “Internal Revenue Code of 1954,” or “Internal Revenue Code of 1986,” for purposes of this part, mean Title 26 of the United States Code, including all amendments thereto as enacted on the specified date for the applicable taxable year as follows:",
    "Taxable Year | Specified Date of Internal Revenue Code Sections (A) For taxable years beginning on or after | January 1, 1983, and on or before December | 31, 1983 | January 15, 1983 (B) For taxable years beginning on or after | January 1, 1984, and on or before December | 31, 1984 | January 1, 1984 (C) For taxable years beginning on or after | January 1, 1985, and on or before December | 31, 1985 | January 1, 1985 (D) For taxable years beginning on or after | January 1, 1986, and on or before December | 31, 1986 | January 1, 1986 (E) For taxable years beginning on or after | January 1, 1987, and on or before December | 31, 1988 | January 1, 1987 (F) For taxable years beginning on or after | January 1, 1989, and on or before December | 31, 1989 | January 1, 1989 (G) For taxable years beginning on or after | January 1, 1990, and on or before December | 31, 1990 | January 1, 1990 (H) For taxable years beginning on or after | January 1, 1991, and on or before December | 31, 1991 | January 1, 1991 (I) For taxable years beginning on or after | January 1, 1992, and on or before December | 31, 1992 | January 1, 1992 (J) For taxable years beginning on or after | January 1, 1993, and on or before December | 31, 1996 | January 1, 1993 (K) For taxable years beginning on or after | January 1, 1997, and on or before December | 31, 1997 | January 1, 1997 (L) For taxable years beginning on or after | January 1, 1998, and on or before December | 31, 2001 | January 1, 1998 (M) For taxable years beginning on or after | January 1, 2002, and on or before December | 31, 2004 | January 1, 2001 (N) For taxable years beginning on or after | January 1, 2005, and on or before December | 31, 2009 | January 1, 2005 (O) For taxable years beginning on or after | January 1, 2010, and on or before December | 31, 2014 | January 1, 2009 (P) For taxable years beginning on or after | January 1, 2015, and on or before December 31, 2024 | January 1, 2015 (Q) For taxable years beginning on or after January 1, 2025 | January 1, 2025",
    "(2) (A) Unless otherwise specifically provided, for federal laws enacted on or after January 1, 1987, and on or before the specified date for the taxable year, uncodified provisions that relate to provisions of the Internal Revenue Code that are incorporated for purposes of this part shall be applicable to the same taxable years as the incorporated provisions.",
    "(B) In the case where Section 901 of the Economic Growth and Tax Relief Act of 2001 (Public Law 107-16) applies to any provision of the Internal Revenue Code that is incorporated for purposes of this part, Section 901 of the Economic Growth and Tax Relief Act of 2001 shall apply for purposes of this part in the same manner and to the same taxable years as it applies for federal income tax purposes.",
    "(3) Subtitle G (Tax Technical Corrections) and Part I of Subtitle H (Repeal of Expired or Obsolete Provisions) of the Revenue Reconciliation Act of 1990 (Public Law 101-508) modified numerous provisions of the Internal Revenue Code and provisions of prior federal acts, some of which are incorporated by reference into this part. Unless otherwise provided, the provisions described in the preceding sentence, to the extent that they modify provisions that are incorporated into this part, are declaratory of existing law and shall be applied in the same manner and for the same periods as specified in the Revenue Reconciliation Act of 1990.",
    "(b) Unless otherwise specifically provided, when applying any provision of the Internal Revenue Code for purposes of this part, a reference to any of the following is not applicable for purposes of this part:",
    "(1) Except as provided in Chapter 4.5 (commencing with Section 23800) of Part 11 of Division 2, an electing small business corporation, as defined in Section 1361(b) of the Internal Revenue Code.",
    "(2) Domestic international sales corporations (DISC), as defined in Section 992(a) of the Internal Revenue Code.",
    "(3) A personal holding company, as defined in Section 542 of the Internal Revenue Code.",
    "(4) A foreign personal holding company, as defined in Section 552 of the Internal Revenue Code.",
    "(5) A foreign trust, as defined in Section 679 of the Internal Revenue Code.",
    "(6) Foreign income taxes and foreign income tax credits.",
    "(7) Section 911 of the Internal Revenue Code, relating to citizens or residents of the United States living abroad.",
    "(8) A foreign corporation, except that Section 367 of the Internal Revenue Code shall be applicable.",
    "(9) Federal tax credits and carryovers of federal tax credits.",
    "(10) Nonresident aliens.",
    "(11) Deduction for personal exemptions, as provided in Section 151 of the Internal Revenue Code.",
    "(12) The tax on generation-skipping transfers imposed by Section 2601 of the Internal Revenue Code.",
    "(13) The tax, relating to estates, imposed by Section 2001 or 2101 of the Internal Revenue Code.",
    "(c) (1) The provisions contained in Sections 41 to 44, inclusive, and Section 172 of the Tax Reform Act of 1984 (Public Law 98-369), relating to treatment of debt instruments, is not applicable for taxable years beginning before January 1, 1987.",
    "(2) The provisions contained in Public Law 99-121, relating to the treatment of debt instruments, is not applicable for taxable years beginning before January 1, 1987.",
    "(3) For each taxable year beginning on or after January 1, 1987, the provisions referred to by paragraphs (1) and (2) shall be applicable for purposes of this part in the same manner and with respect to the same obligations as the federal provisions, except as otherwise provided in this part.",
    "(d) When applying the Internal Revenue Code for purposes of this part, regulations promulgated in final form or issued as temporary regulations by “the secretary” shall be applicable as regulations under this part to the extent that they do not conflict with this part or with regulations issued by the Franchise Tax Board.",
    "(e) Whenever this part allows a taxpayer to make an election, the following rules shall apply:",
    "(1) A proper election filed with the Internal Revenue Service in accordance with the Internal Revenue Code or regulations issued by “the secretary” shall be deemed to be a proper election for purposes of this part, unless otherwise provided in this part or in regulations issued by the Franchise Tax Board.",
    "(2) A copy of that election shall be furnished to the Franchise Tax Board upon request.",
    "(3) (A) Except as provided in subparagraph (B), in order to obtain treatment other than that elected for federal purposes, a separate election shall be filed at the time and in the manner required by the Franchise Tax Board.",
    "(B) (i) If a taxpayer makes a proper election for federal income tax purposes prior to the time that taxpayer becomes subject to the tax imposed under this part or Part 11 (commencing with Section 23001), that taxpayer is deemed to have made the same election for purposes of the tax imposed by this part, Part 10.2 (commencing with Section 18401), and Part 11 (commencing with Section 23001), as applicable, and that taxpayer may not make a separate election for California tax purposes unless that separate election is expressly authorized by this part, Part 10.2 (commencing with Section 18401), or Part 11 (commencing with Section 23001), or by regulations issued by the Franchise Tax Board.",
    "(ii) If a taxpayer has not made a proper election for federal income tax purposes prior to the time that taxpayer becomes subject to tax under this part or Part 11 (commencing with Section 23001), that taxpayer may not make a separate California election for purposes of this part, Part 10.2 (commencing with Section 18401), or Part 11 (commencing with Section 23001), unless that separate election is expressly authorized by this part, Part 10.2 (commencing with Section 18401), or Part 11 (commencing with Section 23001), or by regulations issued by the Franchise Tax Board.",
    "(iii) This subparagraph applies only to the extent that the provisions of the Internal Revenue Code or the regulation issued by “the secretary” authorizing an election for federal income tax purposes apply for purposes of this part, Part 10.2 (commencing with Section 18401) or Part 11 (commencing with Section 23001).",
    "(f) Whenever this part allows or requires a taxpayer to file an application or seek consent, the rules set forth in subdivision (e) shall be applicable with respect to that application or consent.",
    "(g) When applying the Internal Revenue Code for purposes of determining the statute of limitations under this part, any reference to a period of three years shall be modified to read four years for purposes of this part.",
    "(h) When applying, for purposes of this part, any section of the Internal Revenue Code or any applicable regulation thereunder, all of the following shall apply:",
    "(1) References to “adjusted gross income” shall mean the amount computed in accordance with Section 17072, except as provided in paragraph (2).",
    "(2) (A) Except as provided in subparagraph (B), references to “adjusted gross income” for purposes of computing limitations based upon adjusted gross income, shall mean the amount required to be shown as adjusted gross income on the federal tax return for the same taxable year.",
    "(B) In the case of registered domestic partners and former registered domestic partners, adjusted gross income, for the purposes of computing limitations based upon adjusted gross income, shall mean the adjusted gross income on a federal tax return computed as if the registered domestic partner or former registered domestic partner was treated as a spouse or former spouse, respectively, for federal income tax purposes, and used the same filing status that was used on the state tax return for the same taxable year.",
    "(3) Any reference to “subtitle” or “chapter” shall mean this part.",
    "(4) The provisions of Section 7806 of the Internal Revenue Code, relating to construction of title, shall apply.",
    "(5) Any provision of the Internal Revenue Code that becomes operative on or after the specified date for that taxable year shall become operative on the same date for purposes of this part.",
    "(6) Any provision of the Internal Revenue Code that becomes inoperative on or after the specified date for that taxable year shall become inoperative on the same date for purposes of this part.",
    "(7) Due account shall be made for differences in federal and state terminology, effective dates, substitution of “Franchise Tax Board” for “secretary” when appropriate, and other obvious differences.",
    "(8) Except as otherwise provided, any reference to Section 501 of the Internal Revenue Code shall be interpreted to also refer to Section 23701.",
    "(i) Any reference to a specific provision of the Internal Revenue Code shall include modifications of that provision, if any, in this part."]
  -- CA:17029.5@RTC17029.5.1987113814
  | .preReform =>
    ["(a) The enactment of the act adding this section to the code shall not deprive any taxpayer of any carryover of a credit, excess contribution, or loss to which that taxpayer was entitled under this part, including all amendments enacted prior to January 1, 1987.",
    "(b) The carryover of the credit, excess contribution, or loss shall be allowed to be carried forward under the act adding this section to the code for the same period of time as the taxpayer would have been entitled to carry that item forward under prior law.",
    "(c) For purposes of applying the provisions of the act adding this section to the code, the basis or recomputed basis of any asset acquired prior to January 1, 1987, shall be determined under the law at the time the asset was acquired and any adjustments to basis shall be computed as follows:",
    "(1) Any adjustments to basis for taxable years beginning prior to January 1, 1987, shall be computed under applicable provisions of this part, including all amendments enacted prior to January 1, 1987; and",
    "(2) Any adjustments to basis for taxable years beginning on or after January 1, 1987, shall be computed under the applicable provisions of the act adding this section to the code."]
  -- CA:17034@RTC17034.19938777.1
  | .timingAct =>
    ["Unless otherwise specifically provided therein, the provisions of any act:",
    "(a) That affect the imposition or computation of taxes, additions to tax, penalties, or the allowance of credits against the tax, shall be applied to taxable years beginning on or after January 1 of the year in which the act takes effect.",
    "(b) That otherwise affect the provisions of this part shall be applied on and after the date the act takes effect."]
  -- CA:17037@RTC17037.20202
  | .relatedSources =>
    ["Provisions in other codes or general law statutes which are related to this part include all of the following:",
    "(a) Chapter 20.6 (commencing with Section 9891) of Division 3 of the Business and Professions Code, relating to tax preparers.",
    "(b) Part 10.2 (commencing with Section 18401), relating to the administration of franchise and income tax laws.",
    "(c) Part 10.5 (commencing with Section 20501), relating to the Property Tax Assistance and Postponement Law.",
    "(d) Part 10.7 (commencing with Section 21001), relating to the Taxpayers’ Bill of Rights.",
    "(e) Part 11 (commencing with Section 23001), relating to the Corporation Tax Law.",
    "(f) Sections 15700 to 15702.1, inclusive, of the Government Code, relating to the Franchise Tax Board.",
    "(g) Article 8 (commencing with Section 7464.5) of Chapter 10.5 of Division 3 of the Business and Professions Code."]
  -- CA:17038@RTC17038.198332382.5
  | .priceSeries =>
    ["(a) For purposes of this part, unless expressly otherwise provided, for taxable years beginning before January 1, 1984, references to the California Consumer Price Index shall mean the California Consumer Price Index for All Urban Consumers (old series).",
    "(b) For taxable years beginning on or after January 1, 1984, references to the California Consumer Price Index shall mean the California Consumer Price Index for All Urban Consumers as modified for rental equivalence homeownership (new series)."]
  -- CA:17731@RTC17731.200569137
  | .sec17731 =>
    ["(a) Subchapter J of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to estates, trusts, beneficiaries, and decedents, shall apply, except as otherwise provided.",
    "(b) Section 692(d)(2) of the Internal Revenue Code, relating to the ten thousand-dollar ($10,000) minimum benefit, does not apply."]
  -- CA:17731.5@RTC17731.5.20023526
  | .sec17731_5 =>
    ["(a) Section 641(c)(2)(A) of the Internal Revenue Code is modified to read: “The amount of the tax imposed by subdivision (e) of Section 17041 shall be determined by using the highest rate of tax applicable to an individual under subdivision (a) of Section 17041.”",
    "(b) Section 641(c)(2)(B) of the Internal Revenue Code is modified to read: “The credit allowed under subdivision (b) of Section 17733 shall be zero.”"]
  -- CA:17733@RTC17733.200569137.5
  | .sec17733 =>
    ["(a) An estate shall be allowed a credit of ten dollars ($10) against the tax imposed under Section 17041, less any amounts imposed under paragraph (1) of subdivision (d) or paragraph (1) of subdivision (e), or both, of Section 17560.",
    "(b) (1) Except as provided in paragraph (2), a trust shall be allowed a credit of one dollar ($1) against the tax imposed under Section 17041, less any amounts imposed under paragraph (1) of subdivision (d) or paragraph (1) of subdivision (e), or both, of Section 17560.",
    "(2) (A) A disability trust, as defined in Section 642(b)(2)(C) of the Internal Revenue Code, shall be allowed a credit in an amount equal to the personal exemption credit authorized for a single individual pursuant to subdivision (a) of Section 17054.",
    "(B) The credit authorized by subparagraph (A) shall be subject to the credit reduction provisions of Section 17054.1. For purposes of making the adjustments required by Section 17054.1, the adjusted gross income of the disability trust shall be computed in accordance with Section 67(e) of the Internal Revenue Code, relating to determination of adjusted gross income in case of estates and trusts.",
    "(C) This paragraph applies to taxable years beginning on or after January 1, 2004.",
    "(c) The credits allowed by this section shall be in lieu of the credits allowed under Section 17054 (relating to credit for personal exemption)."]
  -- CA:17736@RTC17736.201892195
  | .sec17736 =>
    ["(a) Section 642(c)(2) of the Internal Revenue Code is modified for purposes of this part by substituting “December 31, 1970” for “October 9, 1969” throughout that paragraph.",
    "(b) In the case of a trust, the deduction allowed by Section 642(c) of the Internal Revenue Code is subject to Section 681 of the Internal Revenue Code, relating to limitation on charitable deduction."]
  -- CA:17737@RTC17737.202623626
  | .sec17737 =>
    ["(a) For purposes of computing the taxable income of the estate or trust and the taxable income of a spouse to whom Section 682(a) of the Internal Revenue Code, relating to income of an estate or trust in the case of divorce, etc., as it read on January 1, 2015, applies, that spouse shall be considered as the beneficiary for purposes of this chapter.",
    "(b) Subdivision (a) shall not apply for any divorce or separation instrument executed after December 31, 2025, or for any divorce or separation instrument executed on or before December 31, 2025, and modified after that date, if the modification expressly provides that the amendments made by this subdivision apply to such modification."]
  -- CA:17742@RTC17742.198348859
  | .sec17742 =>
    ["(a) Except as otherwise provided in this chapter, the income of an estate or trust is taxable to the estate or trust. The tax applies to the entire taxable income of an estate, if the decedent was a resident, regardless of the residence of the fiduciary or beneficiary, and to the entire taxable income of a trust, if the fiduciary or beneficiary (other than a beneficiary whose interest in such trust is contingent) is a resident, regardless of the residence of the settlor.",
    "(b) For purposes of this article the residence of a corporate fiduciary of a trust means the place where the corporation transacts the major portion of its administration of the trust."]
  -- CA:17745@RTC17745.198348859
  | .sec17745 =>
    ["(a) If, for any reason, the taxes imposed on income of a trust which is taxable to the trust because the fiduciary or beneficiary is a resident of this state are not paid when due and remain unpaid when that income is distributable to the beneficiary, or in case the income is distributable to the beneficiary before the taxes are due, if the taxes are not paid when due, such income shall be taxable to the beneficiary when distributable to him except that in the case of a nonresident beneficiary such income shall be taxable only to the extent it is derived from sources within this state.",
    "(b) If no taxes have been paid on the current or accumulated income of the trust because the resident beneficiary’s interest in the trust was contingent such income shall be taxable to the beneficiary when distributed or distributable to him or her.",
    "(c) The tax on that income which is taxable to the beneficiary under subdivisions (a) or (b) is a tax on the receipt of that income distributed or on the constructive receipt of that distributable income. For purposes of this section income accumulated by a trust continues to be income even though the trust provides that the income (ordinary or capital) shall become a part of the corpus.",
    "(d) The tax attributable to the inclusion of that income in the gross income of that beneficiary for the year that income is distributed or distributable under subdivision (b) shall be the aggregate of the taxes which would have been attributable to that income had it been included in the gross income of that beneficiary ratably for the year of distribution and the five preceding taxable years, or for the period that the trust accumulated or acquired income for that contingent beneficiary, whichever period is the shorter.",
    "(e) In the event that a person is a resident beneficiary during the period of accumulation, and leaves this state within 12 months prior to the date of distribution of accumulated income and returns to the state within 12 months after distribution, it shall be presumed that the beneficiary continued to be a resident of this state throughout the time of distribution.",
    "(f) The Franchise Tax Board shall prescribe such regulations as it deems necessary for the application of this section."]
  -- CA:17751@RTC17751.20023527
  | .sec17751 =>
    ["Section 645 of the Internal Revenue Code, relating to certain revocable trusts treated as part of estate, is modified as follows:",
    "(a) An election under Section 645(a) of the Internal Revenue Code for federal purposes shall be treated for purposes of this part as an election made by the executor, if any, of the estate and the trustee of the qualified revocable trust under Section 645(a) of the Internal Revenue Code for state purposes and a separate election under paragraph (3) of subdivision (e) of Section 17024.5 shall not be allowed.",
    "(b) If the executor, if any, of the estate and the trustee of a qualified revocable trust fail to make an election under Section 645(a) of the Internal Revenue Code for federal purposes with respect to that qualified revocable trust, that trust shall be treated and taxed for purposes of this part as a separate trust, an election under Section 645(a) of the Internal Revenue Code for state purposes with respect to that trust shall not be allowed, and a separate election under paragraph (3) of subdivision (e) of Section 17024.5 shall not be allowed with respect to that trust."]
  -- CA:17752@RTC17752.199832234
  | .sec17752 =>
    ["Section 663 of the Internal Revenue Code, relating to special rules applicable to Sections 661 and 662, is modified as follows:",
    "(a) Section 663(b) of the Internal Revenue Code, relating to distributions in the first 65 days of the taxable year, is modified as follows:",
    "(1) An election under Section 663(b) of the Internal Revenue Code for federal purposes shall be treated for purposes of this part as an election made by the executor of the estate or the fiduciary of the trust, as the case may be, under Section 663(b) of the Internal Revenue Code for state purposes and a separate election under paragraph (3) of subdivision (e) of Section 17024.5 shall not be allowed.",
    "(2) If the executor of the estate or the fiduciary of the trust, as the case may be, fails to make an election under Section 663(b) of the Internal Revenue Code for federal purposes with respect to an amount properly paid or credited within 65 days of the taxable year, that amount shall not be considered for purposes of this part as having been paid or credited on the last day of the preceding taxable year, an election under Section 663(b) of the Internal Revenue Code for state purposes with respect to that amount shall not be allowed, and a separate election under paragraph (3) of subdivision (e) of Section 17024.5 shall not be allowed with respect to that amount.",
    "(b) Section 663(c) of the Internal Revenue Code, relating to separate shares treated as separate estates or trusts, is modified as follows:",
    "(1) An election under Section 663(c) of the Internal Revenue Code for federal purposes shall be treated for purposes of this part as an election made by the executor of the estate or the fiduciary of the trust, as the case may be, under Section 663(c) of the Internal Revenue Code for state purposes and a separate election under paragraph (3) of subdivision (e) of Section 17024.5 shall not be allowed.",
    "(2) If the executor of the estate or the fiduciary of the trust, as the case may be, fails to make an election under Section 663(c) of the Internal Revenue Code for federal purposes with respect to separate shares treated as separate estates or trusts, an election under Section 663(c) of the Internal Revenue Code for state purposes shall not be allowed, and a separate election under paragraph (3) of subdivision (e) of Section 17024.5 shall not be allowed."]
  -- CA:17760.5@RTC17760.5.199832235
  | .sec17760_5 =>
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
  -- US:644
  | .secUS_644 =>
    ["For purposes of this subtitle, the taxable year of any trust shall be the calendar year.",
    "Subsection (a) shall not apply to a trust exempt from taxation under section 501(a) or to a trust described in section 4947(a)(1)."]
  -- US:645
  | .secUS_645 =>
    ["For purposes of this subtitle, if both the executor (if any) of an estate and the trustee of a qualified revocable trust elect the treatment provided in this section, such trust shall be treated and taxed as part of such estate (and not as a separate trust) for all taxable years of the estate ending after the date of the decedent’s death and before the applicable date.",
    "For purposes of subsection (a)—",
    "The term “qualified revocable trust” means any trust (or portion thereof) which was treated under section 676 as owned by the decedent of the estate referred to in subsection (a) by reason of a power in the grantor (determined without regard to section 672(e)).",
    "The term “applicable date” means—",
    "if no return of tax imposed by chapter 11 is required to be filed, the date which is 2 years after the date of the decedent’s death, and",
    "if such a return is required to be filed, the date which is 6 months after the date of the final determination of the liability for tax imposed by chapter 11.",
    "The election under subsection (a) shall be made not later than the time prescribed for filing the return of tax imposed by this chapter for the first taxable year of the estate (determined with regard to extensions) and, once made, shall be irrevocable."]
  -- US:663
  | .secUS_663 =>
    ["There shall not be included as amounts falling within section 661(a) or 662(a)—",
    "Any amount which, under the terms of the governing instrument, is properly paid or credited as a gift or bequest of a specific sum of money or of specific property and which is paid or credited all at once or in not more than 3 installments. For this purpose an amount which can be paid or credited only from the income of the estate or trust shall not be considered as a gift or bequest of a specific sum of money.",
    "Any amount paid or permanently set aside or otherwise qualifying for the deduction provided in section 642(c) (computed without regard to sections 508(d), 681, and 4948(c)(4)).",
    "Any amount paid, credited, or distributed in the taxable year, if section 651 or section 661 applied to such amount for a preceding taxable year of an estate or trust because credited or required to be distributed in such preceding taxable year.",
    "If within the first 65 days of any taxable year of an estate or a trust, an amount is properly paid or credited, such amount shall be considered paid or credited on the last day of the preceding taxable year.",
    "Paragraph (1) shall apply with respect to any taxable year of an estate or a trust only if the executor of such estate or the fiduciary of such trust (as the case may be) elects, in such manner and at such time as the Secretary prescribes by regulations, to have paragraph (1) apply for such taxable year.",
    "For the sole purpose of determining the amount of distributable net income in the application of sections 661 and 662, in the case of a single trust having more than one beneficiary, substantially separate and independent shares of different beneficiaries in the trust shall be treated as separate trusts. Rules similar to the rules of the preceding provisions of this subsection shall apply to treat substantially separate and independent shares of different beneficiaries in an estate having more than 1 beneficiary as separate estates. The existence of such substantially separate and independent shares and the manner of treatment as separate trusts or estates, including the application of subpart D, shall be determined in accordance with regulations prescribed by the Secretary."]
  -- US:681
  | .secUS_681 =>
    ["In computing the deduction allowable under section 642(c) to a trust, no amount otherwise allowable under section 642(c) as a deduction shall be allowed as a deduction with respect to income of the taxable year which is allocable to its unrelated business income for such year. For purposes of the preceding sentence, the term “unrelated business income” means an amount equal to the amount which, if such trust were exempt from tax under section 501(a) by reason of section 501(c)(3), would be computed as its unrelated business taxable income under section 512 (relating to income derived from certain business activities and from certain property acquired with borrowed funds).",
    "For disallowance of certain charitable, etc., deductions otherwise allowable under section 642(c), see sections 508(d) and 4948(c)(4)."]
  -- US:683
  | .secUS_683 =>
    ["Except as provided in subsection (b), if property is transferred to a trust in exchange for an interest in other trust property and if the trust would be an investment company (within the meaning of section 351) if it were a corporation, then gain shall be recognized to the transferor.",
    "Subsection (a) shall not apply to any transfer to a pooled income fund (within the meaning of section 642(c)(5))."]
  -- US:684
  | .secUS_684 =>
    ["Except as provided in regulations, in the case of any transfer of property by a United States person to a foreign estate or trust, for purposes of this subtitle, such transfer shall be treated as a sale or exchange for an amount equal to the fair market value of the property transferred, and the transferor shall recognize as gain the excess of—",
    "the fair market value of the property so transferred, over",
    "the adjusted basis (for purposes of determining gain) of such property in the hands of the transferor.",
    "Subsection (a) shall not apply to a transfer to a trust by a United States person to the extent that any person is treated as the owner of such trust under section 671.",
    "If a trust which is not a foreign trust becomes a foreign trust, such trust shall be treated for purposes of this section as having transferred, immediately before becoming a foreign trust, all of its assets to a foreign trust."]
  -- US:685
  | .secUS_685 =>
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
  -- US:692
  | .secUS_692 =>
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
  -- CA:17855@RTC17855.198348861
  | .sec17855 =>
    ["The term “unrealized receivables,” as defined by Section 751(c) of the Internal Revenue Code, shall not include any of the following:",
    "(a) Stock in certain foreign corporations, as described in Section 1248 of the Internal Revenue Code.",
    "(b) Oil, gas, or geothermal property, described in Section 1254 of the Internal Revenue Code."]
  -- CA:17859@RTC17859.20193916
  | .sec17859 =>
    ["(a) The amendments made by Section 13504 of the Tax Cuts and Jobs Act (Public Law 115-97) to Section 708 of the Internal Revenue Code, relating to the continuation of a partnership, shall apply, except as otherwise provided.",
    "(b) The amendments made by Section 13504 of the Tax Cuts and Jobs Act (Public Law 115-97) to Section 743(e) of the Internal Revenue Code, relating to alternative rules for electing investment partnerships, shall apply, except as otherwise provided.",
    "(c) The amendments made by Section 13504 of the Tax Cuts and Jobs Act (Public Law 115-97) to Section 168(i)(7)(B) of the Internal Revenue Code, relating to transactions covered, shall apply, except as otherwise provided.",
    "(d) (1) A partnership may elect to have subdivision (a) apply to partnership taxable years beginning after December 31, 2017, and before January 1, 2019, in which case subdivisions (b) and (c) shall also apply to the election.",
    "(2) The Franchise Tax Board shall specify the form and manner in which the election under paragraph (1) shall be made, as well as whether an amended return or any other information shall be required.",
    "(3) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any rule, procedure, or guideline established or issued by the Franchise Tax Board pursuant to paragraph (2)."]
  -- US:708
  | .secUS_708 =>
    ["For purposes of this subchapter, an existing partnership shall be considered as continuing if it is not terminated.",
    "For purposes of subsection (a), a partnership shall be considered as terminated only if no part of any business, financial operation, or venture of the partnership continues to be carried on by any of its partners in a partnership.",
    "In the case of the merger or consolidation of two or more partnerships, the resulting partnership shall, for purposes of this section, be considered the continuation of any merging or consolidating partnership whose members own an interest of more than 50 percent in the capital and profits of the resulting partnership.",
    "In the case of a division of a partnership into two or more partnerships, the resulting partnerships (other than any resulting partnership the members of which had an interest of 50 percent or less in the capital and profits of the prior partnership) shall, for purposes of this section, be considered a continuation of the prior partnership."]
  -- CA:17951@RTC17951.2004621
  | .sec17951 =>
    ["(a) For purposes of computing “taxable income of a nonresident or part-year resident” under paragraph (1) of subdivision (i) of Section 17041, in the case of nonresident taxpayers the gross income includes only the gross income from sources within this state.",
    "(b) Notwithstanding subdivision (a), the gross income of a nonresident taxpayer does not include income not subject to the Personal Income Tax Law (Part 10 (commencing with Section 17001) of Division 2) by operation of the following federal laws:",
    "(1) Section 11108 of Title 46, United States Code, relating to compensation for the performance of duties of certain merchant seamen.",
    "(2) Section 11502 of Title 49, United States Code, relating to compensation of an employee of a rail carrier.",
    "(3) Section 14503 of Title 49, United States Code, relating to compensation of an employee of a motor carrier.",
    "(4) Section 40116 of Title 49, United States Code, relating to the pay of an employee of an air carrier.",
    "(5) Section 571 of Title 50, Appendix, United States Code, relating to military compensation of service members."]
  -- CA:17952.5@RTC17952.5.20101435
  | .sec17952_5 =>
    ["(a) For purposes of computing “taxable income of a nonresident or part-year resident” under paragraph (1) of subdivision (i) of Section 17041, gross income of a nonresident, as defined in Section 17015, from sources within this state shall not include “qualified retirement income” received on or after January 1, 1996, for any part of the taxable year during which the taxpayer was not a resident of this state.",
    "(b) For purposes of this section, “qualified retirement income” means income from any of the following:",
    "(1) A qualified trust under Section 401(a) of the Internal Revenue Code that is exempt under Section 501(a) of the Internal Revenue Code from taxation.",
    "(2) A simplified employee pension as defined in Section 408(k) of the Internal Revenue Code.",
    "(3) An annuity plan described in Section 403(a) of the Internal Revenue Code.",
    "(4) An annuity contract described in Section 403(b) of the Internal Revenue Code.",
    "(5) An individual retirement plan described in Section 7701(a)(37) of the Internal Revenue Code.",
    "(6) An eligible deferred compensation plan as defined in Section 457 of the Internal Revenue Code.",
    "(7) A governmental plan as defined in Section 414(d) of the Internal Revenue Code.",
    "(8) A trust described in Section 501(c)(18) of the Internal Revenue Code.",
    "(9) Any plan, program, or arrangement described in Section 3121(v)(2)(C) of the Internal Revenue Code, or any plan, program, or arrangement that is in writing, that provides for retirement payments in recognition of prior service to be made to a retired partner, and that is in effect immediately before retirement begins, if that income is either of the following:",
    "(A) Part of a series of substantially equal periodic payments (not less frequently than annually), which may include income described in paragraphs (1) to (8), inclusive, made for either of the following:",
    "(i) The life or the life expectancy of the recipient (or the joint lives or joint life expectancies of the recipient and the designated beneficiary of the recipient).",
    "(ii) A period of not less than 10 years.",
    "(B) A payment received after termination of employment, under a plan, program, or arrangement to which that employment relates, maintained solely for the purpose of providing retirement benefits for employees in excess of the limitation imposed by Section 401(a)(17), 401(k), 401(m), 402(g), 403(b), 408(k), or 415 of the Internal Revenue Code, or any combination of those sections, or any other limitation on contributions or benefits in the Internal Revenue Code on plans to which any of those sections apply.",
    "(C) The fact that payments may be adjusted, from time to time, pursuant to this plan, program, or arrangement to limit total disbursements under a predetermined formula, or to provide cost-of-living or similar adjustments, will not cause the periodic payments provided under that plan, program, or arrangement to fail the “substantially-equal-periodic-payments” test.",
    "(10) Any retired or retainer pay of a member or former member of a uniform service computed under Section 1401 and following of Title 10 of the United States Code.",
    "(c) For purposes of this section, the term “retired partner” is an individual who is described as a partner in Section 7701(a)(2) of the Internal Revenue Code and who is retired under that individual’s partnership agreement.",
    "(d) This section shall apply only to any taxable year, or portion thereof, that the provisions of Section 114 of Title 4 of the United States Code, relating to limitation on state income taxation of certain pension income, are effective.",
    "(e) Except as otherwise provided, references to the Internal Revenue Code are subject to paragraph (1) of subdivision (a) of Section 17024.5."]
  -- CA:17955@RTC17955.200192024
  | .sec17955 =>
    ["(a) For purposes of computing “taxable income of a nonresident or part-year resident” under paragraph (1) of subdivision (i) of Section 17041, notwithstanding Sections 17951, 17952, and 17953, gross income of a nonresident (as defined in Section 17015) from sources within this state shall not include dividends, interest, or gains and losses from qualifying investment securities if any of the following apply:",
    "(1) In the case of an individual, with respect to the qualifying investment securities, the taxpayer’s only contact with this state is through a broker, dealer, or investment adviser located in this state.",
    "(2) In the case of a partner’s distributive share of income from qualifying investment securities, the partnership qualifies as an investment partnership, whether or not the partnership has a usual place of business located in this state.",
    "(3) In the case of a beneficiary of a qualifying estate or trust, the taxpayer’s only contact with this state is through an investment account managed by a corporate fiduciary located in this state.",
    "(4) In the case of a unit holder in a regulated investment company (as defined in Section 851 of the Internal Revenue Code), to the extent of the dividends distributed by the regulated investment company, whether or not the regulated investment company has a principal place of business in this state.",
    "(b) This section shall not apply to income derived from investment activity that is interrelated with any trade or business activity of the nonresident or an entity in which the nonresident owns an interest in this state, whose primary activities are separate and distinct from the acts of acquiring, managing, or disposing of qualified investment securities, or if those securities were acquired with working capital of a trade or business activity conducted in this state in which the nonresident owns an interest.",
    "(c) For purposes of this section:",
    "(1) “Investment partnership” means a partnership that meets both of the following requirements:",
    "(A) No less than 90 percent of the partnership’s cost of its total assets consist of qualifying investment securities, deposits at banks or other financial institutions, and office space and equipment reasonably necessary to carry on its activities as an investment partnership.",
    "(B) No less than 90 percent of its gross income consists of interest, dividends, and gains from the sale or exchange of qualifying investment securities.",
    "(2) “Qualifying estate or trust” means an estate or trust that meets both of the following requirements:",
    "(A) No less than 90 percent of the estate’s or trust’s cost of its total assets consist of qualifying investment securities, deposits at banks or other financial institutions, and office space and equipment reasonably necessary to carry on its investment activities.",
    "(B) No less than 90 percent of its gross income consists of interest, dividends, and gains from the sale or exchange of qualifying investment securities.",
    "(3) (A) “Qualifying investment securities” include all of the following:",
    "(i) Common stock, including preferred or debt securities convertible into common stock, and preferred stock.",
    "(ii) Bonds, debentures, and other debt securities.",
    "(iii) Foreign and domestic currency deposits or equivalents and securities convertible into foreign securities.",
    "(iv) Mortgage- or asset-backed securities secured by federal, state, or local governmental agencies.",
    "(v) Repurchase agreements and loan participations.",
    "(vi) Foreign currency exchange contracts and forward and futures contracts on foreign currencies.",
    "(vii) Stock and bond index securities and futures contracts, and other similar financial securities and futures contracts on those securities.",
    "(viii) Options for the purchase or sale of any of the securities, currencies, contracts, or financial instruments described in clauses (i) to (vii), inclusive.",
    "(ix) Regulated futures contracts.",
    "(B) “Qualifying investment securities” does not include an interest in a partnership unless that partnership is itself an investment partnership."]
  -- CA:18001@RTC18001.20023743
  | .sec18001 =>
    ["(a) Subject to the following conditions, residents shall be allowed a credit against the “net tax” (as defined by Section 17039) for net income taxes imposed by and paid to another state (not including any preference, alternative, or minimum tax comparable to the tax imposed by Section 17062) on income taxable under this part:",
    "(1) The credit shall be allowed only for taxes paid to the other state (not including any preference, alternative, or minimum tax comparable to the tax imposed by Section 17062) on income derived from sources within that state which is taxable under its laws irrespective of the residence or domicile of the recipient.",
    "This paragraph shall not apply to residents to whom subdivision (b) of Section 17014 applies.",
    "(2) The credit shall not be allowed if the other state allows residents of this state a credit against the taxes imposed by that state (not including any preference, alternative, or minimum tax comparable to the tax imposed by Section 17062) for “net tax” (as defined by Section 17039) paid or payable under this part.",
    "(3) The credit shall not exceed the proportion of the “net tax” (as defined by Section 17039) payable under this part as the income subject to tax in the other state (not including any preference, alternative, or minimum tax comparable to the tax imposed by Section 17062) and also taxable under this part bears to the taxpayer’s entire income upon which the “net tax” (as defined by Section 17039) is imposed by this part.",
    "(4) No credit shall be allowed under this section for any tax imposed by Section 17062.",
    "(b) For purposes of this section, the amount of “net income taxes” paid to another state shall include the taxpayer’s pro rata share of any taxes on, or according to, or measured by, income or profits paid or accrued, which were paid by an S corporation, as provided by Section 18006.",
    "(c) For purposes of this section, “income derived from sources within that state” shall be determined by applying the nonresident sourcing rules for determining income from sources within this state, as specified in Chapter 11 (commencing with Section 17951), and the regulations thereunder."]
  -- CA:18002@RTC18002.199013499
  | .sec18002 =>
    ["(a) Subject to the following conditions, nonresidents shall be allowed a credit against the “net tax” (as defined by Section 17039) for net income taxes imposed by and paid to the state of residence (not including any preference, alternative, or minimum tax comparable to the tax imposed by Section 17062) on income taxable under this part:",
    "(1) The credit shall be allowed only if the state of residence either does not tax income of residents of this state derived from sources within that state or allows residents of this state a credit against the taxes imposed by that state on such income for “net tax” (as defined by Section 17039) paid or payable thereon under this part.",
    "(2) The credit shall not be allowed for taxes paid to a state which allows its residents a credit against the taxes imposed by that state for “net tax” (as defined by Section 17039) paid or payable under this part irrespective of whether its residents are allowed a credit against the taxes imposed by this part for income taxes paid to that state.",
    "(3) Credit shall be allowed only for such proportion of the taxes paid to the state of residence (not including any preference, alternative, or minimum tax comparable to the tax imposed by Section 17062) as the income taxable under this part and also subject to tax in the state of residence bears to the entire income upon which the taxes paid to the state of residence are imposed.",
    "(4) The credit shall not exceed such proportion of the “net tax” (as defined by Section 17039) payable under this part as the income subject to tax in the state of residence and also taxable under this part bears to the entire income taxable under this part.",
    "(5) No credit shall be allowed under this section for any tax imposed by Section 17062.",
    "(b) For purposes of this section, the amount of “net income taxes” paid to another state shall include the taxpayer’s pro rata share of any taxes on, or according to, or measured by, income or profits paid or accrued, which were paid by an S corporation, as provided by Section 18006."]
  -- CA:18004@RTC18004.1959321
  | .sec18004 =>
    ["If an estate or trust is a resident of this State and also a resident of another state, it shall, notwithstanding the limitations contained in Sections 18001 and 18002, be allowed a credit against the taxes imposed by this part for net income taxes imposed by and paid to the other state, subject to the following conditions:",
    "(a) Credit shall be allowed only for such proportion of the taxes paid to the other state as the income taxable under this part and also subject to tax in the other state bears to the entire income upon which the taxes paid to the other state are imposed.",
    "(b) The credit shall not exceed such proportion of the tax payable under this part as the income subject to tax in the other state and also taxable under this part bears to the entire income taxable under this part."]
  -- CA:18005@RTC18005.1957215
  | .sec18005 =>
    ["A resident beneficiary of an estate or trust who is taxable on the income of the estate or trust under Chapter 9 of this part shall, subject to the following conditions, be allowed a credit against the taxes imposed by this part on such income for net income taxes paid by the estate or trust to another state on such income:",
    "(a) Credit shall be allowed only for such proportion of the tax paid to the other state by the estate or trust as the income of the estate or trust which is taxable to the beneficiary under this part and also taxed to the estate or trust in the other state bears to the entire income of the estate or trust upon which the taxes paid to the other state were imposed.",
    "(b) The credit shall not exceed such proportion of the tax payable under this part as the income of the estate or trust which is taxable to the beneficiary under this part and also taxed to the estate or trust in the other state bears to the beneficiary’s entire income upon which the tax is imposed by this part."]
  -- CA:18006@RTC18006.200318515
  | .sec18006 =>
    ["For purposes of determining a credit under Section 18001 (relating to residents) or Section 18002 (relating to nonresidents), both of the following apply:",
    "(a) A member of a partnership is allowed to treat his, her, or its pro rata share of net income taxes paid to another state by the partnership as if those taxes had been paid directly by the partner.",
    "(b) (1) A shareholder of a corporation that is an S corporation under Chapter 4.5 (commencing with Section 23800) of Part 11 is allowed to treat his or her pro rata share of net income taxes paid to another state by the S corporation as if those taxes had been paid by the shareholder.",
    "(2) This subdivision applies only if either of the following requirements is met:",
    "(A) The state imposing the tax does not allow corporations to elect to be treated as an S corporation.",
    "(B) The state imposes a tax on S corporations and the corporation referred to in paragraph (1) has elected to be treated as an S corporation in the other state."]
  -- CA:17935@RTC17935.20262325
  | .sec17935 =>
    ["(a) Except as provided in subdivision (f), for each taxable year beginning on or after January 1, 1997, every limited partnership doing business in this state (as defined by Section 23101) and required to file a return under Section 18633 shall pay annually to this state a tax for the privilege of doing business in this state in an amount equal to the applicable amount specified in Section 23153.",
    "(b) (1) In addition to any limited partnership that is doing business in this state and therefore is subject to the tax imposed by subdivision (a), for each taxable year beginning on or after January 1, 1997, every limited partnership that has executed, acknowledged, and filed a certificate of limited partnership with the Secretary of State pursuant to Section 15621 or 15902.01 of the Corporations Code, and every foreign limited partnership that has registered with the Secretary of State pursuant to Section 15692 or 15909.01 of the Corporations Code, shall pay annually the tax prescribed in subdivision (a). The tax shall be paid for each taxable year, or part thereof, until a certificate of cancellation is filed on behalf of the limited partnership with the office of the Secretary of State pursuant to Section 15623, 15696, 15902.03, or 15909.07 of the Corporations Code.",
    "(2) If a taxpayer files a return with the Franchise Tax Board that is designated its final return, that board shall notify the taxpayer that the tax imposed by this chapter is due annually until a certificate of cancellation is filed with the Secretary of State pursuant to Section 15623, 15696, 15902.03, or 15909.07 of the Corporations Code.",
    "(c) The tax imposed by this chapter shall be due and payable on the date the return is required to be filed under former Section 18432 or 18633.",
    "(d) For purposes of this section, “limited partnership” means any partnership formed by two or more persons under the laws of this state or any other jurisdiction and having one or more general partners and one or more limited partners.",
    "(e) Notwithstanding subdivision (b), any limited partnership that ceased doing business prior to January 1, 1997, filed a final return with the Franchise Tax Board for a taxable year ending before January 1, 1997, and filed a certificate of dissolution with the Secretary of State pursuant to Section 15623 of the Corporations Code prior to January 1, 1997, shall not be subject to the tax imposed by this chapter for any period following the date the certificate of dissolution was filed with the Secretary of State, but only if the limited partnership files a certificate of cancellation with the Secretary of State pursuant to Section 15623 of the Corporations Code. In the case where a notice of proposed deficiency assessment of tax or a notice of tax due (whichever is applicable) is mailed after January 1, 2001, the first sentence of this subdivision shall not apply unless the certificate of cancellation is filed with the Secretary of State not later than 60 days after the date of the mailing of the notice.",
    "(f) (1) (A) Every limited partnership doing business in this state as described in subdivision (a) that files a certificate of limited partnership or registers with the Secretary of the State pursuant to subdivision (b) on or after January 1, 2021, and before January 1, 2024, shall not be subject to the tax imposed under this section for its first taxable year.",
    "(B) This subdivision shall become operative only for a taxable year in which any budget measure appropriates one dollar ($1) or more to the Franchise Tax Board for the costs associated with administration of this subdivision.",
    "(2) For taxable years beginning on or after January 1, 2027, and before January 1, 2030, every limited partnership required to file a return under Section 18633 shall, instead of the amount specified in Section 23153, pay the annual tax to this state in the amount of four hundred dollars ($400) for its first taxable year."]
  -- CA:17937@RTC17937.200677349
  | .sec17937 =>
    ["(a) A limited partnership shall not be subject to the taxes imposed by this chapter for a taxable year if the limited partnership does all of the following:",
    "(1) Files with the Franchise Tax Board a timely final annual tax return for the preceding taxable year.",
    "(2) Does not do business in this state after the end of the taxable year for which the final annual tax return was filed.",
    "(3) Files a certificate of cancellation with the Secretary of State, pursuant to Section 15623 or 15696 of the Corporations Code, before the end of the 12-month period beginning with the date the final annual tax return was filed.",
    "(b) For purposes of this section, a “final annual tax return” is a return described in Section 18633 that is filed on or before the due date of the return, as extended, that the taxpayer designates in the manner prescribed by the Franchise Tax Board as the taxpayer’s final annual return for purposes of the tax imposed under this chapter. For purposes of this chapter, a “final annual tax return” is a return filed pursuant to Section 18633 where the taxpayer is not required to file a subsequent return to reflect the imposition of tax under this chapter."]
  -- CA:17941@RTC17941.2026857
  | .sec17941 =>
    ["(a) Except as provided in subdivision (g), for each taxable year beginning on or after January 1, 1997, a limited liability company doing business in this state (as defined in Section 23101) shall pay annually to this state a tax for the privilege of doing business in this state in an amount equal to the applicable amount specified in subdivision (d) of Section 23153 for the taxable year.",
    "(b) (1) In addition to any limited liability company that is doing business in this state and is therefore subject to the tax imposed by subdivision (a), for each taxable year beginning on or after January 1, 1997, a limited liability company shall pay annually the tax prescribed in subdivision (a) if articles of organization have been accepted, or a certificate of registration has been issued, by the office of the Secretary of State. The tax shall be paid for each taxable year, or part thereof, until a certificate of cancellation of registration or of articles of organization is filed on behalf of the limited liability company with the office of the Secretary of State.",
    "(2) If a taxpayer files a return with the Franchise Tax Board that is designated as its final return, the Franchise Tax Board shall notify the taxpayer that the annual tax shall continue to be due annually until a certificate of dissolution is filed with the Secretary of State pursuant to Section 17707.08 of the Corporations Code or a certificate of cancellation is filed with the Secretary of State pursuant to Section 17708.06 of the Corporations Code.",
    "(c) The tax assessed under this section shall be due and payable on or before the 15th day of the fourth month of the taxable year.",
    "(d) For purposes of this section, “limited liability company” means an organization, other than a limited liability company that is exempt from the tax and fees imposed under this chapter pursuant to Section 23701h or Section 23701x, that is formed by one or more persons under the law of this state, any other country, or any other state, as a “limited liability company” and that is not taxable as a corporation for California tax purposes.",
    "(e) Notwithstanding anything in this section to the contrary, if the office of the Secretary of State files a certificate of cancellation pursuant to Section 17707.02 of the Corporations Code for any limited liability company, then paragraph (1) of subdivision (f) of Section 23153 shall apply to that limited liability company as if the limited liability company were properly treated as a corporation for that limited purpose only, and paragraph (2) of subdivision (f) of Section 23153 shall not apply. Nothing in this subdivision entitles a limited liability company to receive a reimbursement for any annual taxes or fees already paid.",
    "(f) (1) Notwithstanding any provision of this section to the contrary, for taxable years beginning on or after January 1, 2020, a limited liability company that is a small business solely owned by a deployed member of the United States Armed Forces shall not be subject to the tax imposed under this section for any taxable year the owner is deployed and the limited liability company operates at a loss or ceases operation.",
    "(2) The Franchise Tax Board may promulgate regulations as necessary or appropriate to carry out the purposes of this subdivision, including a definition for “ceases operation.”",
    "(3) For the purposes of this subdivision, all of the following definitions apply:",
    "(A) “Deployed” means being called to active duty or active service during a period when a Presidential Executive order specifies that the United States is engaged in combat or homeland defense. “Deployed” does not include either of the following:",
    "(i) Temporary duty for the sole purpose of training or processing.",
    "(ii) A permanent change of station.",
    "(B) “Operates at a loss” means a limited liability company’s expenses exceed its receipts.",
    "(C) “Small business” means a limited liability company with total income from all sources derived from, or attributable to, the state of two hundred fifty thousand dollars ($250,000) or less.",
    "(4) This subdivision shall become inoperative for taxable years beginning on or after January 1, 2030.",
    "(g) (1) (A) Every limited liability company doing business in this state as described in subdivision (a) that organizes or registers with the Secretary of the State pursuant to subdivision (b) on or after January 1, 2021, and before January 1, 2024, shall not be subject to the tax imposed under this section for its first taxable year.",
    "(B) This subdivision shall become operative only for a taxable year in which any budget measure appropriates one dollar ($1) or more to the Franchise Tax Board for the costs associated with administration of this subdivision.",
    "(2) For taxable years beginning on or after January 1, 2027, and before January 1, 2030, every limited liability company required to file a return under Section 18633.5 shall, instead of the amount specified in Section 23153, pay the annual tax to this state in the amount of four hundred dollars ($400) for its first taxable year."]
  -- CA:17942@RTC17942.20087636
  | .sec17942 =>
    ["(a) In addition to the tax imposed under Section 17941, every limited liability company subject to tax under Section 17941 shall pay annually to this state a fee equal to:",
    "(1) Nine hundred dollars ($900), if the total income from all sources derived from or attributable to this state for the taxable year is two hundred fifty thousand dollars ($250,000) or more, but less than five hundred thousand dollars ($500,000).",
    "(2) Two thousand five hundred dollars ($2,500), if the total income from all sources derived from or attributable to this state for the taxable year is five hundred thousand dollars ($500,000) or more, but less than one million dollars ($1,000,000).",
    "(3) Six thousand dollars ($6,000), if the total income from all sources derived from or attributable to this state for the taxable year is one million dollars ($1,000,000) or more, but less than five million dollars ($5,000,000).",
    "(4) Eleven thousand seven hundred ninety dollars ($11,790), if the total income from all sources derived from or attributable to this state for the taxable year is five million dollars ($5,000,000) or more.",
    "(b) (1) (A) For purposes of this section, “total income from all sources derived from or attributable to this state” means gross income, as defined in Section 24271, plus the cost of goods sold that are paid or incurred in connection with the trade or business of the taxpayer. However, “total income from all sources derived from or attributable to this state” shall not include allocation or attribution of income or gain or distributions made to a limited liability company in its capacity as a member of, or holder of an economic interest in, another limited liability company if the allocation or attribution of income or gain or distributions are directly or indirectly attributable to income that is subject to the payment of the fee described in this section.",
    "(B) For purposes of this section, “total income from all sources derived from or attributable to this state” shall be determined using the rules for assigning sales under Sections 25135 and 25136 and the regulations thereunder, as modified by regulations under Section 25137, other than those provisions that exclude receipts from the sales factor.",
    "(2) In the event a taxpayer is a commonly controlled limited liability company, the total income from all sources derived from or attributable to this state, taking into account any election under Section 25110, may be determined by the Franchise Tax Board to be the total income of all the commonly controlled limited liability company members if it determines that multiple limited liability companies were formed for the primary purpose of reducing fees payable under this section. A determination by the Franchise Tax Board under this subdivision may only be made with respect to one limited liability company in a commonly controlled group. However, each commonly controlled limited liability company shall be jointly and severally liable for the fee. For purposes of this section, commonly controlled limited liability companies shall include the taxpayer and any other partnership or limited liability company doing business (as defined in Section 23101) in this state and required to file a return under Section 18633 or 18633.5, in which the same persons own, directly or indirectly, more than 50 percent of the capital interests or profits interests.",
    "(c) The fee assessed under this section shall be due and payable on the date the return of the limited liability company is required to be filed under Section 18633.5, shall be collected and refunded in the same manner as the taxes imposed by this part, and shall be subject to interest and applicable penalties.",
    "(d) (1) The fee imposed by this section shall be estimated and paid on or before the 15th day of the sixth month of the current taxable year.",
    "(2) A penalty of 10 percent of the amount of any underpayment shall be added to the fee. The underpayment amount shall be equal to the difference between the total amount of the fee imposed by this section for the taxable year less the amount paid under paragraph (1) by the date specified in that paragraph. A penalty shall not be imposed with respect to any fee estimated and paid under this section if the amount paid by the date prescribed in this subdivision is equal to or greater than the total amount of the fee of the limited liability company for the preceding taxable year."]
  -- CA:17944@RTC17944.199695219
  | .sec17944 =>
    ["(a) The effective date of dissolution, withdrawal, or cancellation of a limited liability company is the date on which the certified copy of the court decree, judgment, or order declaring the limited liability company duly wound up and dissolved is filed in the office of the Secretary of State or the date on which the certificate of winding up and dissolution is filed in the office of the Secretary of State. For the purposes of this chapter, the effective date of cancellation of registration of a foreign limited liability company is the date on which the certificate of cancellation of registration is filed in the office of the Secretary of State.",
    "(b) The Secretary of State shall, through an information program and by forms and instructions, recommend that all required documents filed with the Secretary of State be sent, if mailed, by certified mail with return receipt requested. The Secretary of State shall also notify persons that receipt of documents by the Secretary of State will be acknowledged within 21 days of receipt.",
    "(c) On or before 21 days after their receipt, the Secretary of State shall provide a payer with acknowledgment of the receipt of documents submitted by a limited liability company pursuant to this chapter."]
  -- CA:17947@RTC17947.201241927
  | .sec17947 =>
    ["(a) A limited liability company shall not be subject to the taxes imposed by this chapter for a taxable year if the limited liability company does all of the following:",
    "(1) Files with the Franchise Tax Board a timely final annual tax return for the preceding taxable year.",
    "(2) Does not do business in this state after the end of the taxable year for which the final annual tax return was filed.",
    "(3) Files a certificate of dissolution with the Secretary of State, pursuant to Section 17707.08 of the Corporations Code, or a certificate of cancellation with the Secretary of State pursuant to Section 17708.06 of the Corporations Code, before the end of the 12-month period beginning with the date the final annual tax return was filed.",
    "(b) For purposes of this section, a “final annual tax return” is a return described in Section 18633.5 that is filed on or before the due date of the return, as extended, that the taxpayer designates in the manner prescribed by the Franchise Tax Board as the taxpayer’s final return for purposes of the tax imposed under this chapter. For purposes of this chapter, a “final annual tax return” is a return filed pursuant to Section 18633.5 where the taxpayer is not required to file a subsequent return to reflect the imposition of tax under this chapter."]
  -- CA:17948@RTC17948.20262327
  | .sec17948 =>
    ["(a) Except as provided in subdivision (e), for each taxable year beginning on or after January 1, 1997, every limited liability partnership doing business in this state (as defined in Section 23101) and required to file a return under Section 18633 shall pay annually to the Franchise Tax Board a tax for the privilege of doing business in this state in an amount equal to the applicable amount specified in paragraph (1) of subdivision (d) of Section 23153 for the taxable year.",
    "(b) In addition to any limited liability partnership that is doing business in this state and therefore is subject to the tax imposed by subdivision (a), for each taxable year beginning on or after January 1, 1997, every registered limited liability partnership that has registered with the Secretary of State pursuant to Section 16953 of the Corporations Code and every foreign limited liability partnership that has registered with the Secretary of State pursuant to Section 16959 of the Corporations Code shall pay annually the tax prescribed in subdivision (a). The tax shall be paid for each taxable year, or part thereof, until any of the following occurs:",
    "(1) A notice of cessation is filed with the Secretary of State pursuant to subdivision (b) of Section 16954 or 16960 of the Corporations Code.",
    "(2) A foreign limited liability partnership withdraws its registration pursuant to subdivision (a) of Section 16960 of the Corporations Code.",
    "(3) The registered limited liability partnership or foreign limited liability partnership has been dissolved and finally wound up.",
    "(c) The tax assessed under this section shall be due and payable on the date the return is required to be filed under Section 18633.",
    "(d) If a taxpayer files a return with the Franchise Tax Board that is designated as its final return, the Franchise Tax Board shall notify the taxpayer that the annual tax shall continue to be due annually until a certificate of cancellation is filed with the Secretary of State pursuant to Section 16954 or 16960 of the Corporations Code.",
    "(e) (1) (A) Every limited liability partnership doing business in this state as described in subdivision (a) that registers with the Secretary of the State pursuant to subdivision (b) on or after January 1, 2021, and before January 1, 2024, shall not be subject to the tax imposed under this section for its first taxable year.",
    "(B) This subdivision shall become operative only for a taxable year in which any budget measure appropriates one dollar ($1) or more to the Franchise Tax Board for the costs associated with administration of this subdivision.",
    "(2) For taxable years beginning on or after January 1, 2027, and before January 1, 2030, every limited liability partnership required to file a return under Section 18633 shall, instead of the amount specified in Section 23153, pay the annual tax to this state in the amount of four hundred dollars ($400) for its first taxable year."]
  -- CA:17948.3@RTC17948.3.200677353
  | .sec17948_3 =>
    ["(a) A registered limited liability partnership shall not be subject to the taxes imposed by this chapter for a taxable year if the registered limited liability partnership does all of the following:",
    "(1) Files with the Franchise Tax Board a timely final annual tax return for the preceding taxable year.",
    "(2) Does not do business within this state after the end of the taxable year for which the final annual tax return was filed.",
    "(3) Files a notice in accordance with subdivision (b) of Section 16954 or subdivision (b) of Section 16960 of the Corporations Code with the Secretary of State before the end of the 12-month period beginning with the date of the final annual tax return was filed.",
    "(b) For purposes of this section, a “final annual tax return” is a return described in Section 18633 that is filed on or before the due date of the return, as extended, that the taxpayer designates in the manner prescribed by the Franchise Tax Board as the taxpayer’s final annual tax return for purposes of the tax imposed under this chapter. For purposes of this chapter, a “final annual tax return” is a return filed pursuant to Section 18633 where the taxpayer is not required to file a subsequent return to reflect the imposition of tax under this chapter."]
end TaxLaw.IncomeDeductionsEstateInterestLaw
